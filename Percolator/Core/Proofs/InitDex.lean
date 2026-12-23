import LeanSVM.Verify.PromiseHandler
import LeanSVM.Verify.TransactionHandlerCreateToken
import Percolator.Core.Audit.InitDex
import Percolator.Core.Proofs.Records
import LeanSVM.Verify.TypedRecordLemmas

/-!
# Proofs of the sentences of `Percolator.Core.Audit.InitDex`
-/
set_option autoImplicit false

namespace Percolator.Core.Proofs.InitDex
open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.VerifiedHandler LeanSVM.Verify.DslPdaExt
open LeanSVM.Verify.DslMultiWrite ConstructiveChainAuto LeanSVM.Verify.HandlerContract
open Percolator Percolator.Core Percolator.Core.Impl Percolator.Core.Audit.InitDex

/-- The body that is certified is the entry that the theorems speak about. -/
theorem body_eq : initDexBody =
    fun input => Handler.createAccountEntry (.token dexVault) initDex (input := input) :=
  funext fun _ => DslEvent.verifiedBody_eq _ _

theorem safe (signer : PdaSigner (Fin InitDexAcc.count)) (now : UInt64) : (initDex signer now).toUpdateN.Safe := by
  refine (initDex signer now).safe (tSpecs := fun _ => blankDex)
    (fun i j ne => absurd (Subsingleton.elim (α := Fin 1) i j) ne) (fun _ => List.Mem.head _)
    (fun _ => rfl) (fun _ => rfl) (fun _ _ _ _ _ _ _ _ _ _ => ?_)
  exact Rec.Dex.set_fits _ _ (by decide)

theorem bounded (signer : PdaSigner (Fin InitDexAcc.count)) (now : UInt64) :
    (initDex signer now).toUpdateN.Bounded := by
  refine (initDex signer now).bounded (fun p hp => ?_) (fun x long sat _ => ?_)
  · simp only [initDex, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · exact ⟨trivial, show (0 : Nat) + 4 ≤ Rec.Dex.size.toNat by decide⟩
    all_goals exact ⟨trivial, trivial⟩
  · have size : UInt64.ofNat (x.acct InitDexAcc.mint).data.size = 82 :=
      (sat (InitDexAcc.mint, mintSpec) (by simp [initDex])).exactSize 82 rfl
    have inside : ∀ (off : UInt64) (width : Nat), off.toNat + width ≤ 82 → Fits x InitDexAcc.mint off width :=
      fun off width h => by
        unfold Fits AccountRegion.fits
        rw [size]
        exact h
    have two : 2 ≤ x.ix.size := long
    exact ⟨trivial, fun _ _ => ⟨two, fun _ _ => ⟨inside 44 1 (by decide), fun _ _ => ⟨inside 45 1 (by decide),
      fun _ _ => ⟨inside 46 4 (by decide), fun _ _ => ⟨trivial, fun _ _ => ⟨trivial, fun _ _ => trivial⟩⟩⟩⟩⟩⟩⟩

/-- The accounts and the data as the handler saw them. -/
abbrev seen (d : Call) : Inputs (Fin InitDexAcc.count) :=
  trailingInputs d.c d.metas d.sg d.ix d.pid (prefixIndex InitDexAcc.count d.enough) InitDexAcc.count

/-- What a successful call did, in the words of the handler. -/
theorem did (d : Call) (ok : d.ok) :
    let x := seen d
    let g := initDex (dexVault.address.gate.signer x) d.c.slot
    d.metas.length = InitDexAcc.count ∧ ∃ (v : InitDexRead) (new : Unit), 2 ≤ d.ix.size ∧
      Saw x d.c d.metas d.sg d.ix d.pid ∧ (∀ i j, i ≠ j → x.key i ≠ x.key j) ∧
      dexVault.address.matchesPda x = true ∧ x.key InitDexAcc.payer ∈ d.sg ∧ x.key InitDexAcc.sys = systemProgId ∧
      x.key InitDexAcc.token = splTokenProgId ∧ x.key InitDexAcc.mint ≠ nativeMintPubkey ∧
      (∀ p ∈ g.specs, p.2.Sat x p.1) ∧ g.read.eval x = .ok v ∧ (g.compute v d.c.slot).eval = .ok new ∧
      CreatedToken d.c d.committed (x.key InitDexAcc.payer) (x.key InitDexAcc.vault) (x.key InitDexAcc.mint)
        (x.key InitDexAcc.vault) ∧
      (∀ call ∈ d.calls, call.programIs systemProgId ∨ call.programIs splTokenProgId) ∧
      WroteBut d.c d.committed d.pid [(x.key InitDexAcc.dex, (g.fields 0 v d.c.slot new).words)]
        [x.key InitDexAcc.payer, x.key InitDexAcc.vault] := by
  intro x g
  obtain ⟨length, ran⟩ := RanCalling.exactly d.fits (d.ran ok)
  rw [body_eq] at ran
  obtain ⟨count, v, new, long, saw, apart, pda, signs, sys, token, plain, specs, read, computed, -, created, called,
    wrote⟩ := Handler.ran_create_token initDex (create := dexVault) (safe · _) (bounded · _) d.fits ran
      (fun _ _ => ⟨show (0 : Fin 6) ≠ 1 by decide, show (0 : Fin 6) ≠ 3 by decide⟩)
  exact ⟨length, v, new, long, saw, apart, pda, signs, sys, token, plain, specs, read, computed, created, called, wrote⟩

/-- The positions of the accounts. -/
theorem keys (d : Call) (ok : d.ok) (i : Fin InitDexAcc.count) : d.key i = (seen d).key i := by
  obtain ⟨-, -, -, -, saw, -⟩ := did d ok
  exact Attempt.key_eq d saw i

theorem vaultIsNew : ExactlyAnEmptyVault := by
  intro d ok
  obtain ⟨-, v, new, -, saw, -, -, -, -, -, -, -, -, -, created, -⟩ := did d ok
  change CreatedToken d.c d.committed (d.key InitDexAcc.payer) (d.key InitDexAcc.vault) (d.key InitDexAcc.mint)
    (d.key InitDexAcc.vault) ∧ _
  rw [keys d ok, keys d ok, keys d ok]
  refine ⟨created, ?_⟩
  change d.after.acctOrEmpty (d.key InitDexAcc.vault) = d.committed.acctOrEmpty (d.key InitDexAcc.vault)
  rw [keys d ok]
  exact d.after_acct ok (.inl created.stays)

theorem nothingElse : NothingElseChanges := by
  intro d ok
  obtain ⟨-, v, new, -, saw, -, -, -, -, -, -, -, -, -, -, called, wrote⟩ := did d ok
  refine ⟨fun k out => ?_, called⟩
  change k ∉ [d.key InitDexAcc.dex, d.key InitDexAcc.payer, d.key InitDexAcc.vault] at out
  rw [keys d ok, keys d ok, keys d ok] at out
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at out
  exact wrote.others k (by simpa using out.1) (by simpa using out.2)

/-- The address of the vault is made of `vaultSeeds`. -/
theorem canonical_eq (d : Call) (ok : d.ok) :
    dexVault.address.canonical (seen d) = tryFindPda (vaultSeeds d.dex.key) (pubkeyToBytes d.pid) := by
  obtain ⟨-, -, -, -, saw, -⟩ := did d ok
  change _ = tryFindPda (vaultSeeds (d.key InitDexAcc.dex)) _
  rw [keys d ok, show d.pid = (seen d).pid from saw.program.symm]
  unfold PdaSeeds.canonical
  exact congrArg (tryFindPda · _) ((List.append_nil _).trans (List.append_nil _))

/-- The bytes of the dex after a successful call, and that it is still there. -/
theorem dexWritten (d : Call) (ok : d.ok) :
    ∃ v : InitDexRead, (initDex (dexVault.address.gate.signer (seen d)) d.c.slot).read.eval (seen d) = .ok v ∧
      (d.c.acctOrEmpty d.dex.key).owner = d.pid ∧ (d.c.acctOrEmpty d.dex.key).lamports ≠ 0 ∧
      (d.c.acctOrEmpty d.dex.key).data.size = Rec.Dex.size.toNat ∧
      d.after.acctOrEmpty d.dex.key = { d.c.acctOrEmpty d.dex.key with
        data := DslLifecycle.applyWordsBytes (d.c.acctOrEmpty d.dex.key).data
          (newDex (dexVault.address.gate.bump (seen d)) v).words } := by
  obtain ⟨-, v, new, -, saw, apart, -, -, -, -, -, specs, read, -, -, -, wrote⟩ := did d ok
  have dexKey : d.dex.key = (seen d).key InitDexAcc.dex := keys d ok InitDexAcc.dex
  have blank := specs (InitDexAcc.dex, blankDex) (by simp [initDex])
  have at_ : (seen d).acct InitDexAcc.dex = d.c.acctOrEmpty d.dex.key := by
    rw [saw.acct, dexKey]
  have owner : (d.c.acctOrEmpty d.dex.key).owner = d.pid := by
    rw [← at_, ← saw.program]
    exact blank.owner
  have lamports : (d.c.acctOrEmpty d.dex.key).lamports ≠ 0 := at_ ▸ blank.lamports rfl
  have size : (d.c.acctOrEmpty d.dex.key).data.size = Rec.Dex.size.toNat := by
    have exact_ := blank.exactSize Rec.Dex.size rfl
    rw [at_] at exact_
    have small : (d.c.acctOrEmpty d.dex.key).data.size < 2 ^ 64 := by
      have room := d.fits.2.1 _ (List.getElem_mem (Nat.lt_of_lt_of_le (InitDexAcc.dex).isLt d.enough))
      exact Nat.lt_of_le_of_lt (Nat.le_add_right _ _) room
    have := congrArg UInt64.toNat exact_
    rwa [UInt64.toNat_ofNat', Nat.mod_eq_of_lt small] at this
  have found : ∃ a, d.c.accts d.dex.key = some a := by
    cases get : d.c.accts d.dex.key with
    | some a => exact ⟨a, rfl⟩
    | none => exact absurd (by simp [Chain.acctOrEmpty, get]) lamports
  obtain ⟨a, get⟩ := found
  have here : d.c.acctOrEmpty d.dex.key = a := by simp only [Chain.acctOrEmpty, get]
  have written := wrote.written (d.dex.key, (newDex (dexVault.address.gate.bump (seen d)) v).words)
    (by rw [dexKey]; exact List.mem_singleton.mpr rfl)
    (by
      rw [dexKey]
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
      exact ⟨apart _ _ (show (0 : Fin 6) ≠ 1 by decide), apart _ _ (show (0 : Fin 6) ≠ 3 by decide)⟩)
    a get
  have committed : d.committed.acctOrEmpty d.dex.key = { d.c.acctOrEmpty d.dex.key with
      data := DslLifecycle.applyWordsBytes (d.c.acctOrEmpty d.dex.key).data
        (newDex (dexVault.address.gate.bump (seen d)) v).words } := by
    rw [here]
    simp only [Chain.acctOrEmpty, written, TypedRecord.afterWrites_eq]
  refine ⟨v, read, owner, lamports, size, ?_⟩
  rw [d.after_acct ok (.inl ?_), committed]
  rw [committed]
  exact lamports

/-- What the handler read. -/
theorem readValues (d : Call) (ok : d.ok) (v : InitDexRead)
    (read : (initDex (dexVault.address.gate.signer (seen d)) d.c.slot).read.eval (seen d) = .ok v) :
    v = { ixLen := UInt64.ofNat d.ix.size, allowFreeze := d.allowFreeze, decimals := byteArrayRead d.mint.old.data 44
          ready := byteArrayRead d.mint.old.data 45, freezeTag := byteArrayReadU32 d.mint.old.data 46
          quoteMint := d.mint.key, vault := d.vault.key } := by
  obtain ⟨-, -, -, -, saw, -⟩ := did d ok
  have mint : (seen d).acct InitDexAcc.mint = d.mint.old := by
    rw [saw.acct, ← keys d ok]
    rfl
  have mintKey : (seen d).key InitDexAcc.mint = d.mint.key := (keys d ok _).symm
  have vaultKey : (seen d).key InitDexAcc.vault = d.vault.key := (keys d ok _).symm
  cases read
  rw [mint, mintKey, vaultKey, saw.data]
  rfl

theorem dexAsAsked : ExactlyThisDex := by
  intro d ok
  obtain ⟨v, read, owner, lamports, size, after⟩ := dexWritten d ok
  obtain ⟨-, -, -, -, saw, -, pda, -⟩ := did d ok
  have values := readValues d ok v read
  have fits : Rec.Dex.size.toNat ≤ (d.c.acctOrEmpty d.dex.key).data.size := Nat.le_of_eq size.symm
  have length : (d.after.acctOrEmpty d.dex.key).data.size = Rec.Dex.size.toNat := by
    rw [after]
    exact (DslLifecycle.applyWordsBytes_size ..).trans size
  have still : (d.after.acctOrEmpty d.dex.key).lamports ≠ 0 := by
    rw [after]
    exact lamports
  refine ⟨⟨lamports, ?_, ?_⟩, ⟨still, ?_, length, ?_⟩, dexVault.address.gate.bump (seen d), ?_, ?_⟩
  · change d.after.acctOrEmpty d.dex.key =
      { d.c.acctOrEmpty d.dex.key with data := (d.after.acctOrEmpty d.dex.key).data }
    rw [after]
  · exact length.trans size.symm
  · change (d.after.acctOrEmpty d.dex.key).owner = d.pid
    rw [after]
    exact owner
  · change byteArrayReadU32 (d.after.acctOrEmpty d.dex.key).data 0 = Rec.Dex.marker
    rw [after]
    exact Rec.Dex.init_marker _ _ fits
  · have at_ : dexVault.address.matchesPda (seen d) = true := pda
    rw [PdaCheck.matchesPda_iff, canonical_eq d ok] at at_
    change tryFindPda (vaultSeeds d.dex.key) (pubkeyToBytes d.pid) = some (pubkeyToBytes d.vault.key, _)
    rw [show d.vault.key = (seen d).key dexVault.address.account from keys d ok _]
    exact at_
  · change Rec.Dex.readBytes (d.after.acctOrEmpty d.dex.key).data = _
    rw [after, values]
    exact Rec.Dex.readBytes_init _ _ fits

end Percolator.Core.Proofs.InitDex
