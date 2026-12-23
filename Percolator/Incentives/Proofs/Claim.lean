import LeanSVM.Verify.MintToMinted
import LeanSVM.Verify.TransactionHandlerAccepted
import Percolator.Incentives.Proofs.ClaimRun

/-!
# Percolator.Incentives.Proofs.Claim

Not yet part of the deployed program: the Incentives module still runs the old handlers.

The audit's claim promises.
-/
set_option autoImplicit false

namespace Percolator.Incentives

open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.VerifiedHandler LeanSVM.Verify.DslMultiWrite
open LeanSVM.Verify.DslBoundCpiExt LeanSVM.Verify.DslPdaExt LeanSVM.Verify.DslGenericEntry

/-- A successful claim: the token program was shown the `MintTo` of the payout, after the writes, and accepted it. -/
theorem claim_took (d : Claim) (h : d.ok) :
    AcceptedCall d.cpi splTokenProgId (SplMintTo.data (UInt64.ofNat (d.payout)))
      (SplMintTo.accounts d.mint.key d.dest.key d.auth.key) d.pid
      (d.writes (claimH d.c.slot) (viewOf d)
        ⟨UInt64.ofNat (pay (viewOf d)), UInt64.ofNat ((viewOf d).minted.toNat + pay (viewOf d))⟩)
      d.c d.committed := by
  have token : d.token.key = splTokenProgId := (claim_both d h).2.1
  obtain ⟨-, ran⟩ := d.ran_with
    (show entry = CheckedDispatch.dispatchRows (rows.set 3 (3, CheckedDispatch.exactly 8
        (Handler.signedEntry mintAuthority claim mintTo (fun _ _ _ => true)) Err.invalidArgument))
        Err.invalidInstructionData by rw [entry_rows]; unfold rows claimEntry; rw [signed_eq]; rfl)
    (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))) h
  obtain ⟨_, v, new, _, _, _, read, computed, _, _, _, _, _, took⟩ :=
    Handler.accepted_signed (n := ClaimAcc.count) (c := d.c) (c' := d.committed) (ms := d.metas) (sg := d.sg) (ix :=
      d.ix) (pid := d.pid)
      (calls := d.calls) (cpi := d.cpi) claim (authority := mintAuthority) (call := mintTo)
      (when_ := fun _ _ _ => true) (dupErr := Err.invalidAccountData) (owned := rfl)
      (unsigned := fun _ _ _ => rfl) (claim_safe d.c.slot) (claim_bounded d.c.slot) sized d.fits ran
  obtain ⟨-, -, -, -, -, -, -, -, -, rfl⟩ := (reads_iff d v).mp read
  obtain ⟨-, -, -, -, -, -, rfl⟩ := (computed_iff d _ new).mp computed
  have accepted : AcceptedCall d.cpi ((Attempt.inputs d).key mintTo.progSlot)
      (mintTo.data (viewOf d) d.c.slot ⟨UInt64.ofNat (pay (viewOf d)),
        UInt64.ofNat ((viewOf d).minted.toNat + pay (viewOf d))⟩).toBytes
      ((mintTo.entries (viewOf d) d.c.slot ⟨UInt64.ofNat (pay (viewOf d)),
        UInt64.ofNat ((viewOf d).minted.toNat + pay (viewOf d))⟩).list.map fun e => ((Attempt.inputs d).key e.1, e.2))
      d.pid (d.writes (claimH d.c.slot) (viewOf d) ⟨UInt64.ofNat (pay (viewOf d)),
        UInt64.ofNat ((viewOf d).minted.toNat + pay (viewOf d))⟩) d.c d.committed := took rfl
  have program : (Attempt.inputs d).key mintTo.progSlot = splTokenProgId := token
  have accounts : ((mintTo.entries (viewOf d) d.c.slot ⟨UInt64.ofNat (pay (viewOf d)),
      UInt64.ofNat ((viewOf d).minted.toNat + pay (viewOf d))⟩).list.map fun e => ((Attempt.inputs d).key e.1, e.2)) =
      SplMintTo.accounts d.mint.key d.dest.key d.auth.key := by rfl
  have bytes : (mintTo.data (viewOf d) d.c.slot ⟨UInt64.ofNat (pay (viewOf d)),
      UInt64.ofNat ((viewOf d).minted.toNat + pay (viewOf d))⟩).toBytes = SplMintTo.data (UInt64.ofNat (d.payout)) := by
    rw [show UInt64.ofNat (d.payout) = UInt64.ofNat (pay (viewOf d)) from rfl]
    rfl
  rw [program, accounts, bytes] at accepted
  exact accepted

/-- The accounts the token program looks at are not the two that the claim writes. -/
theorem claim_untouched (d : Claim) (ours : Ours d) {c₁ : Chain}
    (wrote : Wrote d.c c₁ d.pid (d.writes (claimH d.c.slot) (viewOf d)
      ⟨UInt64.ofNat (pay (viewOf d)), UInt64.ofNat ((viewOf d).minted.toNat + pay (viewOf d))⟩)) :
    [d.mint.key, d.dest.key, d.auth.key].Nodup ∧
      c₁.acctOrEmpty d.mint.key = d.mint.old ∧ c₁.acctOrEmpty d.dest.key = d.dest.old := by
  obtain ⟨distinct, count, -⟩ := ours
  have apart (i j : Fin ClaimAcc.count) (ne : i ≠ j) : d.key i ≠ d.key j := d.apart_of_distinct count distinct ne
  have same (i : Fin ClaimAcc.count) (p : i ≠ ClaimAcc.pool) (c : i ≠ ClaimAcc.chk) :
      c₁.acctOrEmpty (d.key i) = d.c.acctOrEmpty (d.key i) := wrote.others _ fun listed => by
    obtain ⟨w, inside, is⟩ := List.mem_map.mp listed
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp inside
    match j with
    | 0 => exact apart _ _ p.symm is
    | 1 => exact apart _ _ c.symm is
  refine ⟨?_, same ClaimAcc.mint (by decide) (by decide), same ClaimAcc.dest (by decide) (by decide)⟩
  show [d.key ClaimAcc.mint, d.key ClaimAcc.dest, d.key ClaimAcc.auth].Nodup
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, and_true,
    not_false_eq_true]
  exact ⟨⟨apart _ _ (by decide), apart _ _ (by decide)⟩, apart _ _ (by decide)⟩

theorem claim_amount (d : Claim) (ours : Ours d) : (UInt64.ofNat (d.payout)).toNat = d.payout := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, within⟩ := ours
  rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt]
  exact Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_add_left _ _) within) (UInt64.toNat_lt _)

theorem mintOp {mem : UInt64 → UInt8} {inv : CpiInvocation} {c : Chain} {mint dst auth : Pubkey}
    {amount : UInt64} (presents : Presents mem inv splTokenProgId (SplMintTo.data amount)
      (SplMintTo.accounts mint dst auth) c) : mem inv.dataPtr ∈ modelledTokenOps := by
  obtain ⟨_, _, _, s⟩ := SplMintTo.shown presents
  rw [s.op]
  decide

theorem claim_refusal (d : Claim) (not : ¬d.TokensReady) : d.after = d.c := by
  have failed : ¬d.ok := fun h => not (by
    have ours := (claim_both d h).1
    obtain ⟨c₁, mem, inv, mem', wrote, presents, accepted, -⟩ := claim_took d h
    obtain ⟨nodup, mint, dest⟩ := claim_untouched d ours wrote
    rw [d.policy.token_call presents.program (mintOp presents)] at accepted
    obtain ⟨⟨t1, t2, t4⟩, ⟨m1, m2⟩, ⟨m4, m5⟩, ⟨m3, t3⟩, ⟨r1, r2⟩⟩ :=
      SplMintTo.ready_of_accepted presents nodup accepted
    rw [mint] at m1 m2 m3 m4 m5 r1
    rw [dest] at t1 t2 t3 t4 r2
    rw [claim_amount d ours] at r1 r2
    exact ⟨m1, m2, m3, m4, m5, t1, t2, t3, t4, r1, r2⟩)
  unfold Attempt.after
  split
  · rename_i post run
    exact absurd ⟨post, run⟩ failed
  · rfl

theorem claim_tokens (d : Claim) (mintLive : d.mint.old.lamports ≠ 0)
    (destLive : d.dest.old.lamports ≠ 0) (h : d.ok) :
    Minted d.c d.after d.mint.key d.dest.key d.auth.key (UInt64.ofNat (d.payout)) := by
  have ours := (claim_both d h).1
  obtain ⟨c₁, mem, inv, mem', wrote, presents, accepted, answered⟩ := claim_took d h
  obtain ⟨nodup, mint, dest⟩ := claim_untouched d ours wrote
  rw [d.policy.token_call presents.program (mintOp presents)] at accepted
  obtain ⟨destination, mintAccount, allowed, arrived, supply, destinationBytes, mintBytes, lamports⟩ :=
    SplMintTo.minted_of_answered presents nodup accepted answered
  have mintAfter : d.after.acctOrEmpty d.mint.key = d.committed.acctOrEmpty d.mint.key :=
    d.after_acct h (.inl (by rw [lamports.2, mint]; exact mintLive))
  have destAfter : d.after.acctOrEmpty d.dest.key = d.committed.acctOrEmpty d.dest.key :=
    d.after_acct h (.inl (by rw [lamports.1, dest]; exact destLive))
  have mintNow : c₁.acctOrEmpty d.mint.key = d.c.acctOrEmpty d.mint.key := mint
  have destNow : c₁.acctOrEmpty d.dest.key = d.c.acctOrEmpty d.dest.key := dest
  unfold IsTokenAccount at destination
  rw [destNow] at destination arrived destinationBytes lamports
  rw [mintNow] at mintAccount allowed supply mintBytes lamports
  rw [← destAfter] at arrived destinationBytes lamports
  rw [← mintAfter] at supply mintBytes lamports
  exact ⟨destination, mintAccount, allowed, arrived, supply, destinationBytes, mintBytes, lamports⟩

theorem claim_onlyIf : Claim.OnlyIf := fun d h =>
  (allowed_iff d).mpr ⟨(claim_both d h).1, (claim_both d h).2.1⟩

theorem claim_effect : Claim.Effect := fun d h => (claim_both d h).2.2.1
theorem claim_poolStays : Claim.PoolStays := fun d h => (claim_both d h).2.2.2.1

theorem claim_chkMark (d : Claim) (h : d.ok) : byteArrayReadU32 d.chk.new.data 0 = CHECKPOINT :=
  (claim_both d h).2.2.2.2

theorem claim_works_holds : Claim.Works := fun d mintPlain destPlain allowed ready =>
  claim_works_tokens d mintPlain destPlain ((allowed_iff d).mp allowed).1 ((allowed_iff d).mp allowed).2 ready

theorem claim_tokenRefusal : Claim.TokenRefusal := fun d not => claim_refusal d not

theorem claim_tokens_holds : Claim.Tokens := fun d mintLive destLive h => claim_tokens d mintLive destLive h

#print axioms claim_onlyIf
#print axioms claim_effect
#print axioms claim_works_holds
#print axioms claim_tokenRefusal
#print axioms claim_tokens_holds

end Percolator.Incentives
