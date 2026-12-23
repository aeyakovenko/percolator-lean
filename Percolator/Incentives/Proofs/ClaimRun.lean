import LeanSVM.Verify.MintToAccepted
import Percolator.Incentives.Proofs.ClaimAllowed

/-!
# Percolator.Incentives.Proofs.ClaimRun

Not yet part of the deployed program: the Incentives module still runs the old handlers.

What a successful claim did, and that an allowed claim succeeds when the token program accepts.
-/
set_option autoImplicit false

namespace Percolator.Incentives

open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.VerifiedHandler LeanSVM.Verify.DslMultiWrite
open LeanSVM.Verify.DslBoundCpiExt LeanSVM.Verify.DslPdaExt LeanSVM.Verify.DslGenericEntry

def Claim.Did (d : Claim) : Prop :=
  d.chk.after = { d.chk.before with hasClaimed := 1, reservedHead := 0, reservedHead2 := 0 } ∧ d.chk.OnlyDataChanges ∧
  d.pool.after.totalMinted.toNat = d.pool.before.totalMinted.toNat + d.payout ∧
  d.pool.after = { d.pool.before with totalMinted := d.pool.after.totalMinted } ∧ d.pool.OnlyDataChanges ∧
  (∃ made, d.calls = [made] ∧
    made.Is d.token.key [(d.mint.key, true, false), (d.dest.key, true, false), (d.auth.key, false, true)]
      (7 :: u64ToLeBytes (UInt64.ofNat (d.payout)))) ∧
  d.OnlyChanges [d.pool.key, d.chk.key, d.mint.key, d.dest.key]
def withData (a : ChainAcct) (w : HandlerContract.Contract.Words) : ChainAcct :=
  { a with data := DslLifecycle.applyWordsBytes a.data w }

theorem claim_both (d : Claim) (h : d.ok) : Ours d ∧ d.token.key = splTokenProgId ∧ Claim.Did d ∧
    byteArrayReadU32 d.pool.new.data 0 = POOL ∧ byteArrayReadU32 d.chk.new.data 0 = CHECKPOINT := by
  obtain ⟨meets, pda, made⟩ := d.met_signed claim
    (show entry = CheckedDispatch.dispatchRows (rows.set 3 (3, CheckedDispatch.exactly 8
        (Handler.signedEntry mintAuthority claim mintTo (fun _ _ _ => true)) Err.invalidArgument))
        Err.invalidInstructionData by rw [entry_rows]; unfold rows claimEntry; rw [signed_eq]; rfl)
    (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))) (claim_safe d.c.slot)
    (claim_bounded d.c.slot) sized h
  have ours := (claim_iff d).mp ⟨meets, pda⟩
  obtain ⟨count, distinct, -, v, new, read, computed⟩ := meets
  obtain ⟨made, -⟩ := made v new read computed
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, rfl⟩ := (reads_iff d v).mp read
  obtain ⟨-, -, -, -, -, within, rfl⟩ := (computed_iff d _ new).mp computed
  obtain ⟨called, wrote, program⟩ := made
  refine ⟨ours, program rfl _ rfl, ?_⟩
  obtain ⟨-, -, -, -, -, -, -, -, -, pool, chk, -⟩ := ours
  have payNat : (UInt64.ofNat (pay (viewOf d))).toNat = d.payout := by
    change (UInt64.ofNat (pay (viewOf d))).toNat = pay (viewOf d)
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_add_left _ _) within)
      (UInt64.toNat_lt _))]
  have apart (i j : Fin ClaimAcc.count) (ne : i ≠ j) : d.key i ≠ d.key j := d.apart_of_distinct count distinct ne
  have changed (i : Fin ClaimAcc.count) (words : HandlerContract.Contract.Words)
      (record : (d.c.acctOrEmpty (d.key i)).lamports ≠ 0)
      (free : d.key i ∉ [d.key ClaimAcc.mint, d.key ClaimAcc.dest])
      (listed : (d.key i, words) ∈ d.writes (claimH d.c.slot) (viewOf d)
        ⟨UInt64.ofNat (pay (viewOf d)), UInt64.ofNat ((viewOf d).minted.toNat + pay (viewOf d))⟩) :
      d.after.acctOrEmpty (d.key i) = withData (d.c.acctOrEmpty (d.key i)) words := by
    have get : d.c.accts (d.key i) = some (d.c.acctOrEmpty (d.key i)) := by
      revert record
      unfold Chain.acctOrEmpty
      cases d.c.accts (d.key i) with
      | none => exact fun h => absurd rfl h
      | some a => exact fun _ => rfl
    have is : d.committed.acctOrEmpty (d.key i) = withData (d.c.acctOrEmpty (d.key i)) words := by
      have written := wrote.written (d.key i, words) listed free _ get
      rw [show afterWrites _ words = _ from DslLifecycle.contract_words_apply_data ..] at written
      simp only [Chain.acctOrEmpty, written]
      rfl
    exact (d.after_acct h (.inl (is ▸ record))).trans is
  have poolNew : d.pool.new = withData d.pool.old
      (EpochPool.set [.totalMinted (UInt64.ofNat (d.pool.before.totalMinted.toNat + pay (viewOf d)))]).words :=
    changed ClaimAcc.pool _ pool.1 (by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
      exact ⟨apart _ _ (by decide), apart _ _ (by decide)⟩) (List.mem_ofFn.mpr ⟨0, rfl⟩)
  have chkNew : d.chk.new = withData d.chk.old (ReceiptCheckpoint.set [.header 1 0 0]).words :=
    changed ClaimAcc.chk _ chk.1 (by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
      exact ⟨apart _ _ (by decide), apart _ _ (by decide)⟩) (List.mem_ofFn.mpr ⟨1, rfl⟩)
  have poolRead : d.pool.after = { d.pool.before with
      totalMinted := UInt64.ofNat (d.pool.before.totalMinted.toNat + pay (viewOf d)) } := by
    change EpochPool.readBytes d.pool.new.data = _
    rw [poolNew]
    unfold withData
    dsimp only
    rw [EpochPool.readBytes_set d.pool.old.data [.totalMinted _] (show 104 ≤ d.pool.old.data.size from
      Nat.le_of_eq pool.2.2.1.symm)]
    rfl
  have chkRead : d.chk.after = { d.chk.before with hasClaimed := 1, reservedHead := 0, reservedHead2 := 0 } := by
    change ReceiptCheckpoint.readBytes d.chk.new.data = _
    rw [chkNew]
    unfold withData
    dsimp only
    rw [ReceiptCheckpoint.readBytes_set d.chk.old.data [.header 1 0 0] (show 160 ≤ d.chk.old.data.size from
      Nat.le_of_eq chk.2.2.1.symm)]
    rfl
  have poolMark : byteArrayReadU32 d.pool.new.data 0 = POOL := by
    rw [poolNew]
    unfold withData
    dsimp only
    rw [EpochPool.set_marker _ _ (show 104 ≤ d.pool.old.data.size from Nat.le_of_eq pool.2.2.1.symm)]
    · rfl
    · exact pool.2.2.2
  have chkMark : byteArrayReadU32 d.chk.new.data 0 = CHECKPOINT := by
    rw [chkNew]
    unfold withData
    dsimp only
    rw [ReceiptCheckpoint.set_marker _ _ (show 160 ≤ d.chk.old.data.size from Nat.le_of_eq chk.2.2.1.symm)]
    · rfl
    · exact chk.2.2.2
  refine ⟨?_, poolMark, chkMark⟩
  refine ⟨chkRead, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨chk.1, by rw [chkNew]; rfl, ?_⟩
    rw [chkNew]
    exact DslLifecycle.applyWordsBytes_size _ _
  · rw [poolRead]
    dsimp only
    change (UInt64.ofNat (d.pool.before.totalMinted.toNat + pay (viewOf d))).toNat = _
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (show d.pool.before.totalMinted.toNat + pay (viewOf d) < 2 ^ 64 from
      Nat.lt_of_le_of_lt within (UInt64.toNat_lt _))]
    rfl
  · rw [poolRead]
  · refine ⟨pool.1, by rw [poolNew]; rfl, ?_⟩
    rw [poolNew]
    exact DslLifecycle.applyWordsBytes_size _ _
  · obtain ⟨one, single, is⟩ := called
    refine ⟨one, single, ?_⟩
    rw [show UInt64.ofNat (d.payout) = UInt64.ofNat (pay (viewOf d)) from rfl]
    exact is
  · intro k out
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at out
    refine wrote.others k (fun member => ?_) (by
      show k ∉ [d.key ClaimAcc.mint, d.key ClaimAcc.dest]
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
      exact ⟨out.2.2.1, out.2.2.2⟩)
    obtain ⟨p, listed, rfl⟩ := List.mem_map.mp member
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp listed
    match j with
    | 0 => exact out.1 rfl
    | 1 => exact out.2.1 rfl

/-- Works, with the token program's acceptance still a premise. -/
theorem claim_works (d : Claim) (ours : Ours d) (token : d.token.key = splTokenProgId)
    (mintPlain : d.mint.old.executable = false) (destPlain : d.dest.old.executable = false)
    (accepts : d.CalleeAccepts (claimH d.c.slot) mintTo (viewOf d)
      ⟨UInt64.ofNat (pay (viewOf d)), UInt64.ofNat ((viewOf d).minted.toNat + pay (viewOf d))⟩) : d.ok := by
  have both := (claim_iff d).mpr ours
  obtain ⟨distinct, count, len, -, -, -, wm, wd, -⟩ := ours
  refine d.meets_signed claim (authority := mintAuthority) (call := mintTo) (when_ := fun _ _ _ => true)
    (dupErr := Err.invalidAccountData) (op := 3) (tooMany := Err.invalidArgument) (bad := Err.invalidInstructionData)
    (owned := rfl) (unsigned := fun _ _ _ => rfl)
    (show entry = CheckedDispatch.dispatchRows (rows.set 3 (3, CheckedDispatch.exactly 8
        (Handler.signedEntry mintAuthority claim mintTo (fun _ _ _ => true)) Err.invalidArgument))
        Err.invalidInstructionData by rw [entry_rows]; unfold rows claimEntry; rw [signed_eq]; rfl)
    (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))) (claim_safe d.c.slot)
    (claim_bounded d.c.slot) sized
    (fun p listed => by
      rcases List.mem_singleton.mp listed with rfl
      decide)
    (show UInt64.toNat 1 ≤ d.ix.size by rw [len]; decide) both.1
    (by simp [mintAuthority, DslPdaExt.PdaCheck.bounded, DslPdaExt.PdaSeeds.fits,
      DslPdaExt.PdaSeedItem.fits, Query.Key.fits]) both.2 ?_
  intro v new read computed _
  obtain ⟨-, -, -, -, -, -, -, -, -, rfl⟩ := (reads_iff d v).mp read
  obtain ⟨-, -, -, -, -, -, rfl⟩ := (computed_iff d _ new).mp computed
  have apart (i j : Fin ClaimAcc.count) (ne : i ≠ j) : d.key i ≠ d.key j := d.apart_of_distinct count distinct ne
  refine ⟨⟨token, ?_, ?_, ?_⟩, accepts⟩
  · show [d.key ClaimAcc.mint, d.key ClaimAcc.dest, d.key ClaimAcc.auth].Nodup
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, and_true,
      not_false_eq_true]
    exact ⟨⟨apart _ _ (by decide), apart _ _ (by decide)⟩, apart _ _ (by decide)⟩
  · intro e listed writable
    change e ∈ [(ClaimAcc.mint, true, false), (ClaimAcc.dest, true, false), (ClaimAcc.auth, false, true)] at listed
    simp only [List.mem_cons, List.not_mem_nil, or_false] at listed
    rcases listed with rfl | rfl | rfl
    · exact ⟨wm, mintPlain⟩
    · exact ⟨wd, destPlain⟩
    · exact absurd writable (by decide)
  · intro e listed signer
    change e ∈ [(ClaimAcc.mint, true, false), (ClaimAcc.dest, true, false), (ClaimAcc.auth, false, true)] at listed
    simp only [List.mem_cons, List.not_mem_nil, or_false] at listed
    rcases listed with rfl | rfl | rfl
    · exact absurd signer (by decide)
    · exact absurd signer (by decide)
    · exact List.mem_cons_self

theorem claim_works_tokens (d : Claim) (mintPlain : d.mint.old.executable = false)
    (destPlain : d.dest.old.executable = false) (ours : Ours d) (token : d.token.key = splTokenProgId)
    (ready : d.TokensReady) : d.ok := by
  have small : d.payout < 2 ^ 64 := by
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, within⟩ := ours
    exact Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_add_left _ _) within) (UInt64.toNat_lt _)
  have amount : (UInt64.ofNat (d.payout)).toNat = d.payout := by rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt small]
  obtain ⟨distinct, count, -⟩ := id ours
  have apart (i j : Fin ClaimAcc.count) (ne : i ≠ j) : d.key i ≠ d.key j := d.apart_of_distinct count distinct ne
  refine claim_works d ours token mintPlain destPlain fun c₁ wrote => ?_
  have same (i : Fin ClaimAcc.count) (p : i ≠ ClaimAcc.pool) (c : i ≠ ClaimAcc.chk) :
      c₁.acctOrEmpty (d.key i) = d.c.acctOrEmpty (d.key i) := wrote.others _ fun listed => by
    obtain ⟨w, inside, is⟩ := List.mem_map.mp listed
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp inside
    match j with
    | 0 => exact apart _ _ p.symm is
    | 1 => exact apart _ _ c.symm is
  have nodup : [d.key ClaimAcc.mint, d.key ClaimAcc.dest, d.key ClaimAcc.auth].Nodup := by
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, and_true,
      not_false_eq_true]
    exact ⟨⟨apart _ _ (by decide), apart _ _ (by decide)⟩, apart _ _ (by decide)⟩
  obtain ⟨m1, m2, m3, m4, m5, t1, t2, t3, t4, r1, r2⟩ := ready
  have mint : c₁.acctOrEmpty (d.inputs.key 4) = d.mint.old := same _ (by decide) (by decide)
  have dest : c₁.acctOrEmpty (d.inputs.key 5) = d.dest.old := same _ (by decide) (by decide)
  refine SplMintTo.accepts_of_ready d.policy nodup (amount := UInt64.ofNat (d.payout))
    ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp only [IsTokenAccount, mint, dest, amount]
  · exact ⟨t1, t2, t4⟩
  · exact ⟨m1, m2⟩
  · exact ⟨m4, m5⟩
  · exact ⟨m3, t3⟩
  · exact ⟨r1, r2⟩

end Percolator.Incentives
