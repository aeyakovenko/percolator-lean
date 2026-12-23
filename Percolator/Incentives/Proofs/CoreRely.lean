import Percolator.Verify.Promise6ProgRg
import Percolator.Incentives.Proofs.HistoryStep
import Percolator.Incentives.Proofs.Init
import Percolator.Incentives.Proofs.SubmitWorks
import Percolator.Incentives.Proofs.CloseAppliedWorks
import Percolator.Incentives.Proofs.CloseCheckpointWorks
import Percolator.Incentives.Proofs.VetoRateWorks
import Percolator.Incentives.Proofs.VetoWeightEffect
import Percolator.Incentives.Proofs.VetoAddEffect
import Percolator.Incentives.Proofs.Claim

/-!
# Percolator.Incentives.Proofs.CoreRely

The new Incentives ops leave Core's accounts and the vault alone. So far for the ops that create no record: eight of
the fourteen, one of which calls the token program.
-/
set_option autoImplicit false

namespace Percolator.Incentives.CoreRelyProof

open LeanSVM LeanSVM.Verify LeanSVM.Verify.HandlerContract LeanSVM.Verify.ExitViewAuto
open Percolator.Verify.Promise6ProgRg Percolator.Verify.TypedChainComposition

/-- A token account keeps its mint, owner, delegate and close authority, and does not lose tokens. -/
def VaultKeeps (a b : ChainAcct) : Prop :=
  a.isInitSplTokenV1 → b.isInitSplTokenV1 ∧ b.splMint = a.splMint ∧ b.splOwner = a.splOwner ∧
    b.splDelegateOpt = a.splDelegateOpt ∧ b.splCloseAuthOpt = a.splCloseAuthOpt ∧ a.splAmount.toNat ≤ b.splAmount.toNat

/-- What one changed account may do: it was the program's and ends the program's or closed, it only gained lamports,
or it is the token program's and no token account in it lost tokens or changed hands. -/
def Kept (pid : Pubkey) (c c' : Chain) (k : Pubkey) : Prop :=
  ((c.acctOrEmpty k).owner = pid ∧ ((c'.acctOrEmpty k).owner = pid ∨ (c'.acctOrEmpty k).owner = systemProgId)) ∨
  (c'.acctOrEmpty k = { c.acctOrEmpty k with lamports := (c'.acctOrEmpty k).lamports } ∧
    (c.acctOrEmpty k).lamports.toNat ≤ (c'.acctOrEmpty k).lamports.toNat) ∨
  ((c.acctOrEmpty k).owner = splTokenProgId ∧ (c'.acctOrEmpty k).owner = splTokenProgId ∧
    (c'.acctOrEmpty k).lamports = (c.acctOrEmpty k).lamports ∧ VaultKeeps (c.acctOrEmpty k) (c'.acctOrEmpty k))

/-- Only the listed accounts change, each as `Kept` allows. -/
def Changed (pid : Pubkey) (c c' : Chain) : Prop :=
  ∃ keys : List Pubkey, (∀ k, k ∉ keys → c'.acctOrEmpty k = c.acctOrEmpty k) ∧ ∀ k ∈ keys, Kept pid c c' k

variable {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey} {pid : Pubkey}

private theorem commit_writable (post : SvmState) {k : Pubkey} (writable : metaIsWritable ms k = true) :
    ∃ b, (commitIx c ms sg post).accts k = some b ∧
      (commitTx c ms sg post).accts k = if b.lamports == 0 then none else some b := by
  obtain ⟨j, hj, key, first, tx⟩ := commitTx_writable_slot c ms sg post writable
  obtain ⟨i, hi, key', first', step⟩ := DslCreateRecord.commitIx_writable_slot c ms sg post writable
  have same : i = j := txAccSpecs_nonDup_unique c ms sg hi hj first' first (key'.trans key.symm)
  subst same
  exact ⟨_, step, tx⟩

theorem coreRely_of_changed {w : TypedWorld} {post : SvmState} (notCore : pid ≠ w.progId)
    (coreSys : w.progId ≠ systemProgId) (coreSpl : w.progId ≠ splTokenProgId) (notSpl : pid ≠ splTokenProgId)
    (live : ExistingFunded c ms) (changed : Changed pid c (commitIx c ms sg post)) :
    CoreRely w c (commitTx c ms sg post) := by
  obtain ⟨keys, only, kept⟩ := changed
  have empty : ∀ k, c.accts k = none → (c.acctOrEmpty k).owner = systemProgId := by
    intro k none
    simp only [Chain.acctOrEmpty, none]
    rfl
  -- an account that the program did not own gains lamports at most, or is a token or mint account
  have other : ∀ k a, c.accts k = some a → metaIsWritable ms k = true → a.owner ≠ pid →
      ∃ b, (commitTx c ms sg post).accts k = some b ∧ (b = { a with lamports := b.lamports } ∨
        (a.owner = splTokenProgId ∧ b.owner = splTokenProgId ∧ VaultKeeps a b)) := by
    intro k a get writable notOurs
    obtain ⟨b, step, tx⟩ := commit_writable (c := c) (sg := sg) post writable
    have was : c.acctOrEmpty k = a := by simp [Chain.acctOrEmpty, get]
    have now : (commitIx c ms sg post).acctOrEmpty k = b := by simp [Chain.acctOrEmpty, step]
    have gained : a.lamports.toNat ≤ b.lamports.toNat ∧ (b = { a with lamports := b.lamports } ∨
        (a.owner = splTokenProgId ∧ b.owner = splTokenProgId ∧ VaultKeeps a b)) := by
      by_cases listed : k ∈ keys
      · rcases kept k listed with ⟨ours, -⟩ | ⟨same, more⟩ | ⟨spl, spl', same, frame⟩
        · exact absurd (was ▸ ours) notOurs
        · rw [now, was] at same more
          exact ⟨more, .inl same⟩
        · rw [now] at spl'
          rw [now, was] at same frame
          rw [was] at spl
          exact ⟨Nat.le_of_eq (congrArg UInt64.toNat same).symm, .inr ⟨spl, spl', frame⟩⟩
      · have same := only k listed
        rw [now, was] at same
        subst same
        exact ⟨Nat.le_refl _, .inl rfl⟩
    have funded : b.lamports ≠ 0 := fun zero => by
      refine live k writable a get (UInt64.toNat_inj.mp ?_)
      have more := gained.1
      rw [zero] at more
      exact Nat.le_zero.mp more
    refine ⟨b, ?_, gained.2⟩
    rw [tx, beq_false_of_ne funded]
    rfl
  refine ⟨fun k a get own => ?_, fun k a' after own initialised => ?_, fun vA get token splOwner _ _ => ?_⟩
  · cases writable : metaIsWritable ms k with
    | false => exact ⟨a.lamports, (commitTx_readOnly_eq c ms sg post writable).trans get⟩
    | true =>
      obtain ⟨b, stays, same | ⟨spl, -⟩⟩ := other k a get writable (fun ours => notCore (ours.symm.trans own))
      · exact ⟨b.lamports, stays.trans (congrArg some same)⟩
      · exact absurd (own.symm.trans spl) coreSpl
  · cases writable : metaIsWritable ms k with
    | false =>
      rw [commitTx_readOnly_eq c ms sg post writable] at after
      exact ⟨a', a'.lamports, after, rfl⟩
    | true =>
      obtain ⟨b, step, tx⟩ := commit_writable (c := c) (sg := sg) post writable
      rw [tx] at after
      split at after
      · cases after
      cases after
      have now : (commitIx c ms sg post).acctOrEmpty k = a' := by simp [Chain.acctOrEmpty, step]
      -- the account was there and was not the program's
      have old : (c.acctOrEmpty k).owner ≠ pid → (a' = { c.acctOrEmpty k with lamports := a'.lamports }) →
          ∃ a lam, c.accts k = some a ∧ a' = { a with lamports := lam } := by
        intro _ same
        cases get : c.accts k with
        | none =>
          have system := empty k get
          rw [same] at own
          exact absurd (own.symm.trans system) coreSys
        | some a =>
          have was : c.acctOrEmpty k = a := by simp [Chain.acctOrEmpty, get]
          exact ⟨a, a'.lamports, rfl, was ▸ same⟩
      by_cases listed : k ∈ keys
      · rcases kept k listed with ⟨ours, ends⟩ | ⟨same, -⟩ | ⟨-, spl, -, -⟩
        · rw [now, own] at ends
          exact absurd ends (fun h => h.elim (fun h => notCore h.symm) coreSys)
        · rw [now] at same
          refine old (fun ours => ?_) same
          rw [same] at own
          exact notCore (ours.symm.trans own)
        · rw [now] at spl
          exact absurd (own.symm.trans spl) coreSpl
      · have same := only k listed
        rw [now] at same
        refine old (fun ours => ?_) (by rw [← same])
        rw [same] at own
        exact notCore (ours.symm.trans own)
  · have tokenOwner : vA.owner = splTokenProgId := token.1
    cases writable : metaIsWritable ms w.vaultKey with
    | false =>
      exact ⟨vA, (commitTx_readOnly_eq c ms sg post writable).trans get, token, rfl, rfl, rfl, rfl, Nat.le_refl _⟩
    | true =>
      obtain ⟨b, stays, same | ⟨-, -, frame⟩⟩ :=
        other _ vA get writable (tokenOwner ▸ fun h => notSpl h.symm)
      · rw [same] at stays
        exact ⟨_, stays, token, rfl, rfl, rfl, rfl, Nat.le_refl _⟩
      · exact ⟨b, stays, frame token⟩

/-! ### The accounts of one call -/

section
variable {entry : Ptr → SolanaM Unit} {op : UInt8} {n : Nat} {d : Attempt entry op n} {R : Type}

/-- A record of the program whose data only changed. -/
private theorem kept_data (h : d.ok) (i : Fin n) (read : ByteArray → R)
    (owner : (d.account i read).old.owner = d.pid) (changes : (d.account i read).OnlyDataChanges) :
    Kept d.pid d.c d.committed (d.account i read).key := by
  obtain ⟨funded, same, -⟩ := changes
  have live : (d.after.acctOrEmpty (d.account i read).key).lamports ≠ 0 := by
    have l := congrArg (·.lamports) same
    exact fun zero => funded (l.symm.trans zero)
  have at_ := d.after_survivor h live
  have now : (d.committed.acctOrEmpty (d.account i read).key).owner = (d.account i read).old.owner := by
    rw [← at_]
    exact congrArg (·.owner) same
  exact .inl ⟨owner, .inl (now.trans owner)⟩

/-- A record of the program that the call closed. -/
private theorem kept_closed (i : Fin n) (read : ByteArray → R) (owner : (d.account i read).old.owner = d.pid)
    (closed : (d.account i read).Closed) : Kept d.pid d.c d.committed (d.account i read).key :=
  .inl ⟨owner, .inr closed.2.2⟩

/-- An account that only gained lamports. -/
private theorem kept_gain (h : d.ok) (i : Fin n) (read : ByteArray → R) {more : Nat}
    (sum : (d.account i read).new.lamports.toNat = (d.account i read).old.lamports.toNat + more)
    (some : 0 < more)
    (same : (d.account i read).new = { (d.account i read).old with lamports := (d.account i read).new.lamports }) :
    Kept d.pid d.c d.committed (d.account i read).key := by
  have live : (d.after.acctOrEmpty (d.account i read).key).lamports ≠ 0 := fun zero => by
    have z : (d.account i read).new.lamports.toNat = 0 := congrArg UInt64.toNat zero
    omega
  have at_ : (d.account i read).new = d.committed.acctOrEmpty (d.account i read).key := d.after_survivor h live
  refine .inr (.inl ⟨at_ ▸ same, ?_⟩)
  change (d.account i read).old.lamports.toNat ≤ (d.committed.acctOrEmpty (d.account i read).key).lamports.toNat
  rw [← at_, sum]
  exact Nat.le_add_right _ _

/-- A token or mint account of which only some data bytes changed. -/
private theorem kept_token (h : d.ok) (i : Fin n) (read : ByteArray → R)
    (owner : (d.account i read).old.owner = splTokenProgId)
    (live : (d.account i read).old.lamports ≠ 0)
    (now : (d.account i read).new.owner = splTokenProgId)
    (lamports : (d.account i read).new.lamports = (d.account i read).old.lamports)
    (frame : VaultKeeps (d.account i read).old (d.account i read).new) :
    Kept d.pid d.c d.committed (d.account i read).key := by
  have alive : (d.after.acctOrEmpty (d.account i read).key).lamports ≠ 0 := fun zero =>
    live (lamports.symm.trans zero)
  have at_ : (d.account i read).new = d.committed.acctOrEmpty (d.account i read).key := d.after_survivor h alive
  rw [at_] at now lamports frame
  exact .inr (.inr ⟨owner, now, lamports, frame⟩)

private theorem lamports_pos {a : ChainAcct} {pid : Pubkey} {size : UInt64} {tag : UInt32}
    (record : IsRecord a pid size tag) : 0 < a.lamports.toNat :=
  Nat.pos_of_ne_zero fun zero => record.1 (UInt64.toNat_inj.mp zero)

end

/-! ### The ops that create no record -/

theorem init_changed (d : Init) (h : d.ok) : Changed d.pid d.c d.committed := by
  obtain ⟨-, -, -, -, -, cfg, -⟩ := init_onlyIf d h
  have effect := init_effect d h
  refine ⟨[d.cfg.key], effect.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2, fun k member => ?_⟩
  obtain rfl := List.mem_singleton.mp member
  exact kept_data h _ _ cfg.2.1 effect.1

theorem submit_changed (d : Submit) (h : d.ok) : Changed d.pid d.c d.committed := by
  obtain ⟨-, -, -, -, -, -, matching, ready, -⟩ := submit_onlyIf d h
  obtain ⟨-, -, poolData, -, -, -, -, -, -, -, -, -, chkData, only⟩ := submit_scores d h
  refine ⟨[d.pool.key, d.chk.key], only, fun k member => ?_⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl
  · exact kept_data h _ _ matching.2.1.2.1 poolData
  · exact kept_data h _ _ ready.1.2.1 chkData

theorem closeCheckpoint_changed (d : CloseCheckpoint) (h : d.ok) : Changed d.pid d.c d.committed := by
  obtain ⟨-, -, -, -, -, -, -, chk, -⟩ := closeCheckpoint_onlyIf d h
  obtain ⟨closed, sum, same, only⟩ := closeCheckpoint_effect d h
  refine ⟨[d.chk.key, d.owner.key], only, fun k member => ?_⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl
  · exact kept_closed _ _ chk.2.1 closed
  · exact kept_gain h _ _ sum (lamports_pos chk) same

theorem closeApplied_changed (d : CloseApplied) (h : d.ok) : Changed d.pid d.c d.committed := by
  obtain ⟨-, -, -, -, -, record, -⟩ := closeApplied_onlyIf d h
  obtain ⟨closed, sum, same, only⟩ := closeApplied_effect d h
  refine ⟨[d.applied.key, d.payer.key], only, fun k member => ?_⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl
  · exact kept_closed _ _ record.2.1 closed
  · exact kept_gain h _ _ sum (lamports_pos record) same

theorem vetoRate_changed (d : VetoRate) (h : d.ok) : Changed d.pid d.c d.committed := by
  obtain ⟨-, -, -, vetoed, -⟩ := vetoRate_onlyIf d h
  obtain ⟨-, data, only⟩ := vetoRate_effect d h
  refine ⟨[d.cfg.key], only, fun k member => ?_⟩
  obtain rfl := List.mem_singleton.mp member
  exact kept_data h _ _ vetoed.2.1.2.1 data

theorem vetoWeight_changed (d : VetoWeight) (h : d.ok) : Changed d.pid d.c d.committed := by
  obtain ⟨-, -, -, vetoed, pending, -⟩ := vetoWeight_onlyIf d h
  obtain ⟨-, -, -, cfgData, targetData, only⟩ := vetoWeight_effect d h
  refine ⟨[d.cfg.key, d.target.key], only, fun k member => ?_⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl
  · exact kept_data h _ _ vetoed.2.1.2.1 cfgData
  · exact kept_data h _ _ pending.2.1.2.1 targetData

theorem vetoAdd_changed (d : VetoAdd) (h : d.ok) : Changed d.pid d.c d.committed := by
  obtain ⟨-, -, -, vetoed, pending, -⟩ := vetoAdd_onlyIf d h
  obtain ⟨closed, sum, same, -, -, -, cfgData, only⟩ := vetoAdd_effect d h
  refine ⟨[d.cfg.key, d.target.key, d.payer.key], only, fun k member => ?_⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl
  · exact kept_data h _ _ vetoed.2.1.2.1 cfgData
  · exact kept_closed _ _ pending.2.1.2.1 closed
  · exact kept_gain h _ _ sum (lamports_pos pending.2.1) same

theorem claim_changed (d : Claim) (live : ExistingFunded d.c d.metas) (h : d.ok) :
    Changed d.pid d.c d.committed := by
  obtain ⟨-, -, -, -, -, -, -, pool, chk, -, -, -, -, -, -, -, -, unclaimed, -, -, -, -, -, -, mintWritable,
    destWritable, -⟩ := claim_onlyIf d h
  obtain ⟨chkAfter, chkData, -, -, poolData, -, only⟩ := claim_effect d h
  -- the mint and the destination are there, so they hold lamports
  have funded : ∀ k, metaIsWritable d.metas k = true → (d.c.acctOrEmpty k).owner = splTokenProgId →
      (d.c.acctOrEmpty k).lamports ≠ 0 := by
    intro k writable owner
    cases get : d.c.accts k with
    | none =>
      simp only [Chain.acctOrEmpty, get] at owner
      exact absurd owner (by decide)
    | some a =>
      simpa only [Chain.acctOrEmpty, get, Option.getD_some] using live k writable a get
  -- a refused `MintTo` leaves everything as it was, the checkpoint unclaimed
  have ready : d.TokensReady := by
    refine Classical.byContradiction fun not => ?_
    have same : d.chk.after = d.chk.before :=
      congrArg (fun db : Chain => d.chk.read (db.acctOrEmpty d.chk.key).data) (claim_tokenRefusal d not)
    have marked := congrArg (·.hasClaimed) (chkAfter.symm.trans same)
    exact absurd (marked.trans unclaimed) (by decide : (1 : UInt8) ≠ 0)
  have minted : Minted d.c d.after d.mint.key d.dest.key d.auth.key (UInt64.ofNat d.payout) := by
    have mintThere := funded d.mint.key mintWritable ready.1
    have destThere := funded d.dest.key destWritable ready.2.2.2.2.2.1
    exact claim_tokens_holds d mintThere destThere h
  have mintLive := funded d.mint.key mintWritable ready.1
  have destLive := funded d.dest.key destWritable ready.2.2.2.2.2.1
  refine ⟨[d.pool.key, d.chk.key, d.mint.key, d.dest.key], only, fun k member => ?_⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl
  · exact kept_data h _ _ pool.2.1 poolData
  · exact kept_data h _ _ chk.2.1 chkData
  · obtain ⟨owner, size, -, -⟩ := minted.mintBytes
    refine kept_token h _ _ ready.1 mintLive (owner.trans ready.1) minted.lamports.2 fun token => ?_
    exact absurd (token.2.1.symm.trans minted.mintAccount.2) (by decide)
  · obtain ⟨owner, size, -, bytes⟩ := minted.destinationBytes
    have spl := ready.2.2.2.2.2.1
    refine kept_token h _ _ spl destLive (owner.trans spl) minted.lamports.1 fun token => ?_
    have key : ∀ off, off + 32 ≤ 64 →
        byteArrayReadPubkey d.dest.new.data off = byteArrayReadPubkey d.dest.old.data off := fun off le =>
      LeanSVM.Verify.MemBytes.byteArrayReadPubkey_congr fun i small => bytes _ (.inl (by omega))
    have word : ∀ off, 72 ≤ off → byteArrayReadU32 d.dest.new.data off = byteArrayReadU32 d.dest.old.data off :=
      fun off le => LeanSVM.Verify.MemBytes.byteArrayReadU32_congr fun i _ => bytes _ (.inr (by omega))
    refine ⟨⟨owner.trans token.1, size.trans token.2.1, (bytes 108 (.inr (by decide))).trans token.2.2⟩,
      key 0 (by decide), key 32 (by decide), word 72 (by decide), word 129 (by decide), ?_⟩
    exact Nat.le_trans (Nat.le_add_right _ _) (Nat.le_of_eq minted.arrived.symm)

/-- The ops that create a record. Each calls the System program. -/
def Calling (op : UInt8) : Prop := op = 1 ∨ op = 4 ∨ op = 5 ∨ op = 9 ∨ op = 12 ∨ op = 13

instance (op : UInt8) : Decidable (Calling op) := by
  unfold Calling
  infer_instance

/-- What a world of programs gives: Core is not the System program, not SPL Token and not this program, and this
program is not SPL Token. So a minted token account and a paying wallet are never Core accounts. -/
structure ProgramIds (core pid : Pubkey) : Prop where
  coreNotSystem : core ≠ systemProgId
  coreNotToken : core ≠ splTokenProgId
  coreNotThis : pid ≠ core
  thisNotToken : pid ≠ splTokenProgId

/-- **An instruction of the new module whose op creates no record keeps what Core relies on.** -/
theorem coreRely_no_create {w : TypedWorld} {ix : ByteArray} {hCpi : VerifyCpiHandler}
    (ids : ProgramIds w.progId pid) (policy : CpiPolicyNested pid hCpi) (bounds : AgaveTxBounds c ms sg ix)
    (live : ExistingFunded c ms) (quiet : ¬ Calling (byteArrayRead ix 0)) :
    CoreRely w c (executeChainTxnWithCpi c pid Percolator.Incentives.entry ms sg ix hCpi) := by
  refine executeChainTxnWithCpi_preserves (coreRely_of_accts_eq rfl) fun post run => ?_
  refine coreRely_of_changed ids.coreNotThis ids.coreNotSystem ids.coreNotToken ids.thisNotToken live ?_
  rw [entry_rows] at run
  have ran : RanCalling (CheckedDispatch.dispatchRows rows Err.invalidInstructionData) c ms sg ix pid
      (commitIx c ms sg post) post.cpiCalls :=
    ⟨serializeTxWithCpi c ms sg ix pid hCpi, post, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, policy, unlinked_nil,
      run, rfl, rfl⟩
  obtain ⟨long, handler, member, done⟩ := RanCalling.row bounds ran (by decide)
  have go : ∀ (op : UInt8) (n : Nat) (one : Ptr → SolanaM Unit), byteArrayRead ix 0 = op →
      RanCalling (CheckedDispatch.exactly n one refused) c ms sg ix pid (commitIx c ms sg post) post.cpiCalls →
      n < 2 ^ 64 → (∀ d : Attempt entry op n, d.c = c → d.metas = ms → d.ok → Changed d.pid d.c d.committed) →
      Changed pid c (commitIx c ms sg post) := by
    intro op n one byte exact small holds
    obtain ⟨count, -⟩ := RanCalling.exactly bounds exact small
    let d : Attempt entry op n :=
      { c := c, pid := pid, sg := sg, ix := ix, metas := ms, cpi := hCpi,
        linked := (serializeTxWithCpi c ms sg ix pid hCpi).linkedCalleeProgs,
        returns := (serializeTxWithCpi c ms sg ix pid hCpi).cpiReturnDataHandler,
        enough := Nat.le_of_eq count.symm, fits := bounds, opcode := ⟨long, byte⟩, policy := policy,
        unlinked := unlinked_nil }
    have run' : entry ACC_MEM_LO d.start = .ok () post := by
      exact (congrFun (congrFun entry_rows ACC_MEM_LO) d.start).trans run
    have after : d.committed = commitIx c ms sg post := by
      show (match entry ACC_MEM_LO d.start with
        | .ok _ post => commitIx d.c d.metas d.sg post
        | .err _ _ => d.c) = _
      rw [run']
    have := holds d rfl rfl ⟨post, run'⟩
    rwa [after] at this
  simp only [rows, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at member
  have calling : ∀ op : UInt8, byteArrayRead ix 0 = op → Calling op → Changed pid c (commitIx c ms sg post) :=
    fun _ byte is => absurd (byte ▸ is) quiet
  rcases member with ⟨h, rfl⟩ | ⟨h, rfl⟩ | ⟨h, rfl⟩ | ⟨h, rfl⟩ | ⟨h, rfl⟩ | ⟨h, rfl⟩ | ⟨h, rfl⟩ | ⟨h, rfl⟩ |
    ⟨h, rfl⟩ | ⟨h, rfl⟩ | ⟨h, rfl⟩ | ⟨h, rfl⟩ | ⟨h, rfl⟩ | ⟨h, rfl⟩
  · exact go 0 _ _ h done (by decide) fun d _ _ => init_changed d
  · exact calling 1 h (by decide)
  · exact go 2 _ _ h done (by decide) fun d _ _ => submit_changed d
  · exact go 3 _ _ h done (by decide) fun d same metas => claim_changed d (by rw [same, metas]; exact live)
  · exact calling 4 h (by decide)
  · exact calling 5 h (by decide)
  · exact go 6 _ _ h done (by decide) fun d _ _ => closeCheckpoint_changed d
  · exact go 7 _ _ h done (by decide) fun d _ _ => closeApplied_changed d
  · exact go 8 _ _ h done (by decide) fun d _ _ => vetoRate_changed d
  · exact calling 9 h (by decide)
  · exact go 10 _ _ h done (by decide) fun d _ _ => vetoWeight_changed d
  · exact go 11 _ _ h done (by decide) fun d _ _ => vetoAdd_changed d
  · exact calling 12 h (by decide)
  · exact calling 13 h (by decide)

end Percolator.Incentives.CoreRelyProof

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Incentives.CoreRelyProof."
