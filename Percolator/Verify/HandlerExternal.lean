import LeanSVM.Verify.PromiseHandler
import LeanSVM.Verify.PromiseWords
import Percolator.Verify.HandlerExternalWrote
import Percolator.Verify.Promise6ProgRg

/-!
# A program that leaves alone what Core relies on

Each op of the program says which accounts it changes and how (`Changed`). From that follows, for the whole program,
that Core's accounts and Core's vault stay as Core relies on (`coreRely_of_rows`).
-/
set_option autoImplicit false

namespace Percolator.Verify.HandlerExternal
open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.VerifiedHandler LeanSVM.Verify.VerifiedCpiHandler
open LeanSVM.Verify.CheckedDispatch LeanSVM.Verify.HandlerContract
open LeanSVM.Verify.ExitViewAuto
open Percolator.Verify.Promise6ProgRg Percolator.Verify.TypedChainComposition

variable {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {pid : Pubkey}

/-- A token account keeps its mint, owner, delegate and close authority, and does not lose tokens. -/
def VaultKeeps (a b : ChainAcct) : Prop :=
  a.isInitSplTokenV1 → b.isInitSplTokenV1 ∧ b.splMint = a.splMint ∧ b.splOwner = a.splOwner ∧
    b.splDelegateOpt = a.splDelegateOpt ∧ b.splCloseAuthOpt = a.splCloseAuthOpt ∧ a.splAmount.toNat ≤ b.splAmount.toNat

/-- What one changed account may do: it was the program's or the System program's and ends as one of the two, it only
gained lamports, or it is the token program's. In that case no token account in it lost tokens or changed hands, or
somebody other than the account itself may spend from it. Core's vault is its own authority, so that is never it. -/
def Kept (pid : Pubkey) (c c' : Chain) (k : Pubkey) : Prop :=
  (((c.acctOrEmpty k).owner = pid ∨ (c.acctOrEmpty k).owner = systemProgId) ∧
    ((c'.acctOrEmpty k).owner = pid ∨ (c'.acctOrEmpty k).owner = systemProgId)) ∨
  (c'.acctOrEmpty k = { c.acctOrEmpty k with lamports := (c'.acctOrEmpty k).lamports } ∧
    (c.acctOrEmpty k).lamports.toNat ≤ (c'.acctOrEmpty k).lamports.toNat) ∨
  ((c.acctOrEmpty k).owner = splTokenProgId ∧ (c'.acctOrEmpty k).owner = splTokenProgId ∧
    (c.acctOrEmpty k).lamports.toNat ≤ (c'.acctOrEmpty k).lamports.toNat ∧
    VaultKeeps (c.acctOrEmpty k) (c'.acctOrEmpty k)) ∨
  ((c.acctOrEmpty k).owner = splTokenProgId ∧ (c'.acctOrEmpty k).owner = splTokenProgId ∧
    ((c.acctOrEmpty k).splOwner ≠ k ∨ (c.acctOrEmpty k).splDelegateOpt ≠ 0))

/-- Only the listed accounts change, each as `Kept` allows. -/
def Changed (pid : Pubkey) (c c' : Chain) : Prop :=
  ∃ keys : List Pubkey, (∀ k, k ∉ keys → c'.acctOrEmpty k = c.acctOrEmpty k) ∧ ∀ k ∈ keys, Kept pid c c' k

/-- What a world of programs gives: Core is not the System program, not SPL Token and not this program, and this
program is not SPL Token. So a minted token account and a paying wallet are never Core accounts. -/
structure ProgramIds (core pid : Pubkey) : Prop where
  coreNotSystem : core ≠ systemProgId
  coreNotToken : core ≠ splTokenProgId
  coreNotThis : pid ≠ core
  thisNotToken : pid ≠ splTokenProgId

theorem coreRely_of_changed {w : TypedWorld} {post : SvmState} (notCore : pid ≠ w.progId)
    (coreSys : w.progId ≠ systemProgId) (coreSpl : w.progId ≠ splTokenProgId) (notSpl : pid ≠ splTokenProgId)
    (live : ExistingFunded c ms) (changed : Changed pid c (commitIx c ms sg post)) :
    CoreRely w c (commitTx c ms sg post) := by
  obtain ⟨keys, only, kept⟩ := changed
  have empty : ∀ k, c.accts k = none → (c.acctOrEmpty k).owner = systemProgId := by
    intro k none
    simp only [Chain.acctOrEmpty, none]
    rfl
  -- an account of neither the program nor the System program gains lamports at most, or is a token or mint account
  have other : ∀ k a, c.accts k = some a → metaIsWritable ms k = true → a.owner ≠ pid →
      a.owner ≠ systemProgId → (a.owner = splTokenProgId → a.splOwner = k ∧ a.splDelegateOpt = 0) →
      ∃ b, (commitTx c ms sg post).accts k = some b ∧ (b = { a with lamports := b.lamports } ∨
        (a.owner = splTokenProgId ∧ b.owner = splTokenProgId ∧ VaultKeeps a b)) := by
    intro k a get writable notOurs notWallet own
    obtain ⟨b, step, tx⟩ := commit_writable (c := c) (sg := sg) post writable
    have was : c.acctOrEmpty k = a := by simp [Chain.acctOrEmpty, get]
    have now : (commitIx c ms sg post).acctOrEmpty k = b := by simp [Chain.acctOrEmpty, step]
    have gained : a.lamports.toNat ≤ b.lamports.toNat ∧ (b = { a with lamports := b.lamports } ∨
        (a.owner = splTokenProgId ∧ b.owner = splTokenProgId ∧ VaultKeeps a b)) := by
      by_cases listed : k ∈ keys
      · rcases kept k listed with ⟨ours, -⟩ | ⟨same, more⟩ | ⟨spl, spl', more, frame⟩ | ⟨spl, -, spent⟩
        · exact absurd (was ▸ ours) (fun h => h.elim notOurs notWallet)
        · rw [now, was] at same more
          exact ⟨more, .inl same⟩
        · rw [now] at spl'
          rw [now, was] at more frame
          rw [was] at spl
          exact ⟨more, .inr ⟨spl, spl', frame⟩⟩
        · rw [was] at spl spent
          exact absurd (own spl) fun ⟨self, free⟩ => spent.elim (fun h => h self) (fun h => h free)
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
  refine ⟨fun k a get own => ?_, fun k a' after own initialised => ?_, fun vA get token splOwner noDelegate _ => ?_⟩
  · cases writable : metaIsWritable ms k with
    | false => exact ⟨a.lamports, (commitTx_readOnly_eq c ms sg post writable).trans get⟩
    | true =>
      obtain ⟨b, stays, same | ⟨spl, -⟩⟩ := other k a get writable (fun ours => notCore (ours.symm.trans own))
          (fun wallet => coreSys (own.symm.trans wallet)) (fun spl => absurd (own.symm.trans spl) coreSpl)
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
      · rcases kept k listed with ⟨ours, ends⟩ | ⟨same, -⟩ | ⟨-, spl, -, -⟩ | ⟨-, spl, -⟩
        · rw [now, own] at ends
          exact absurd ends (fun h => h.elim (fun h => notCore h.symm) coreSys)
        · rw [now] at same
          refine old (fun ours => ?_) same
          rw [same] at own
          exact notCore (ours.symm.trans own)
        · rw [now] at spl
          exact absurd (own.symm.trans spl) coreSpl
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
        other _ vA get writable (tokenOwner ▸ fun h => notSpl h.symm) (tokenOwner ▸ by decide)
          fun _ => ⟨splOwner, noDelegate⟩
      · rw [same] at stays
        exact ⟨_, stays, token, rfl, rfl, rfl, rfl, Nat.le_refl _⟩
      · exact ⟨b, stays, frame token⟩

/-! ### The accounts of one call, in the promise words -/

section
variable {entry : Ptr → SolanaM Unit} {op : UInt8} {n : Nat} {d : Attempt entry op n} {R : Type}

/-- A record of the program whose data only changed. -/
theorem kept_data (h : d.ok) (i : Fin n) (read : ByteArray → R)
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
  exact .inl ⟨.inl owner, .inl (now.trans owner)⟩

/-- A record of the program that the call closed. -/
theorem kept_closed (i : Fin n) (read : ByteArray → R) (owner : (d.account i read).old.owner = d.pid)
    (closed : (d.account i read).Closed) : Kept d.pid d.c d.committed (d.account i read).key :=
  .inl ⟨.inl owner, .inr closed.2.2⟩

/-- An account that only gained lamports. -/
theorem kept_gain (h : d.ok) (i : Fin n) (read : ByteArray → R) {more : Nat}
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
theorem kept_token (h : d.ok) (i : Fin n) (read : ByteArray → R)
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
  exact .inr (.inr (.inl ⟨owner, now, Nat.le_of_eq (congrArg UInt64.toNat lamports).symm, frame⟩))

theorem lamports_pos {a : ChainAcct} {pid : Pubkey} {size : UInt64} {tag : UInt32}
    (record : IsRecord a pid size tag) : 0 < a.lamports.toNat :=
  Nat.pos_of_ne_zero fun zero => record.1 (UInt64.toNat_inj.mp zero)

/-- An account the instruction made: it was the System program's and is the program's. -/
theorem kept_new (i : Fin n) (read : ByteArray → R) {rent : RentSysvar} {size : UInt64}
    (new : New rent d.pid size (d.account i read)) : Kept d.pid d.c d.committed (d.account i read).key :=
  .inl ⟨.inr new.1.1, .inl new.2.1⟩

/-- A payer: nothing of it changed, or it is a wallet of the System program and only lamports left it. -/
theorem kept_paid (i : Fin n) (read : ByteArray → R) {amount : Nat} (paid : Paid (d.account i read) amount)
    (wallet : 0 < amount → (d.account i read).old.owner = systemProgId) :
    Kept d.pid d.c d.committed (d.account i read).key := by
  rcases Nat.eq_zero_or_pos amount with none | some
  · have sum := paid.1
    exact .inr (.inl ⟨paid.2, show (d.account i read).old.lamports.toNat ≤ (d.account i read).committed.lamports.toNat
      by omega⟩)
  · exact .inl ⟨.inr (wallet some), .inr ((congrArg (·.owner) paid.2).trans (wallet some))⟩

end

/-! ### The two token accounts of a transfer -/

section
variable {c' : Chain} {mint src dst auth : Pubkey} {amount : UInt64}

/-- Who signs for a transfer is not the account that pays, so that account is not its own authority. -/
theorem kept_source (moved : Transferred c c' mint src dst auth amount) (apart : auth ≠ src) : Kept pid c c' src := by
  refine .inr (.inr (.inr ⟨moved.source.1, moved.sourceBytes.1.trans moved.source.1, ?_⟩))
  rcases moved.allowed with owner | ⟨delegate, -⟩
  · exact .inl (owner ▸ apart)
  · exact .inr (delegate ▸ by decide)

theorem kept_destination (moved : Transferred c c' mint src dst auth amount) : Kept pid c c' dst := by
  obtain ⟨owner, size, -, bytes⟩ := moved.destinationBytes
  refine .inr (.inr (.inl ⟨moved.destination.1, owner.trans moved.destination.1, ?_, fun token => ?_⟩))
  · by_cases plain : (c.acctOrEmpty src).splIsNative = 0
    · exact Nat.le_of_eq (congrArg UInt64.toNat (moved.unwrapped plain)).symm
    · exact (moved.wrapped plain).2 ▸ Nat.le_add_right _ _
  have key : ∀ off, off + 32 ≤ 64 → byteArrayReadPubkey (c'.acctOrEmpty dst).data off =
      byteArrayReadPubkey (c.acctOrEmpty dst).data off := fun off le =>
    MemBytes.byteArrayReadPubkey_congr fun i small => bytes _ (.inl (by omega))
  have word : ∀ off, 72 ≤ off → byteArrayReadU32 (c'.acctOrEmpty dst).data off =
      byteArrayReadU32 (c.acctOrEmpty dst).data off := fun off le =>
    MemBytes.byteArrayReadU32_congr fun i _ => bytes _ (.inr (by omega))
  exact ⟨⟨owner.trans token.1, size.trans token.2.1, (bytes 108 (.inr (by decide))).trans token.2.2⟩,
    key 0 (by decide), key 32 (by decide), word 72 (by decide), word 129 (by decide),
    moved.arrived ▸ Nat.le_add_right _ _⟩

end

/-! ### A whole program -/

/-- **A program keeps what Core relies on**, if every successful call of every row of its table changes only accounts
as `Kept` allows. -/
theorem coreRely_of_rows {entry : Ptr → SolanaM Unit} {rows : OpcodeRows} {bad : UInt64} {w : TypedWorld}
    {hCpi : VerifyCpiHandler} (table : entry = dispatchRows rows bad) (ids : ProgramIds w.progId pid)
    (policy : CpiPolicyNested pid hCpi) (bounds : AgaveTxBounds c ms sg ix) (live : ExistingFunded c ms)
    (each : ∀ row ∈ rows, ∃ n one tooMany, row.2 = exactly n one tooMany ∧ n < 2 ^ 64 ∧
      ∀ d : Attempt entry row.1 n, ExistingFunded d.c d.metas → d.ok → Changed d.pid d.c d.committed)
    (unique : (rows.map Prod.fst).Nodup := by decide) :
    CoreRely w c (executeChainTxnWithCpi c pid entry ms sg ix hCpi) := by
  refine executeChainTxnWithCpi_preserves (coreRely_of_accts_eq rfl) fun post run => ?_
  refine coreRely_of_changed ids.coreNotThis ids.coreNotSystem ids.coreNotToken ids.thisNotToken live ?_
  have ran : RanCalling (dispatchRows rows bad) c ms sg ix pid (commitIx c ms sg post) post.cpiCalls :=
    ⟨serializeTxWithCpi c ms sg ix pid hCpi, post, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, policy, unlinked_nil,
      table ▸ run, rfl, rfl⟩
  obtain ⟨long, handler, member, done⟩ := RanCalling.row bounds ran unique
  obtain ⟨n, one, tooMany, rfl, small, holds⟩ := each _ member
  obtain ⟨count, -⟩ := RanCalling.exactly bounds done small
  let d : Attempt entry (byteArrayRead ix 0) n :=
    { c := c, pid := pid, sg := sg, ix := ix, metas := ms, cpi := hCpi,
      linked := (serializeTxWithCpi c ms sg ix pid hCpi).linkedCalleeProgs,
      returns := (serializeTxWithCpi c ms sg ix pid hCpi).cpiReturnDataHandler,
      enough := Nat.le_of_eq count.symm, fits := bounds, opcode := ⟨long, rfl⟩, policy := policy,
      unlinked := unlinked_nil }
  have run' : entry ACC_MEM_LO d.start = .ok () post := run
  have after : d.committed = commitIx c ms sg post := by
    show (match entry ACC_MEM_LO d.start with
      | .ok _ post => commitIx d.c d.metas d.sg post
      | .err _ _ => d.c) = _
    rw [run']
  exact after ▸ holds d live ⟨post, run'⟩

end Percolator.Verify.HandlerExternal

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.HandlerExternal."
