import LeanSVM.Verify.DslCreateRecordChain
import LeanSVM.Verify.PromiseHandler
import LeanSVM.Verify.PromiseWords
import LeanSVM.Verify.TransactionHandler
import LeanSVM.Verify.TransactionHandlerPda
import Percolator.Verify.Promise6ProgRg

/-!
# A declared handler without a call is an external step for Core

What a handler wrote (`Wrote`) is enough: no proof about its memory writes is needed. This holds for every call
handler, because the handler makes no call.
-/
set_option autoImplicit false

namespace Percolator.Verify.HandlerExternal
open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.VerifiedHandler LeanSVM.Verify.VerifiedCpiHandler
open LeanSVM.Verify.DslMultiWrite LeanSVM.Verify.CheckedDispatch LeanSVM.Verify.HandlerContract
open LeanSVM.Verify.ExitViewAuto
open Percolator.Verify.Promise6ProgRg Percolator.Verify.TypedChainComposition

variable {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {pid : Pubkey}

/-- A writable account at the end of a transaction is the one at the end of its instruction, or gone if that one has
    no lamports. -/
private theorem commit_writable (post : SvmState) {k : Pubkey} (writable : metaIsWritable ms k = true) :
    ∃ b, (commitIx c ms sg post).accts k = some b ∧
      (commitTx c ms sg post).accts k = if b.lamports == 0 then none else some b := by
  obtain ⟨j, hj, key, first, tx⟩ := commitTx_writable_slot c ms sg post writable
  obtain ⟨i, hi, key', first', step⟩ := DslCreateRecord.commitIx_writable_slot c ms sg post writable
  have same : i = j := txAccSpecs_nonDup_unique c ms sg hi hj first' first (key'.trans key.symm)
  subst same
  exact ⟨_, step, tx⟩

/-- An instruction that wrote only accounts of its own program is an external step for every other program. -/
theorem external_of_wrote {post : SvmState} {writes : List (Pubkey × Contract.Words)}
    (wrote : Wrote c (commitIx c ms sg post) pid writes) (notSystem : pid ≠ Pubkey.zero) (notSpl : pid ≠ splTokenProgId)
    (live : ExistingFunded c ms) (isOffCurve : IsOffCurvePda) (isProgPda allowedSigners : Pubkey → Prop) :
    AgaveExternalIxStep pid isOffCurve isProgPda allowedSigners c (commitTx c ms sg post) := by
  refine ⟨Nat.le_refl _, fun k a get other => ⟨a.lamports, Nat.le_refl _, ?_⟩, ?_, fun h => absurd h notSpl⟩
  · cases writable : metaIsWritable ms k with
    | false => exact (commitTx_readOnly_eq c ms sg post writable).trans get
    | true =>
      obtain ⟨b, step, tx⟩ := commit_writable (c := c) (sg := sg) post writable
      cases step.symm.trans (wrote.foreign get other)
      rw [tx, beq_false_of_ne (live k writable a get)]
      rfl
  · intro target k a' ne pre after own i small
    cases writable : metaIsWritable ms k with
    | false =>
      rw [commitTx_readOnly_eq c ms sg post writable] at after
      rcases pre with none | ⟨a, get, other⟩
      · cases none.symm.trans after
      · cases get.symm.trans after
        exact absurd own other
    | true =>
      obtain ⟨b, step, tx⟩ := commit_writable (c := c) (sg := sg) post writable
      rw [tx] at after
      split at after
      · cases after
      cases after
      rcases pre with none | ⟨a, get, other⟩
      · have out : k ∉ writes.map Prod.fst := by
          intro member
          obtain ⟨p, listed, same⟩ := List.mem_map.mp member
          have owned := wrote.owned p listed
          rw [same] at owned
          simp only [Chain.acctOrEmpty, none] at owned
          exact notSystem owned.symm
        have empty := wrote.others k out
        simp only [Chain.acctOrEmpty, none, step] at empty
        subst empty
        exact absurd small (Nat.not_lt_zero _)
      · by_cases ours : a.owner = pid
        · by_cases member : k ∈ writes.map Prod.fst
          · obtain ⟨p, listed, same⟩ := List.mem_map.mp member
            subst same
            cases step.symm.trans (wrote.written p listed a get)
            exact absurd (own.symm.trans ours) ne
          · cases step.symm.trans (wrote.kept k a get member)
            exact absurd own other
        · cases step.symm.trans (wrote.foreign get ours)
          exact absurd own other

/-- A declared handler of another program that makes no call keeps what Core relies on. -/
theorem coreRely_of_handler {k n : Nat} {len : UInt64} {α β : Type} (h : UInt64 → Handler k (Fin n) len α β)
    (safe : (h c.slot).toUpdateN.Safe) (bound : (h c.slot).toUpdateN.Bounded) {dupErr : UInt64}
    (quiet : ∀ v new p, (h c.slot).after v c.slot new p = Pure.pure ()) {w : TypedWorld} {hCpi : VerifyCpiHandler}
    (notCore : pid ≠ w.progId) (notSystem : pid ≠ Pubkey.zero) (notSpl : pid ≠ splTokenProgId)
    (bounds : AgaveTxBounds c ms sg ix) (live : ExistingFunded c ms) (fits : n < 2 ^ 64 := by decide) :
    CoreRely w c (executeChainTxnWithCpi c pid (Handler.entry h getClockSlot dupErr) ms sg ix hCpi) := by
  refine executeChainTxnWithCpi_preserves (coreRely_of_accts_eq rfl) fun post run => ?_
  obtain ⟨_, _, _, _, _, _, _, _, _, wrote⟩ :=
    Handler.ran_no_call h safe bound quiet (st := serializeTxWithCpi c ms sg ix pid hCpi) bounds rfl rfl rfl rfl run
      fits
  exact coreRely_of_external notCore (external_of_wrote wrote notSystem notSpl live _ _ _)

/-- Asking for exactly `n` accounts changes nothing about this. -/
theorem coreRely_of_exactly {n : Nat} {run : Ptr → SolanaM Unit} {tooMany : UInt64} {w : TypedWorld}
    {hCpi : VerifyCpiHandler} (bounds : AgaveTxBounds c ms sg ix)
    (inner : CoreRely w c (executeChainTxnWithCpi c pid run ms sg ix hCpi)) (fits : n < 2 ^ 64 := by decide) :
    CoreRely w c (executeChainTxnWithCpi c pid (exactly n run tooMany) ms sg ix hCpi) := by
  have same := exactly_run (st := serializeTxWithCpi c ms sg ix pid hCpi) (pid := pid) (entry := run)
    (tooMany := tooMany) bounds rfl fits
  unfold executeChainTxnWithCpi at inner ⊢
  dsimp only at inner ⊢
  rw [same]
  by_cases few : ms.length < n
  · rw [ite_eq_left few]
    exact coreRely_of_accts_eq rfl
  rw [ite_eq_right few]
  by_cases many : n < ms.length
  · rw [ite_eq_left many]
    exact coreRely_of_accts_eq rfl
  · rw [ite_eq_right many]
    exact inner

/-- The same for a handler behind an address check that takes exactly `n` accounts. -/
theorem coreRely_of_exactly_pda {k n : Nat} {len : UInt64} {α β : Type} {check : DslPdaExt.PdaGate (Fin n)}
    (h : DslPdaExt.PdaSigner (Fin n) → UInt64 → Handler k (Fin n) len α β) {owned : check.seeds.prog = .program}
    (safe : ∀ signer, (h signer c.slot).toUpdateN.Safe) (bound : ∀ signer, (h signer c.slot).toUpdateN.Bounded)
    {dupErr tooMany : UInt64} (quiet : ∀ signer v new p, (h signer c.slot).after v c.slot new p = Pure.pure ())
    {w : TypedWorld} {hCpi : VerifyCpiHandler} (notCore : pid ≠ w.progId) (notSystem : pid ≠ Pubkey.zero)
    (notSpl : pid ≠ splTokenProgId) (bounds : AgaveTxBounds c ms sg ix) (live : ExistingFunded c ms)
    (fits : n < 2 ^ 64 := by decide) :
    CoreRely w c (executeChainTxnWithCpi c pid (exactly n (Handler.entryPda check h dupErr owned) tooMany) ms sg ix
      hCpi) := by
  refine coreRely_of_exactly bounds ?_ fits
  refine executeChainTxnWithCpi_preserves (coreRely_of_accts_eq rfl) fun post run => ?_
  have ran := Handler.ran_pda_from h safe bound (st := serializeTxWithCpi c ms sg ix pid hCpi) bounds rfl rfl rfl rfl
    run fits
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, wrote, stepped, agree, _⟩ := ran
  rw [quiet] at stepped
  cases stepped
  have wrote : Wrote c _ pid _ := ⟨wrote.owned, fun p listed a get => (agree _).trans (wrote.written p listed a get),
    fun q a get out => (agree _).trans (wrote.kept q a get out), fun q out => ?_, wrote.slot⟩
  · exact coreRely_of_external notCore (external_of_wrote wrote notSystem notSpl live _ _ _)
  refine Eq.trans ?_ (wrote.others q out)
  unfold Chain.acctOrEmpty
  rw [agree q]

/-! ## Instructions that change more: creations, closes, token calls -/

/-- A token account keeps its mint, owner, delegate and close authority, and does not lose tokens. -/
def VaultKeeps (a b : ChainAcct) : Prop :=
  a.isInitSplTokenV1 → b.isInitSplTokenV1 ∧ b.splMint = a.splMint ∧ b.splOwner = a.splOwner ∧
    b.splDelegateOpt = a.splDelegateOpt ∧ b.splCloseAuthOpt = a.splCloseAuthOpt ∧ a.splAmount.toNat ≤ b.splAmount.toNat

/-- What one changed account may do: it was the program's or the System program's and ends as one of the two, it only
gained lamports, or it is the token program's and no token account in it lost tokens or changed hands. -/
def Kept (pid : Pubkey) (c c' : Chain) (k : Pubkey) : Prop :=
  (((c.acctOrEmpty k).owner = pid ∨ (c.acctOrEmpty k).owner = systemProgId) ∧
    ((c'.acctOrEmpty k).owner = pid ∨ (c'.acctOrEmpty k).owner = systemProgId)) ∨
  (c'.acctOrEmpty k = { c.acctOrEmpty k with lamports := (c'.acctOrEmpty k).lamports } ∧
    (c.acctOrEmpty k).lamports.toNat ≤ (c'.acctOrEmpty k).lamports.toNat) ∨
  ((c.acctOrEmpty k).owner = splTokenProgId ∧ (c'.acctOrEmpty k).owner = splTokenProgId ∧
    (c'.acctOrEmpty k).lamports = (c.acctOrEmpty k).lamports ∧ VaultKeeps (c.acctOrEmpty k) (c'.acctOrEmpty k))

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
      a.owner ≠ systemProgId →
      ∃ b, (commitTx c ms sg post).accts k = some b ∧ (b = { a with lamports := b.lamports } ∨
        (a.owner = splTokenProgId ∧ b.owner = splTokenProgId ∧ VaultKeeps a b)) := by
    intro k a get writable notOurs notWallet
    obtain ⟨b, step, tx⟩ := commit_writable (c := c) (sg := sg) post writable
    have was : c.acctOrEmpty k = a := by simp [Chain.acctOrEmpty, get]
    have now : (commitIx c ms sg post).acctOrEmpty k = b := by simp [Chain.acctOrEmpty, step]
    have gained : a.lamports.toNat ≤ b.lamports.toNat ∧ (b = { a with lamports := b.lamports } ∨
        (a.owner = splTokenProgId ∧ b.owner = splTokenProgId ∧ VaultKeeps a b)) := by
      by_cases listed : k ∈ keys
      · rcases kept k listed with ⟨ours, -⟩ | ⟨same, more⟩ | ⟨spl, spl', same, frame⟩
        · exact absurd (was ▸ ours) (fun h => h.elim notOurs notWallet)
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
          (fun wallet => coreSys (own.symm.trans wallet))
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
        other _ vA get writable (tokenOwner ▸ fun h => notSpl h.symm) (tokenOwner ▸ by decide)
      · rw [same] at stays
        exact ⟨_, stays, token, rfl, rfl, rfl, rfl, Nat.le_refl _⟩
      · exact ⟨b, stays, frame token⟩

/-- **A creation keeps what Core relies on**, also when the instruction writes records of its program: they are
unchanged in owner, the new record goes from the System program to this one, and only a wallet of the System program
paid. -/
theorem coreRely_of_create {w : TypedWorld} {post : SvmState} {payer record : Pubkey} {size : UInt64}
    {words : Contract.Words} {writes : List (Pubkey × Contract.Words)} (notCore : pid ≠ w.progId)
    (coreSys : w.progId ≠ systemProgId) (coreSpl : w.progId ≠ splTokenProgId) (notSystem : pid ≠ systemProgId)
    (notSpl : pid ≠ splTokenProgId) (made : Created c (commitIx c ms sg post) pid payer record size words)
    (wrote : WroteBut c (commitIx c ms sg post) pid writes [payer, record]) (live : ExistingFunded c ms) :
    CoreRely w c (commitTx c ms sg post) := by
  refine coreRely_of_changed notCore coreSys coreSpl notSpl live
    ⟨[payer, record] ++ writes.map Prod.fst, fun k out => ?_, fun k listed => ?_⟩
  · simp only [List.mem_append, not_or] at out
    exact wrote.others k out.2 out.1
  by_cases paying : k = payer
  · subst paying
    have same := made.payerKept
    by_cases short : (c.acctOrEmpty record).lamports.toNat < rentExemptMinBalance c.rent size.toNat
    · have wallet := made.payerSystem short
      exact .inl ⟨.inr wallet, .inr ((congrArg (·.owner) same).trans wallet)⟩
    · have rent := made.rent
      rw [Nat.max_eq_left (Nat.le_of_not_lt short)] at rent
      have paid := made.paid
      exact .inr (.inl ⟨same, by omega⟩)
  by_cases new : k = record
  · subst new
    exact .inl ⟨.inr made.unused.1, .inl (congrArg (·.owner) (by
      show (commitIx c ms sg post).acctOrEmpty k = _
      unfold Chain.acctOrEmpty
      rw [made.there]
      rfl : (commitIx c ms sg post).acctOrEmpty k = { c.acctOrEmpty k with
        owner := pid, lamports := ((commitIx c ms sg post).acctOrEmpty k).lamports,
        data := DslLifecycle.applyWordsBytes (DslCreateRecord.zeroData size) words }))⟩
  have written : k ∈ writes.map Prod.fst := by
    simpa [paying, new] using listed
  obtain ⟨p, there, rfl⟩ := List.mem_map.mp written
  have owner := wrote.owned p there
  cases get : c.accts p.1 with
  | none =>
    simp only [Chain.acctOrEmpty, get] at owner
    exact absurd owner.symm notSystem
  | some a =>
    have now := wrote.written p there (by simp [paying, new]) a get
    have was : c.acctOrEmpty p.1 = a := by simp [Chain.acctOrEmpty, get]
    refine .inl ⟨.inl owner, .inl ?_⟩
    have after : (commitIx c ms sg post).acctOrEmpty p.1 = { a with data := afterWrites a p.2 } := by
      simp [Chain.acctOrEmpty, now]
    rw [after]
    exact was ▸ owner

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
  exact .inr (.inr ⟨owner, now, lamports, frame⟩)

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

end Percolator.Verify.HandlerExternal

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.HandlerExternal."
