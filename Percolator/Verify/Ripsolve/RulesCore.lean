import Percolator.Verify.Ripsolve.Statement

/-! Proof tool, not part of any promise. What each step of a `SolanaM` handler does to the accounts; nothing here knows any program.

`At` says what is known about the machine state during a run: the accounts hold their original bytes with the writes
`ws` applied, headers and instruction are untouched, and only the stack differs otherwise. `Sim r nf` says that the
step result `r` is described by the normal form `nf`. The reader (`Reader.lean`) applies one lemma per primitive. -/
namespace Ripsolve.Any
open LeanSVM LeanSVM.Verify LeanSVM.Verify.HandlerContract LeanSVM.Verify.ConstructiveChainAuto
open AccountView (dataPtr keyPtr ownerPtr)
open LeanSVM.Verify.DslGenericEntry
open LeanSVM.Verify.HandlerContract.StrictInput (Prefix)

/-- How a run ends. `call ws cells m`: the writes `ws` have happened, a stack buffer at some address `p` holds the words
`cells`, and `m p` is what is left, starting with a call that the reader does not enter. -/
inductive Res (n : Nat) where
  | err (e : UInt64)
  | done (ws : List (Wr n))
  | call (ws : List (Wr n)) (cells : List (Nat × UInt64)) (m : Ptr → SolanaM Unit)

/-- Bytes of account `i` after `ws` (newest first). -/
def dat {n : Nat} (d : ByteArray) (i : Fin n) : List (Wr n) → ByteArray
  | [] => d
  | w :: ws => if w.i = i then patch (dat d i ws) w.off w.bytes else dat d i ws

@[simp] theorem dat_size {n : Nat} (d : ByteArray) (i : Fin n) (ws : List (Wr n)) : (dat d i ws).size = d.size := by
  induction ws with
  | nil => rfl
  | cons w ws ih => unfold dat; split <;> simp [ih]

variable {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {pid : Pubkey} {n : Nat}

/-- The rights and the bounds that the runtime asks of a write. -/
def Wr.Ok (x : Query.Inputs (Fin n)) (w : Wr n) : Prop :=
  x.writable w.i = true ∧ (x.acct w.i).owner = x.pid ∧ w.off + w.bytes.length ≤ (x.acct w.i).data.size

/-- `a` is a data byte of one of the first `n` accounts. -/
def InData (S : Prefix n c ms sg ix pid) (n : Nat) (a : UInt64) : Prop :=
  ∃ j, ∃ h : j < ms.length, j < n ∧ (dataPtr (S.slots.slotPtr j)).toNat ≤ a.toNat ∧
    a.toNat < (dataPtr (S.slots.slotPtr j)).toNat + (S.slots.acct ⟨j, h⟩).data.size

abbrev slotp (S : Prefix n c ms sg ix pid) (i : Fin n) : AccountView := S.slots.slotPtr i.val

structure At (S : Prefix n c ms sg ix pid) (hl : n ≤ ms.length) (ws : List (Wr n)) (room : Nat) (t : SvmState) : Prop where
  keep : ∀ a : UInt64, STACK_MEM_HI.toNat ≤ a.toNat → ¬ InData S n a → t.mem a = S.slots.sPre.mem a
  data : ∀ (i : Fin n) (k : Nat), k < ((inp c ms sg ix pid hl).acct i).data.size →
    t.mem (dataPtr (slotp S i) + UInt64.ofNat k) = byteArrayRead (dat ((inp c ms sg ix pid hl).acct i).data i ws) k
  slot : t.slot = c.slot
  sp : room ≤ t.stackSp.toNat ∧ t.stackSp.toNat ≤ STACK_MEM_HI.toNat ∧ t.stackSp.toNat % 8 = 0
  ok : ∀ w ∈ ws, w.Ok (inp c ms sg ix pid hl)

/-- The newest stack buffer: `size` bytes at `p`, holding `cells`. -/
structure Stk (t : SvmState) (p : Ptr) (size : Nat) (cells : List (Nat × UInt64)) : Prop where
  top : p.toNat + size ≤ STACK_MEM_HI.toNat
  sp : t.stackSp = p
  has : ∀ w ∈ cells, t.readU64 (p + UInt64.ofNat w.1) = w.2

/-- Free stack that is guaranteed at a call leaf, so that the callee's buffers cannot wrap around address 0. -/
abbrev callRoom : Nat := 2048

def Sim (S : Prefix n c ms sg ix pid) (hl : n ≤ ms.length) (r : SvmStep Unit) : Res n → Prop
  | .err e => ∃ t, r = .err e t
  | .done ws => ∃ t room, r = .ok () t ∧ At S hl ws room t
  | .call ws cells m => ∃ t room p, r = m p t ∧ At S hl ws room t ∧ callRoom ≤ room ∧ ∃ size, Stk t p size cells

variable {S : Prefix n c ms sg ix pid} {hl : n ≤ ms.length} {ws : List (Wr n)} {room : Nat} {t : SvmState}

/-- The start of a transaction, whatever the programs that it calls do. -/
theorem At.start (S : Prefix n c ms sg ix pid) (cpi : VerifyCpiHandler) (hl : n ≤ ms.length) : At S hl [] 4096 (S.slots.sPreCpi cpi) :=
  ⟨fun _ _ _ => rfl, fun i k hk => (S.facts i.val (Nat.lt_of_lt_of_le i.isLt hl) i.isLt).data k hk, rfl,
    (by decide : 4096 ≤ STACK_MEM_HI.toNat ∧ STACK_MEM_HI.toNat ≤ STACK_MEM_HI.toNat ∧ STACK_MEM_HI.toNat % 8 = 0),
    fun _ h => nomatch h⟩

/-! ### Addresses -/

theorem apart (S : Prefix n c ms sg ix pid) {i j : Fin ms.length} (ne : i ≠ j) (hi : S.slots.nonDup i = true) (hj : S.slots.nonDup j = true) :
    (S.slots.slotPtr i.val).toNat + 88 + (S.slots.acct i).data.size + 10240 ≤ (S.slots.slotPtr j.val).toNat ∨
    (S.slots.slotPtr j.val).toNat + 88 + (S.slots.acct j).data.size + 10240 ≤ (S.slots.slotPtr i.val).toNat :=
  TxCommitFrame.slotDisjoint (b := S.slots) ne hi hj

theorem slot_nat (S : Prefix n c ms sg ix pid) {j : Nat} (h : j < ms.length) (nd : S.slots.nonDup ⟨j, h⟩ = true) :
    STACK_MEM_HI.toNat ≤ (S.slots.slotPtr j).toNat ∧
    (S.slots.slotPtr j).toNat + 88 + (S.slots.acct ⟨j, h⟩).data.size + 10240 < 2 ^ 64 ∧
    (dataPtr (S.slots.slotPtr j)).toNat = (S.slots.slotPtr j).toNat + 88 := by
  have f := slotFacts S.slots h nd
  have e : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
  have b := f.fits
  rw [e] at b
  exact ⟨f.above, b, u64_add_toNat_noWrap (by change _ + 88 < _; omega)⟩

/-- A header byte is not a data byte. -/
theorem hdr_notData (S : Prefix n c ms sg ix pid) {j : Nat} (h : j < ms.length) (nd : S.slots.nonDup ⟨j, h⟩ = true) {a : UInt64}
    (lo : (S.slots.slotPtr j).toNat ≤ a.toNat) (hi : a.toNat < (S.slots.slotPtr j).toNat + 88) : ¬ InData S n a := by
  rintro ⟨k, hk, kn, lo', hi'⟩
  have nk := S.full ⟨k, hk⟩ kn
  obtain ⟨_, bj, dj⟩ := slot_nat S h nd
  obtain ⟨_, bk, dk⟩ := slot_nat S hk nk
  by_cases e : k = j
  · subst e; omega
  · have dis := apart S (i := ⟨k, hk⟩) (j := ⟨j, h⟩) (fun x => e (congrArg Fin.val x)) nk nd
    dsimp only at dis
    omega

/-- Everything after the accounts (instruction, program id) is not a data byte. -/
theorem after_notData (S : Prefix n c ms sg ix pid) {a : UInt64}
    (lo : (afterAccsPtr ACC_MEM_LO S.slots.specs).toNat ≤ a.toNat) : ¬ InData S n a := by
  rintro ⟨k, hk, kn, lo', hi'⟩
  have v := S.slots.validInput
  have hk' : k < S.slots.specs.length := by rw [TxSlotBundle.specs, txAccSpecs_length]; exact hk
  have nd : (S.slots.specs[k]'hk').isDup = false := S.slots.hNonDup ⟨k, hk⟩ (S.full _ kn)
  have p := v.accPtr_toNat (Nat.le_of_lt hk')
  have p' := v.accPtr_toNat (Nat.le_refl _)
  have st := accOffsetNat_add_stride_le_total hk'
  have ge := CpiCallerFrame.nonDup_stride_ge v hk' nd
  obtain ⟨_, bk, dk⟩ := slot_nat S hk (S.full _ kn)
  have len : (S.slots.specs[k]'hk').dataLen.toNat = (S.slots.acct ⟨k, hk⟩).data.size := by
    have e := (txAccSpecs_nonDup_fields c ms sg hk nd).2.2.2.2.2.2
    change (S.slots.specs[k]'hk').dataLen = UInt64.ofNat (S.slots.acct ⟨k, hk⟩).data.size at e
    rw [e, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
  change (accPtr ACC_MEM_LO S.slots.specs k).toNat + 88 + _ + _ < _ at bk
  change (dataPtr (S.slots.slotPtr k)).toNat = (accPtr ACC_MEM_LO S.slots.specs k).toNat + 88 at dk
  change (accPtr ACC_MEM_LO S.slots.specs S.slots.specs.length).toNat ≤ _ at lo
  unfold totalAccsBytes at st
  omega

/-! ### Reads -/


theorem dec (S : Prefix n c ms sg ix pid) (hl : n ≤ ms.length) :
    Query.Decodes 0 (inp c ms sg ix pid hl) (Query.slotCursor S.slots (VerifiedHandler.prefixIndex n hl)) S.slots.sPre :=
  Query.decodeSlots S.slots _ (fun i => S.full _ i.isLt) (MemStackOr.refl _ _) (Nat.zero_le _)

theorem slotp_nat (S : Prefix n c ms sg ix pid) (hl : n ≤ ms.length) (i : Fin n) :
    STACK_MEM_HI.toNat ≤ (slotp S i).toNat ∧
    (slotp S i).toNat + 88 + ((inp c ms sg ix pid hl).acct i).data.size + 10240 < 2 ^ 64 ∧
    (dataPtr (slotp S i)).toNat = (slotp S i).toNat + 88 := slot_nat S (Nat.lt_of_lt_of_le i.isLt hl) (S.full _ i.isLt)

theorem At.hdr (h : At S hl ws room t) (i : Fin n) (o : UInt64) (w : Nat) (fit : o.toNat + w ≤ 88) :
    (slotp S i + o).toNat + w ≤ 2 ^ 64 ∧ ∀ a, inSpanNat (slotp S i + o) w a → t.mem a = S.slots.sPre.mem a := by
  obtain ⟨lo, hi, _⟩ := slotp_nat S hl i
  have e : (slotp S i + o).toNat = (slotp S i).toNat + o.toNat := u64_add_toNat_noWrap (by omega)
  refine ⟨by omega, fun a ha => ?_⟩
  obtain ⟨h1, h2⟩ := ha
  exact h.keep a (by omega) (hdr_notData S (Nat.lt_of_lt_of_le i.isLt hl) (S.full _ i.isLt) (show (slotp S i).toNat ≤ _ by omega) (show _ < (slotp S i).toNat + 88 by omega))

theorem rd_signer (h : At S hl ws room t) (i : Fin n) :
    AccountView.isSigner (slotp S i) t = .ok ((inp c ms sg ix pid hl).signer i) t := by
  have d := (dec S hl).signer i
  have e := readU8_eq_of_mem_agree (h.hdr i ABI.accIsSignerOffset 1 (by decide)).2
  change SvmStep.ok (S.slots.sPre.readU8 _ != 0) _ = _ at d
  injection d with d
  change SvmStep.ok (t.readU8 _ != 0) _ = _
  rw [e]; exact congrArg (SvmStep.ok · t) d

theorem rd_writable (h : At S hl ws room t) (i : Fin n) :
    AccountView.isWritable (slotp S i) t = .ok ((inp c ms sg ix pid hl).writable i) t := by
  have d := (dec S hl).writable i
  have e := readU8_eq_of_mem_agree (h.hdr i ABI.accIsWritableOffset 1 (by decide)).2
  change SvmStep.ok (S.slots.sPre.readU8 _ != 0) _ = _ at d
  injection d with d
  change SvmStep.ok (t.readU8 _ != 0) _ = _
  rw [e]; exact congrArg (SvmStep.ok · t) d

theorem rd_size (h : At S hl ws room t) (i : Fin n) :
    AccountView.dataLen (slotp S i) t = .ok (UInt64.ofNat ((inp c ms sg ix pid hl).acct i).data.size) t := by
  have d := (dec S hl).size i
  have f := h.hdr i ABI.accDataLenOffset 8 (by decide)
  have e := readU64_eq_of_mem_agree f.1 f.2
  change SvmStep.ok (S.slots.sPre.readU64 _) _ = _ at d
  injection d with d
  change SvmStep.ok (t.readU64 _) _ = _
  rw [e]; exact congrArg (SvmStep.ok · t) d

theorem rd_nonDup (h : At S hl ws room t) (i : Fin n) (e : UInt64) :
    AccountView.requireNonDup (slotp S i) e t = .ok () t := by
  have f := h.hdr i 0 1 (by decide)
  have m := (S.facts i.val (Nat.lt_of_lt_of_le i.isLt hl) i.isLt).marker
  refine (AccountView.requireNonDup_ok_iff ..).mpr ⟨?_, rfl⟩
  rw [← m, ← f.2 (slotp S i) (by rw [u64_add_0]; exact ⟨Nat.le_refl _, Nat.lt_succ_self _⟩)]

/-- Key-sized operands of `pubkeyEq` and `pubkeyCopy`. -/
theorem key_account (h : At S hl ws room t) (i : Fin n) : readPubkey t (keyPtr (slotp S i)) = (inp c ms sg ix pid hl).key i := by
  have f := h.hdr i ABI.accKeyOffset 32 (by decide)
  exact (readPubkey_eq_of_mem_agree f.1 f.2).trans ((dec S hl).key (.account i) trivial)
theorem key_owner (h : At S hl ws room t) (i : Fin n) :
    readPubkey t (ownerPtr (slotp S i)) = ((inp c ms sg ix pid hl).acct i).owner := by
  have f := h.hdr i ABI.accOwnerOffset 32 (by decide)
  exact (readPubkey_eq_of_mem_agree f.1 f.2).trans ((dec S hl).key (.owner i) trivial)

theorem after_nat (S : Prefix n c ms sg ix pid) : STACK_MEM_HI.toNat ≤ (afterAccsPtr ACC_MEM_LO S.slots.specs).toNat ∧
    (afterAccsPtr ACC_MEM_LO S.slots.specs).toNat + 8 + ix.size + 32 < 2 ^ 64 := by
  have b := S.slots.hB.2.2
  have p := S.slots.validInput.accPtr_toNat (Nat.le_refl _)
  change (afterAccsPtr ACC_MEM_LO S.slots.specs).toNat = _ + 8 + totalAccsBytes _ at p
  change ACC_MEM_LO.toNat + 8 + totalAccsBytes S.slots.specs + 8 + ix.size + 32 < 2 ^ 64 at b
  exact ⟨by rw [p]; exact Nat.le_trans (by decide : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat) (by omega), by omega⟩

abbrev ixs (S : Prefix n c ms sg ix pid) : LeanSVM.ByteSlice := TxBuilderAuto.ixSlice S.slots

theorem At.after (h : At S hl ws room t) (o w : Nat) (fit : o + w ≤ 8 + ix.size + 32) {p : UInt64}
    (hp : p.toNat = (afterAccsPtr ACC_MEM_LO S.slots.specs).toNat + o) :
    p.toNat + w ≤ 2 ^ 64 ∧ ∀ a, inSpanNat p w a → t.mem a = S.slots.sPre.mem a := by
  obtain ⟨lo, hi⟩ := after_nat S
  refine ⟨by omega, fun a ha => ?_⟩
  obtain ⟨h1, h2⟩ := ha
  exact h.keep a (by omega) (after_notData S (by omega))

theorem ixp_nat (S : Prefix n c ms sg ix pid) :
    (ixs S).ptr.toNat = (afterAccsPtr ACC_MEM_LO S.slots.specs).toNat + 8 := by
  have h := after_nat S
  exact u64_add_toNat_noWrap (b := 8) (show (afterAccsPtr ACC_MEM_LO S.slots.specs).toNat + 8 < _ by omega)

theorem key_program (h : At S hl ws room t) : readPubkey t S.slots.progIdPtr = pid := by
  have a := after_nat S
  have p := ixp_nat S
  have e : S.slots.progIdPtr.toNat = (afterAccsPtr ACC_MEM_LO S.slots.specs).toNat + (8 + ix.size) := by
    change ((ixs S).ptr + UInt64.ofNat ix.size).toNat = _
    rw [u64_add_ofNat_toNat_noWrap (by omega)]; omega
  have f := h.after (8 + ix.size) 32 (by omega) e
  exact (readPubkey_eq_of_mem_agree f.1 f.2).trans ((dec S hl).key .program trivial)

theorem rd_ix8 (h : At S hl ws room t) (o : UInt64) (fit : o.toNat + 1 ≤ ix.size) :
    loadU8 (ixs S).ptr o t = .ok (byteArrayRead ix o.toNat) t := by
  have a := after_nat S
  have p := ixp_nat S
  have f := h.after (8 + o.toNat) 1 (by omega) (p := (ixs S).ptr + o) (by rw [u64_add_toNat_noWrap (by omega)]; omega)
  have d := (dec S hl).argByteAt o fit
  change SvmStep.ok (S.slots.sPre.readU8 _) _ = _ at d
  injection d with d
  exact congrArg (SvmStep.ok · t) ((readU8_eq_of_mem_agree f.2).trans d)
theorem rd_ix64 (h : At S hl ws room t) (o : UInt64) (fit : o.toNat + 8 ≤ ix.size) :
    loadU64 (ixs S).ptr o t = .ok (byteArrayReadU64 ix o.toNat) t := by
  have a := after_nat S
  have p := ixp_nat S
  have f := h.after (8 + o.toNat) 8 (by omega) (p := (ixs S).ptr + o) (by rw [u64_add_toNat_noWrap (by omega)]; omega)
  have d := (dec S hl).argAt o fit
  change SvmStep.ok (S.slots.sPre.readU64 _) _ = _ at d
  injection d with d
  exact congrArg (SvmStep.ok · t) ((readU64_eq_of_mem_agree f.1 f.2).trans d)

section Data
set_option linter.unusedSectionVars false
variable (h : At S hl ws room t) (i : Fin n) (o : UInt64)
include h
theorem At.span : SpanValid (dataPtr (slotp S i)) (UInt64.ofNat ((inp c ms sg ix pid hl).acct i).data.size) ∧
    (UInt64.ofNat ((inp c ms sg ix pid hl).acct i).data.size).toNat = ((inp c ms sg ix pid hl).acct i).data.size := by
  have q := slotp_nat S hl i
  exact ⟨(S.facts i.val (Nat.lt_of_lt_of_le i.isLt hl) i.isLt).dataSpan, by rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]⟩
theorem At.bytes : ∀ k, k < (UInt64.ofNat ((inp c ms sg ix pid hl).acct i).data.size).toNat →
    byteArrayRead (dat ((inp c ms sg ix pid hl).acct i).data i ws) k = t.mem (dataPtr (slotp S i) + UInt64.ofNat k) :=
  fun k hk => (h.data i k ((h.span i).2 ▸ hk)).symm
theorem rd_8 (fit : o.toNat + 1 ≤ ((inp c ms sg ix pid hl).acct i).data.size) :
    loadU8 (dataPtr (slotp S i)) o t = .ok (byteArrayRead (dat ((inp c ms sg ix pid hl).acct i).data i ws) o.toNat) t :=
  congrArg (SvmStep.ok · t) (rb_u8_of_mem (h.bytes i) ((h.span i).2.symm ▸ fit)).symm
theorem rd_32 (fit : o.toNat + 4 ≤ ((inp c ms sg ix pid hl).acct i).data.size) :
    loadU32 (dataPtr (slotp S i)) o t = .ok (byteArrayReadU32 (dat ((inp c ms sg ix pid hl).acct i).data i ws) o.toNat) t :=
  congrArg (SvmStep.ok · t) (rb_u32_of_mem (h.bytes i) (h.span i).1 ((h.span i).2.symm ▸ fit)).symm
theorem rd_64 (fit : o.toNat + 8 ≤ ((inp c ms sg ix pid hl).acct i).data.size) :
    loadU64 (dataPtr (slotp S i)) o t = .ok (byteArrayReadU64 (dat ((inp c ms sg ix pid hl).acct i).data i ws) o.toNat) t :=
  congrArg (SvmStep.ok · t) (rb_u64_of_mem (h.bytes i) (h.span i).1 ((h.span i).2.symm ▸ fit)).symm
theorem key_field (fit : o.toNat + 32 ≤ ((inp c ms sg ix pid hl).acct i).data.size) :
    readPubkey t (dataPtr (slotp S i) + o) = byteArrayReadPubkey (dat ((inp c ms sg ix pid hl).acct i).data i ws) o.toNat :=
  (rb_pubkey_of_mem (h.bytes i) (h.span i).1 ((h.span i).2.symm ▸ fit)).symm
end Data

theorem rd_keyEq {p q : Ptr} {a b : Pubkey} (hp : readPubkey t p = a) (hq : readPubkey t q = b) :
    pubkeyEq p q t = .ok (decide (a = b)) t := (pubkeyEq_ok_iff ..).mpr ⟨by rw [hp, hq], rfl⟩

/-! ### Stores and the clock -/

theorem memReadBytes_len (m : Ptr → UInt8) (p : Ptr) (n : Nat) : (memReadBytes m p n).length = n := by
  induction n generalizing p with
  | zero => rfl
  | succ n ih => rw [memReadBytes, List.length_cons, ih]
theorem memReadBytes_at (m : Ptr → UInt8) (p : Ptr) {i n : Nat} (hi : i < n) :
    (memReadBytes m p n)[i]? = some (m (p + UInt64.ofNat i)) := by
  induction n generalizing p i with
  | zero => omega
  | succ n ih =>
    cases i with
    | zero => simp [memReadBytes]
    | succ i =>
      rw [memReadBytes, List.getElem?_cons_succ, ih _ (by omega), u64_add_assoc, UInt64.ofNat_add, UInt64.add_comm 1]
      rfl

theorem At.store (h : At S hl ws room t) (i : Fin n) (o : UInt64) {bytes : List UInt8} {t' : SvmState}
    (wr : (inp c ms sg ix pid hl).writable i = true) (own : ((inp c ms sg ix pid hl).acct i).owner = pid)
    (fit : o.toNat + bytes.length ≤ ((inp c ms sg ix pid hl).acct i).data.size)
    (frame : ∀ a, ¬ inSpanNat (dataPtr (slotp S i) + o) bytes.length a → t'.mem a = t.mem a)
    (written : memReadBytes t'.mem (dataPtr (slotp S i) + o) bytes.length = bytes)
    (slot : t'.slot = t.slot) (sp : t'.stackSp = t.stackSp) : At S hl (⟨i, o.toNat, bytes⟩ :: ws) room t' := by
  have li := Nat.lt_of_lt_of_le i.isLt hl
  obtain ⟨loi, hii, di⟩ := slotp_nat S hl i
  have e : (dataPtr (slotp S i) + o).toNat = (slotp S i).toNat + 88 + o.toNat := by
    rw [u64_add_toNat_noWrap (by omega)]; omega
  refine ⟨fun a la na => ?_, fun j k hk => ?_, slot.trans h.slot, sp ▸ h.sp, ?_⟩
  · refine (frame a fun q => na ⟨i.val, li, i.isLt, ?_⟩).trans (h.keep a la na)
    obtain ⟨q1, q2⟩ := q
    change (dataPtr (slotp S i)).toNat ≤ _ ∧ _ < (dataPtr (slotp S i)).toNat + ((inp c ms sg ix pid hl).acct i).data.size
    omega
  · have lj := Nat.lt_of_lt_of_le j.isLt hl
    obtain ⟨loj, hij, dj⟩ := slotp_nat S hl j
    have ea : (dataPtr (slotp S j) + UInt64.ofNat k).toNat = (slotp S j).toNat + 88 + k := by
      rw [u64_add_ofNat_toNat_noWrap (by omega)]; omega
    by_cases ne : i = j
    · subst ne
      rw [dat, ite_eq_left rfl]
      dsimp only
      rw [patch_byte (by simpa using hk)]
      have old := h.data i k hk
      rw [byteArrayRead, dite_eq_left (by simpa using hk)] at old
      by_cases ins : o.toNat ≤ k ∧ k < o.toNat + bytes.length
      · have w := memReadBytes_at t'.mem (dataPtr (slotp S i) + o) (i := k - o.toNat) (n := bytes.length) (by omega)
        rw [written] at w
        rw [ite_eq_left ins.1, w, Option.getD_some, u64_add_assoc]
        congr 2
        apply UInt64.toNat_inj.mp
        rw [UInt64.toNat_add, UInt64.toNat_ofNat', UInt64.toNat_ofNat']
        omega
      · refine (frame _ fun q => ins ?_).trans (old.trans ?_)
        · obtain ⟨q1, q2⟩ := q; omega
        · split
          · rw [List.getElem?_eq_none (by omega)]; rfl
          · rfl
    · rw [dat, ite_eq_right ne]
      refine (frame _ fun q => ?_).trans (h.data j k hk)
      obtain ⟨q1, q2⟩ := q
      have dis := apart S (i := ⟨i.val, li⟩) (j := ⟨j.val, lj⟩) (fun x => ne (Fin.ext (Fin.mk.inj x))) (S.full _ i.isLt) (S.full _ j.isLt)
      change (slotp S i).toNat + 88 + ((inp c ms sg ix pid hl).acct i).data.size + 10240 ≤ (slotp S j).toNat ∨
        (slotp S j).toNat + 88 + ((inp c ms sg ix pid hl).acct j).data.size + 10240 ≤ (slotp S i).toNat at dis
      omega
  · intro w hw
    rcases List.mem_cons.mp hw with rfl | hw
    · exact ⟨wr, own, fit⟩
    · exact h.ok w hw

theorem span_write (S : Prefix n c ms sg ix pid) (hl : n ≤ ms.length) (i : Fin n) (o : UInt64) (w : Nat)
    (fit : o.toNat + w ≤ ((inp c ms sg ix pid hl).acct i).data.size) : (dataPtr (slotp S i) + o).toNat + w ≤ 2 ^ 64 := by
  obtain ⟨_, b, d⟩ := slotp_nat S hl i
  rw [u64_add_toNat_noWrap (by omega)]; omega

/-- `m` runs without error, returns `v` and leads to a state with writes `ws'`. -/
def Eff {α : Type} (S : Prefix n c ms sg ix pid) (hl : n ≤ ms.length) (m : SolanaM α) (t : SvmState) (v : α)
    (ws' : List (Wr n)) (room' : Nat) : Prop := ∃ t', m t = .ok v t' ∧ At S hl ws' room' t'

section Stores
variable (h : At S hl ws room t) (i : Fin n) (o : UInt64)
  (wr : (inp c ms sg ix pid hl).writable i = true) (own : ((inp c ms sg ix pid hl).acct i).owner = pid)
include h wr own
theorem st_8 (v : UInt8) (fit : o.toNat + 1 ≤ ((inp c ms sg ix pid hl).acct i).data.size) :
    Eff S hl (storeU8 (dataPtr (slotp S i)) o v) t () (⟨i, o.toNat, [v]⟩ :: ws) room := by
  refine ⟨_, rfl, h.store i o wr own fit (fun a na => ?_) ?_ rfl rfl⟩
  · have : a ≠ dataPtr (slotp S i) + o := fun e => na (e ▸ ⟨Nat.le_refl _, Nat.lt_succ_self _⟩)
    simp [SvmState.writeU8, this]
  · simp [memReadBytes, SvmState.writeU8]
theorem st_32 (v : UInt32) (fit : o.toNat + 4 ≤ ((inp c ms sg ix pid hl).acct i).data.size) :
    Eff S hl (storeU32 (dataPtr (slotp S i)) o v) t () (⟨i, o.toNat, u32ToLeBytes v⟩ :: ws) room := by
  have sp := span_write S hl i o 4 fit
  refine ⟨_, rfl, h.store i o wr own fit (fun a na => ?_) ?_ rfl rfl⟩
  · exact SymExec.mem_writeU32_of_not_wspan t v (fun x => na ((SymExec.WSpan.iff_inSpanNat sp).mp x))
  · exact (memReadBytes_4_eq_u32ToLeBytes ..).trans (congrArg u32ToLeBytes (readU32_writeU32_same ..))
theorem st_64 (v : UInt64) (fit : o.toNat + 8 ≤ ((inp c ms sg ix pid hl).acct i).data.size) :
    Eff S hl (storeU64 (dataPtr (slotp S i)) o v) t () (⟨i, o.toNat, u64ToLeBytes v⟩ :: ws) room := by
  have sp := span_write S hl i o 8 fit
  refine ⟨_, rfl, h.store i o wr own fit (fun a na => ?_) ?_ rfl rfl⟩
  · exact mem_writeU64_outside_span t _ a v sp na
  · exact (memReadBytes_8_eq_u64ToLeBytes ..).trans (congrArg u64ToLeBytes (readU64_writeU64_same' ..))
end Stores

/-- Stack work: memory above the stack is unchanged. -/
theorem At.stack {t' : SvmState} (h : At S hl ws room t) {room' : Nat} (mem : MemStackOr t t' (fun _ => False))
    (slot : t'.slot = t.slot) (sp : room' ≤ t'.stackSp.toNat ∧ t'.stackSp.toNat ≤ STACK_MEM_HI.toNat ∧ t'.stackSp.toNat % 8 = 0) :
    At S hl ws room' t' := by
  have up : ∀ a : UInt64, STACK_MEM_HI.toNat ≤ a.toNat → t'.mem a = t.mem a := fun a la =>
    mem a (by unfold stackOrRegion; simp only [or_false]; omega)
  refine ⟨fun a la na => (up a la).trans (h.keep a la na), fun i k hk => (up _ ?_).trans (h.data i k hk), slot.trans h.slot, sp, h.ok⟩
  obtain ⟨lo, hi, d⟩ := slotp_nat S hl i
  rw [u64_add_ofNat_toNat_noWrap (by omega)]; omega

/-- The clock read that every program writes out by hand; only the error code differs. -/
def clockWith (E : UInt64 → UInt64) : SolanaM UInt64 := do
  let buf ← stackAlloc 40
  let rc ← sysGetClock buf
  SolanaM.require (rc == 0) (E rc)
  loadU64 buf 0

theorem bind_mono {α β : Type} {m : SolanaM α} {f g : α → SolanaM β} {s t : SvmState} {v : β}
    (k : ∀ a s, f a s = .ok v t → g a s = .ok v t) (h : (m >>= f) s = .ok v t) : (m >>= g) s = .ok v t := by
  change (match m s with | .ok a s => f a s | .err e s => .err e s) = _ at h
  change (match m s with | .ok a s => g a s | .err e s => .err e s) = _
  cases e : m s with
  | ok a s => rw [e] at h; exact k a s h
  | err => rw [e] at h; exact h

theorem clockWith_ok {E : UInt64 → UInt64} {s t : SvmState} {v : UInt64} (h : getClockSlot s = .ok v t) : clockWith E s = .ok v t :=
  bind_mono (fun _ _ => bind_mono fun rc _ h => by
    cases e : (rc == 0) with
    | false => rw [e] at h; cases h
    | true => rw [e] at h; exact (congrArg (fun p => rawLoadU64 p _) (u64_add_0 _)).trans h) h

theorem ef_getClock (h : At S hl ws room t) (r : 41 ≤ room) : Eff S hl getClockSlot t c.slot ws (room - 40) := by
  obtain ⟨r1, r2, r3⟩ := h.sp
  obtain ⟨v, t', x, rfl, sp⟩ := TxForward.fwd_getClockSlot t ⟨by omega, r2⟩ r3
  have e : t'.stackSp.toNat = t.stackSp.toNat - 40 := by
    rw [sp, u64_sub_toNat_noWrap (by change 40 ≤ _; omega)]; rfl
  exact ⟨t', h.slot ▸ x.run, h.stack x.mem x.slotEq (by omega)⟩
theorem ef_clock (E : UInt64 → UInt64) (h : At S hl ws room t) (r : 41 ≤ room) : Eff S hl (clockWith E) t c.slot ws (room - 40) := by
  obtain ⟨t', r, h'⟩ := ef_getClock h r
  exact ⟨t', clockWith_ok r, h'⟩

/-- Logs touch no memory. -/
theorem ef_log64 (h : At S hl ws room t) (a b d e f : UInt64) : Eff S hl (log64 a b d e f) t () ws room :=
  ⟨_, rfl, ⟨h.keep, h.data, h.slot, h.sp, h.ok⟩⟩

/-! ### Header words, block copies, the stack -/

section KeyWords
variable (h : At S hl ws room t) (i : Fin n) {p q : UInt64} (hp : p = slotp S i + q)
include h hp
theorem key_w0 (hk : q.toNat = 8) : rawLoadU64 p t = .ok ((inp c ms sg ix pid hl).key i).w0 t := by
  obtain rfl : q = 8 := UInt64.toNat_inj.mp hk
  subst hp; exact congrArg (SvmStep.ok · t) (congrArg Pubkey.w0 (key_account h i))
theorem key_w1 (hk : q.toNat = 16) : rawLoadU64 p t = .ok ((inp c ms sg ix pid hl).key i).w1 t := by
  obtain rfl : q = 8 + 8 := UInt64.toNat_inj.mp hk
  subst hp; rw [← u64_add_assoc]; exact congrArg (SvmStep.ok · t) (congrArg Pubkey.w1 (key_account h i))
theorem key_w2 (hk : q.toNat = 24) : rawLoadU64 p t = .ok ((inp c ms sg ix pid hl).key i).w2 t := by
  obtain rfl : q = 8 + 16 := UInt64.toNat_inj.mp hk
  subst hp; rw [← u64_add_assoc]; exact congrArg (SvmStep.ok · t) (congrArg Pubkey.w2 (key_account h i))
theorem key_w3 (hk : q.toNat = 32) : rawLoadU64 p t = .ok ((inp c ms sg ix pid hl).key i).w3 t := by
  obtain rfl : q = 8 + 24 := UInt64.toNat_inj.mp hk
  subst hp; rw [← u64_add_assoc]; exact congrArg (SvmStep.ok · t) (congrArg Pubkey.w3 (key_account h i))
end KeyWords

/-- Copying an account's key into account data. -/
theorem raw_copy (h : At S hl ws room t) (i j : Fin n) {p q : UInt64} {k : Nat} (hp : p = dataPtr (slotp S i) + q) (hk : q.toNat = k)
    (wr : (inp c ms sg ix pid hl).writable i = true) (own : ((inp c ms sg ix pid hl).acct i).owner = pid)
    (fit : k + 32 ≤ ((inp c ms sg ix pid hl).acct i).data.size) :
    Eff S hl (pubkeyCopy p (keyPtr (slotp S j))) t () (⟨i, k, pubkeyToBytes ((inp c ms sg ix pid hl).key j)⟩ :: ws) room := by
  subst hp hk
  obtain ⟨loi, hii, di⟩ := slotp_nat S hl i
  obtain ⟨loj, hij, dj⟩ := slotp_nat S hl j
  have sp := span_write S hl i q 32 fit
  have kj : (keyPtr (slotp S j)).toNat = (slotp S j).toNat + 8 := u64_add_toNat_noWrap (b := 8) (show (slotp S j).toNat + 8 < _ by omega)
  have e : (dataPtr (slotp S i) + q).toNat = (slotp S i).toNat + 88 + q.toNat := by rw [u64_add_toNat_noWrap (by omega)]; omega
  have dis : spansDisjoint (dataPtr (slotp S i) + q) 32 (keyPtr (slotp S j)) 32 := by
    unfold spansDisjoint
    rw [show (32 : UInt64).toNat = 32 from rfl, e, kj]
    by_cases ij : i = j
    · subst ij; omega
    · have li := Nat.lt_of_lt_of_le i.isLt hl
      have lj := Nat.lt_of_lt_of_le j.isLt hl
      have dis := apart S (i := ⟨i.val, li⟩) (j := ⟨j.val, lj⟩) (fun x => ij (Fin.ext (Fin.mk.inj x))) (S.full _ i.isLt) (S.full _ j.isLt)
      change (slotp S i).toNat + 88 + ((inp c ms sg ix pid hl).acct i).data.size + 10240 ≤ (slotp S j).toNat ∨
        (slotp S j).toNat + 88 + ((inp c ms sg ix pid hl).acct j).data.size + 10240 ≤ (slotp S i).toNat at dis
      omega
  refine ⟨_, (pubkeyCopy_ok_iff _ _ t _ dis sp (by omega)).mpr rfl, h.store i q wr own fit (fun a na => ?_) ?_ rfl rfl⟩
  · exact mem_writePubkey_outside_span t _ a _ sp na
  · rw [key_account h j]
    exact (memReadBytes_32_eq_pubkeyToBytes _ _).trans (congrArg pubkeyToBytes (readPubkey_writePubkey_same t _ _ sp))

theorem raw_zero (h : At S hl ws room t) (i : Fin n) {p q r count : UInt64} {k m : Nat} (hp : p + r = dataPtr (slotp S i) + q)
    (hk : q.toNat = k) (wr : (inp c ms sg ix pid hl).writable i = true) (own : ((inp c ms sg ix pid hl).acct i).owner = pid)
    (nw : p.toNat + r.toNat + count.toNat * 8 < 2 ^ 64) (hm : count.toNat * 8 = m)
    (fit : k + m ≤ ((inp c ms sg ix pid hl).acct i).data.size) :
    Eff S hl (CPI.zeroWords p r count) t () (⟨i, k, List.replicate m 0⟩ :: ws) room := by
  subst hk hm
  obtain ⟨u, t', x, _⟩ := TxForward.fwd_zeroWords p r count t nw
  obtain ⟨sp, zero, same⟩ := CPI.zeroWords_exact p r count t t' nw x.run
  have e : (p + r).toNat = p.toNat + r.toNat := u64_add_toNat_noWrap (by omega)
  refine ⟨t', x.run, h.store i q wr own (by rw [List.length_replicate]; exact fit) (fun a na => ?_) ?_ x.slotEq sp⟩
  · rw [List.length_replicate, ← hp] at na
    refine same a ?_
    unfold inSpanNat at na
    omega
  · rw [List.length_replicate, ← hp]
    apply List.ext_getElem?
    intro b
    by_cases hb : b < count.toNat * 8
    · rw [memReadBytes_at _ _ hb, List.getElem?_replicate, ite_eq_left hb]
      have : (p + r + UInt64.ofNat b).toNat = p.toNat + r.toNat + b := by rw [u64_add_ofNat_toNat_noWrap (by omega), e]
      rw [zero _ (by omega) (by omega)]
    · rw [List.getElem?_eq_none (by rw [memReadBytes_len]; omega), List.getElem?_eq_none (by rw [List.length_replicate]; omega)]

theorem no_wrap (S : Prefix n c ms sg ix pid) (hl : n ≤ ms.length) (i : Fin n) {r w : UInt64} (l : r.toNat + w.toNat * 8 ≤ 10240) :
    (dataPtr (slotp S i)).toNat + r.toNat + w.toNat * 8 < 2 ^ 64 := by
  obtain ⟨_, b, d⟩ := slotp_nat S hl i
  omega

/-- A stack buffer. -/
theorem alloc (h : At S hl ws room t) {sz : UInt64} {s : Nat} (al : ((sz + 7) &&& 0xFFFFFFFFFFFFFFF8).toNat = s)
    (r : s + 1 ≤ room) (m8 : s % 8 = 0) :
    ∃ p t', stackAlloc sz t = .ok p t' ∧ At S hl ws (room - s) t' ∧ Stk t' p s [] := by
  obtain ⟨r1, r2, r3⟩ := h.sp
  have e : (t.stackSp - ((sz + 7) &&& 0xFFFFFFFFFFFFFFF8)).toNat = t.stackSp.toNat - s := by
    rw [u64_sub_toNat_noWrap (by omega), al]
  refine ⟨_, _, rfl, h.stack (fun a _ => rfl) rfl (by rw [e]; omega), ⟨by rw [e]; omega, rfl, nofun⟩⟩

/-- A word stored into the stack buffer. -/
theorem push (h : At S hl ws room t) {p q o : Ptr} {size : Nat} {cells : List (Nat × UInt64)} (b : Stk t p size cells) (v : UInt64)
    {k : Nat} (hp : q = p + o) (hk : o.toNat = k) (fit : k + 8 ≤ size)
    (free : cells.all (fun w => Nat.ble (w.1 + 8) k || Nat.ble (k + 8) w.1 && Nat.ble (w.1 + 8) size) = true) :
    ∃ t', rawStoreU64 q v t = .ok () t' ∧ At S hl ws room t' ∧ Stk t' p size ((k, v) :: cells) := by
  subst hp hk
  have top := b.top
  have hi : STACK_MEM_HI.toNat < 2 ^ 60 := by decide
  have e : (p + o).toNat = p.toNat + o.toNat := u64_add_toNat_noWrap (by omega)
  refine ⟨_, rfl, h.stack (fun a na => ?_) rfl h.sp, ⟨top, b.sp, fun w hw => ?_⟩⟩
  · refine mem_writeU64_outside_span t _ a v (by omega) (fun q => na ?_)
    unfold stackOrRegion
    have e8 : (8 : UInt64).toNat = 8 := rfl
    exact .inl (by obtain ⟨q1, q2⟩ := q; omega)
  · rcases List.mem_cons.mp hw with rfl | hw
    · dsimp only; rw [show UInt64.ofNat o.toNat = o from UInt64.ofNat_toNat ..]; exact readU64_writeU64_same' ..
    · have f := List.all_eq_true.mp free w hw
      simp only [Bool.or_eq_true, Bool.and_eq_true, Nat.ble_eq] at f
      have ew : (p + UInt64.ofNat w.1).toNat = p.toNat + w.1 := u64_add_ofNat_toNat_noWrap (by omega)
      rw [← b.has w hw]
      exact readU64_writeU64_disjoint_span t _ _ v (by omega) (by omega) (by
        unfold spansDisjoint; rw [show (8 : UInt64).toNat = 8 from rfl]; omega)

end Ripsolve.Any
