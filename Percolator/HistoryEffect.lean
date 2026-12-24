import LeanSVM.Verify.DslCreateStepRun
import LeanSVM.Verify.PromiseCreate
import LeanSVM.Verify.TokenWords
import LeanSVM.Verify.TypedRecordLemmas
import Percolator.Core.Proofs.KernelPut
import Percolator.HistoryKit

/-!
# A concrete history, without running the program

The kernel needs minutes and many GB to run a program on a concrete chain. Here the calls of an example come from what
is proved about the program instead: its page says that the call succeeds, and the statements below turn what is proved
about its writes into the chain that it leaves. The kernel then only compares the accounts that were written.
-/
set_option autoImplicit false

namespace Percolator.HistoryKit
open LeanSVM LeanSVM.Verify LeanSVM.Verify.HandlerContract LeanSVM.Verify.DslCreateRecord
export Percolator.Core.Proofs.KernelPut (applyFast apply_fast)

/-- Facts about the accounts of an example, each read off by the kernel, with the definitions `defs` unfolded. -/
syntax "facts!" (" [" ident,* "]")? : tactic
macro_rules
  | `(tactic| facts!) => `(tactic| facts! [])
  | `(tactic| facts! [$defs,*]) => `(tactic| (
      try dsimp only [IsRecord, Unused, ChainAcct.isInitSplTokenV1, UsualRent, CanPay, Attempt.Distinct,
        $[$defs:ident],*]
      and_intros
      all_goals first
        | decide +kernel
        | (change metaIsWritable _ _ = true
           decide +kernel)
        | (change _ ∈ (_ : List Pubkey)
           decide +kernel)))

/-- An address, without the bump, that the kernel finds. -/
theorem canonical {seeds : List UInt8} {pid k : Pubkey}
    (found : (tryFindPda seeds (pubkeyToBytes pid)).map (·.1) = some (pubkeyToBytes k)) : AtCanonical seeds pid k := by
  obtain ⟨⟨_, bump⟩, is, rfl⟩ := Option.map_eq_some_iff.mp found
  exact ⟨bump, is⟩

/-! ### What the program sees -/

/-- What a program sees of a call whose first `n` accounts are `key`. The accounts after them, `rest`, are left out. -/
def seenBy {n : Nat} (c : Chain) (ms : List TxAccMeta) (sg : List Pubkey) (ix : ByteArray) (pid : Pubkey)
    (key : Fin n → Pubkey) : Query.Inputs (Fin n) :=
  { key, acct := fun i => c.acctOrEmpty (key i), writable := fun i => metaIsWritable ms (key i),
    signer := fun i => decide (key i ∈ sg), ix, pid }

theorem sees {n : Nat} {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {pid : Pubkey}
    {x : Query.Inputs (Fin n)} (saw : Saw x c ms sg ix pid) {key : Fin n → Pubkey}
    (keys : (ms.take n).map TxAccMeta.key = List.ofFn key) :
    x = { seenBy c ms sg ix pid key with rest := x.rest } := by
  have same : x.key = key := by
    funext i
    have at_ := congrArg (·[i.val]?) (saw.keys.symm.trans keys)
    simp only [List.getElem?_ofFn, i.isLt, ↓reduceDIte, Option.some.injEq] at at_
    exact at_
  obtain ⟨key', acct, writable, signer, ix', pid', rest⟩ := x
  obtain rfl : key' = key := same
  obtain rfl : acct = (seenBy c ms sg ix pid key').acct := funext saw.acct
  obtain rfl : writable = (seenBy c ms sg ix pid key').writable := funext saw.writable
  obtain rfl : signer = (seenBy c ms sg ix pid key').signer := funext saw.signer
  obtain rfl : ix' = ix := saw.data
  obtain rfl : pid' = pid := saw.program
  rfl

/-! ### The chain after a call -/

theorem accts_of {c : Chain} {k : Pubkey} (live : (c.acctOrEmpty k).lamports ≠ 0) :
    c.accts k = some (c.acctOrEmpty k) := by
  cases found : c.accts k with
  | some a => simp only [Chain.acctOrEmpty, found]
  | none => exact absurd (by simp only [Chain.acctOrEmpty, found]) live

theorem committed_eq {entry : Ptr → SolanaM Unit} {op : UInt8} {n : Nat} {d : Attempt entry op n} (ok : d.ok) :
    ∃ post, d.committed = commitIx d.c d.metas d.sg post := by
  obtain ⟨post, run⟩ := ok
  refine ⟨post, ?_⟩
  unfold Attempt.committed
  rw [run]

private theorem commit_eq {c c' : Chain} {ms : List TxAccMeta} {sg : List Pubkey} {post : SvmState}
    (others : c = { c' with accts := c.accts, keysConsistent := c.keysConsistent })
    (accts : (commitIx c ms sg post).accts = c'.accts) : commitIx c ms sg post = c' := by
  obtain ⟨⟩ := c
  obtain ⟨⟩ := c'
  simp only [commitIx, Chain.mk.injEq] at others accts ⊢
  exact ⟨accts, others.2⟩

/-- The call leaves `c'` if `c'` differs from the chain before in its accounts only, and the accounts are those of
the call. -/
theorem committed_accts {entry : Ptr → SolanaM Unit} {op : UInt8} {n : Nat} {d : Attempt entry op n} (ok : d.ok)
    {c' : Chain} (others : d.c = { c' with accts := d.c.accts, keysConsistent := d.c.keysConsistent })
    (accts : d.committed.accts = c'.accts) : d.committed = c' := by
  obtain ⟨post, is⟩ := committed_eq ok
  rw [is] at accts ⊢
  exact commit_eq others accts

/-- The call leaves `update c new` if it leaves the accounts `new` and changes no others. -/
theorem committed_update {entry : Ptr → SolanaM Unit} {op : UInt8} {n : Nat} {d : Attempt entry op n} (ok : d.ok)
    {new : List ChainAcct} (there : ∀ a ∈ new, d.committed.acctOrEmpty a.key = a)
    (only : d.OnlyChanges (new.map (·.key)))
    (live : (∀ a ∈ new, a.lamports ≠ 0) ∧
      ∀ m ∈ d.metas, m.isWritable = true → m.key ∈ new.map (·.key) ∨ (d.c.acctOrEmpty m.key).lamports ≠ 0) :
    d.committed = update d.c new := by
  obtain ⟨post, is⟩ := committed_eq ok
  have accts : d.committed.accts = (update d.c new).accts := by
    funext k
    cases found : new.find? fun a => a.key == k with
    | some a =>
      have listed := List.mem_of_find?_eq_some found
      obtain rfl : a.key = k := by simpa using List.find?_some found
      have now := there a listed
      have alive : (d.committed.acctOrEmpty a.key).lamports ≠ 0 := by
        rw [now]
        exact live.1 a listed
      rw [accts_of alive, now]
      simp only [update, found, Option.some_or]
    | none =>
      have out : k ∉ new.map (·.key) := fun member => by
        obtain ⟨a, listed, rfl⟩ := List.mem_map.mp member
        simpa using List.find?_eq_none.mp found a listed
      simp only [update, found, Option.none_or]
      by_cases passed : metaIsWritable d.metas k = true
      · obtain ⟨m, listed, same⟩ := List.any_eq_true.mp passed
        obtain rfl : m.key = k := by simpa using (Bool.and_eq_true_iff.mp same).1
        have old := (live.2 m listed (Bool.and_eq_true_iff.mp same).2).resolve_left out
        rw [accts_of (only m.key out ▸ old), accts_of old, only m.key out]
      · rw [is]
        exact Handler.commitIx_untouched post k (by simpa using passed)
  exact committed_accts ok rfl accts

theorem append {step : Chain → TxEntry → Chain → Prop} {a b c : Chain} {es fs : List TxEntry}
    (first : HistoryPath step a es b) (second : HistoryPath step b fs c) : HistoryPath step a (es ++ fs) c := by
  induction first with
  | nil => exact second
  | entry step _ ih => exact .entry step (ih second)
  | reap _ ih => exact .reap (ih second)
  | time slot accts _ ih => exact .time slot accts (ih second)

/-- Time passes until `slot`. Said of any chain: on a concrete one the kernel would run the program to compare. -/
theorem waited {step : Chain → TxEntry → Chain → Prop} (c : Chain) {slot : UInt64} (later : c.slot.toNat ≤ slot.toNat)
    {c' : Chain} {es : List TxEntry} (path : HistoryPath step { c with slot } es c') : HistoryPath step c es c' :=
  .time (c' := { c with slot }) later rfl path

/-! ### One account after a call -/

/-- An account that the program wrote words into. -/
theorem wrote_at {c c' : Chain} {pid k : Pubkey} {writes : List (Pubkey × Contract.Words)} {passed : List Pubkey}
    {words : Contract.Words} (wrote : WroteBut c c' pid writes passed) (listed : (k, words) ∈ writes)
    (free : k ∉ passed) (live : (c.acctOrEmpty k).lamports ≠ 0) :
    c'.acctOrEmpty k = { c.acctOrEmpty k with data := applyFast (c.acctOrEmpty k).data words } := by
  have written := wrote.written _ listed free _ (accts_of live)
  rw [TypedRecord.afterWrites_eq, apply_fast] at written
  simp only [Chain.acctOrEmpty] at written ⊢
  rw [written]

theorem ofNat_of {v : UInt64} {n : Nat} (h : v.toNat = n) : v = UInt64.ofNat n := by
  rw [← h, UInt64.ofNat_toNat]

/-- A record that the program made, and who paid for it. -/
theorem created_at {c c' : Chain} {pid payer record : Pubkey} {size : UInt64} {contents : Contract.Words}
    (made : Created c c' pid payer record size contents) :
    let rent := max (c.acctOrEmpty record).lamports.toNat (rentExemptMinBalance c.rent size.toNat)
    c'.acctOrEmpty record = { c.acctOrEmpty record with
      owner := pid, lamports := UInt64.ofNat rent
      data := applyFast (zeroData size) contents } ∧
    c'.acctOrEmpty payer = { c.acctOrEmpty payer with
      lamports :=
        UInt64.ofNat ((c.acctOrEmpty record).lamports.toNat + (c.acctOrEmpty payer).lamports.toNat - rent) } := by
  intro rent
  have paid := made.paid
  rw [made.rent] at paid
  constructor
  · have there := made.there
    rw [ofNat_of made.rent, apply_fast] at there
    conv => lhs; unfold Chain.acctOrEmpty; rw [there]
  · have kept := made.payerKept
    have left : (c'.acctOrEmpty payer).lamports.toNat =
        (c.acctOrEmpty record).lamports.toNat + (c.acctOrEmpty payer).lamports.toNat - rent := by omega
    rwa [ofNat_of left] at kept

/-! ### Token accounts -/

theorem bit_mod (x : BitVec 64) (i : Nat) (h : i < 64) : (x % 4294967296#64)[i] = (decide (i < 32) && x[i]) := by
  rw [← BitVec.getLsbD_eq_getElem h, ← BitVec.getLsbD_eq_getElem h]
  simp only [BitVec.getLsbD, BitVec.toNat_umod]
  exact Nat.testBit_mod_two_pow x.toNat 32 i

/-- The bytes of a word are what the word holds. -/
theorem byte_of_word (d : ByteArray) (o : Nat) {k : Nat} (lt : k < 8) :
    byteArrayRead d (o + k) = (byteArrayReadU64 d o >>> UInt64.ofNat (8 * k)).toUInt8 := by
  unfold byteArrayReadU64 byteArrayReadU32
  have cases : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 := by omega
  rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    simp only [Nat.add_zero, Nat.add_assoc, Nat.reduceAdd]
    apply UInt8.toBitVec_inj.mp
    ext i hi
    have bits : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
    rcases bits with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals simp [BitVec.getElem_or, bit_mod]

/-- Both accounts of a transfer hold what they held, but for the balance. -/
theorem balance_at {entry : Ptr → SolanaM Unit} {op : UInt8} {n : Nat} {d : Attempt entry op n} (ok : d.ok)
    {k : Pubkey} {a : ChainAcct} (kept : OnlyBalance (d.c.acctOrEmpty k) (d.committed.acctOrEmpty k))
    (key : a.key = k) (same : OnlyBalance (d.c.acctOrEmpty k) a) (plain : (d.c.acctOrEmpty k).splIsNative = 0)
    (executable : a.executable = (d.c.acctOrEmpty k).executable)
    (balance : (d.committed.acctOrEmpty k).splAmount = a.splAmount) : d.committed.acctOrEmpty k = a := by
  have flag : (d.committed.acctOrEmpty k).executable = (d.c.acctOrEmpty k).executable := by
    obtain ⟨post, is⟩ := committed_eq ok
    rw [is]
    cases passed : metaIsWritable d.metas k with
    | true =>
      obtain ⟨_, _, -, -, written⟩ := commitIx_writable_slot d.c d.metas d.sg post passed
      simp only [Chain.acctOrEmpty, written]
      rfl
    | false =>
      unfold Chain.acctOrEmpty
      rw [Handler.commitIx_untouched post k passed]
  have data : (d.committed.acctOrEmpty k).data = a.data := by
    refine byteArray_ext_of_read_eq (kept.2.1.trans same.2.1.symm) fun i _ => ?_
    by_cases inside : 64 ≤ i ∧ i < 72
    · obtain ⟨j, rfl⟩ : ∃ j, i = 64 + j := ⟨i - 64, by omega⟩
      rw [byte_of_word _ 64 (by omega), byte_of_word _ 64 (by omega)]
      exact congrArg (fun v : UInt64 => (v >>> UInt64.ofNat (8 * j)).toUInt8) balance
    · exact (kept.2.2.2 i (by omega)).trans (same.2.2.2 i (by omega)).symm
  have name : (d.committed.acctOrEmpty k).key = a.key := (HandlerCpiWriteback.acctOrEmpty_key _ k).trans key.symm
  have owner := kept.1.trans same.1.symm
  have lamports := (kept.2.2.1 plain).trans (same.2.2.1 plain).symm
  have flags := flag.trans executable.symm
  generalize d.committed.acctOrEmpty k = b at *
  cases a
  cases b
  simp only at *
  subst_vars
  rfl

instance (lo hi : Nat) (a b : ChainAcct) : Decidable (OnlyBytes lo hi a b) :=
  decidable_of_iff (b.owner = a.owner ∧ b.data.size = a.data.size ∧ (a.splIsNative = 0 → b.lamports = a.lamports) ∧
      ∀ i < a.data.size, i < lo ∨ hi ≤ i → byteArrayRead b.data i = byteArrayRead a.data i) <| by
    unfold OnlyBytes
    refine and_congr_right fun _ => and_congr_right fun size => and_congr_right fun _ =>
      ⟨fun small i out => ?_, fun all i _ => all i⟩
    by_cases lt : i < a.data.size
    · exact small i lt out
    · unfold byteArrayRead
      rw [dite_eq_right (by omega), dite_eq_right (by omega)]

/-- `a` is the token account `b` with `amount` tokens. -/
abbrev IsWith (b a : ChainAcct) (amount : Nat) : Prop :=
  a.splAmount.toNat = amount ∧ OnlyBytes 64 72 b a ∧ b.splIsNative = 0 ∧ a.executable = b.executable

section Transfer
variable {entry : Ptr → SolanaM Unit} {op : UInt8} {n : Nat} {d : Attempt entry op n}
  {mint src dst auth : Pubkey} {amount : UInt64} {a : ChainAcct}

theorem spent_at (ok : d.ok) (sent : Transferred d.c d.committed mint src dst auth amount) (key : a.key = src)
    (is : (d.c.acctOrEmpty src).splDelegateOpt = 0 ∧
      IsWith (d.c.acctOrEmpty src) a ((d.c.acctOrEmpty src).splAmount.toNat - amount.toNat)) :
    d.committed.acctOrEmpty a.key = a := by
  obtain ⟨own, holds, same, plain, flag⟩ := is
  subst key
  have left := sent.left
  exact balance_at ok (sent.sourceByOwner own) rfl same plain flag (UInt64.toNat_inj.mp (by omega))

theorem received_at (ok : d.ok) (sent : Transferred d.c d.committed mint src dst auth amount) (key : a.key = dst)
    (is : IsWith (d.c.acctOrEmpty dst) a ((d.c.acctOrEmpty dst).splAmount.toNat + amount.toNat)) :
    d.committed.acctOrEmpty a.key = a := by
  obtain ⟨holds, same, plain, flag⟩ := is
  subst key
  exact balance_at ok sent.destinationBytes rfl same plain flag (UInt64.toNat_inj.mp (sent.arrived.trans holds.symm))

end Transfer

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.HistoryKit."

end Percolator.HistoryKit
