import Percolator.Matchers.Proofs.PropAmmInit
import Percolator.Matchers.Proofs.Common
import LeanSVM.Verify.TypedRecordLemmas

/-!
# Percolator.Matchers.Proofs.PropAmmInitViews

`Created` read back through `commitTx`, for the proofs that speak about the chain after the
transaction.
-/

set_option autoImplicit false

namespace Percolator.Matchers.Proofs.PropAmmInit

open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.HandlerContract Percolator Percolator.Matcher
open Percolator.Matchers.Audit.PropAmmInit Percolator.Matchers.Impl

/-- A dispatch that succeeded on a transaction is a `RanCalling`. -/
theorem ran_of_dispatch {c : Chain} {pid : Pubkey} {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray}
    {post : SvmState} (ok : dispatch ACC_MEM_LO (serializeTx c ms sg ix pid) = .ok () post) :
    RanCalling dispatch c ms sg ix pid (commitIx c ms sg post) post.cpiCalls :=
  ⟨serializeTx c ms sg ix pid, post, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    defaultCpiHandler_satisfies_cpiPolicyNested pid, unlinked_nil, ok, rfl, rfl⟩

/-- `commitTx` and `commitIx` agree at a key that is not left empty of lamports. -/
private theorem reap_at (allMetas : List TxAccMeta) (allSpecs : List SerializedAccSpec) (sPost : SvmState)
    (k : Pubkey) :
    ∀ (idx : Nat) (ms : List TxAccMeta) (ss : List SerializedAccSpec) (accIx accTx : Pubkey → Option ChainAcct),
      ((match accIx k with | some a => if a.lamports == 0 then none else some a | none => none) = accTx k) →
      (match commitIxAcctsGo allMetas allSpecs sPost idx ms ss accIx k with
        | some a => if a.lamports == 0 then none else some a
        | none => none) = commitAcctsGo allMetas allSpecs sPost idx ms ss accTx k := by
  intro idx ms
  induction ms generalizing idx with
  | nil => intro ss accIx accTx same; exact same
  | cons m ms' ih =>
    intro ss accIx accTx same
    cases ss with
    | nil => exact same
    | cons sp ss' =>
      unfold commitIxAcctsGo commitAcctsGo
      apply ih (idx + 1) ss'
      by_cases cond : (metaIsWritable allMetas m.key && !sp.isDup) = true
      · simp only [cond, ↓reduceIte]
        by_cases hit : (k == m.key) = true
        · simp only [hit, ↓reduceIte]
        · simp only [hit, Bool.false_eq_true, ↓reduceIte]
          exact same
      · simp only [cond, Bool.false_eq_true, ↓reduceIte]
        exact same

theorem commitTx_at {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey} {post : SvmState} {k : Pubkey}
    (live : ∀ a, c.accts k = some a → a.lamports ≠ 0) :
    (commitTx c ms sg post).accts k =
      match (commitIx c ms sg post).accts k with
      | some a => if a.lamports == 0 then none else some a
      | none => none := by
  unfold commitTx commitIx
  refine (reap_at _ _ _ k _ _ _ _ _ ?_).symm
  cases get : c.accts k with
  | none => rfl
  | some a => simp [beq_false_of_ne (live a get)]

/-- One account written by the instruction, all others as before, seen after the transaction. -/
theorem after_one {c : Chain} {pid : Pubkey} {ms : List TxAccMeta} {sg : List Pubkey} {post : SvmState}
    {target : Pubkey} {words : Contract.Words} {a : ChainAcct}
    (wrote : Wrote c (commitIx c ms sg post) pid [(target, words)]) (live : Live c ms)
    (writable : metaIsWritable ms target = true) (get : c.accts target = some a) :
    (commitTx c ms sg post).accts target = some { a with data := afterWrites a words } ∧
    ∀ k, k ≠ target → (commitTx c ms sg post).accts k = c.accts k := by
  have nonzero := live target writable a get
  constructor
  · rw [commitTx_at (fun b h => live target writable b h),
      wrote.written _ (List.Mem.head _) a get]
    simp [beq_false_of_ne nonzero]
  intro k other
  rcases commitTx_accts_cases c ms sg post k with same | ⟨_, _, _, isWritable, _⟩
  · exact same
  have alive := live k isWritable
  have notWritten : k ∉ [(target, words)].map Prod.fst := by simpa using other
  rw [commitTx_at alive]
  cases found : c.accts k with
  | some b => simp [wrote.kept k b found notWritten, beq_false_of_ne (alive b found)]
  | none =>
    have empty := wrote.others k notWritten
    cases after : (commitIx c ms sg post).accts k with
    | none => rfl
    | some b =>
      simp only [Chain.acctOrEmpty, after, found] at empty
      subst empty
      rfl

private theorem read_words (o : Nat) :
    ∀ (fs : Contract.Words) (d : ByteArray), o + 8 ≤ d.size →
      (∀ w ∈ fs, w.1.toNat + 8 ≤ d.size ∧ (w.1.toNat = o ∨ w.1.toNat + 8 ≤ o ∨ o + 8 ≤ w.1.toNat)) →
      byteArrayReadU64 (DslLifecycle.applyWordsBytes d fs) o =
        fs.foldl (fun r w => if w.1.toNat = o then w.2 else r) (byteArrayReadU64 d o) := by
  intro fs
  induction fs with
  | nil => intro d _ _; rfl
  | cons w rest ih =>
    intro d fit all
    obtain ⟨inside, sep⟩ := all w (List.Mem.head _)
    rw [DslLifecycle.applyWordsBytes, ih _ (by simpa [patch_size] using fit)
      (fun v member => by simpa [patch_size] using all v (List.Mem.tail _ member)), List.foldl_cons]
    congr 1
    by_cases hit : w.1.toNat = o
    · rw [ite_eq_left hit, hit, Contract.byteArrayReadU64_patch_u64 (hit ▸ inside)]
    · rw [ite_eq_right hit, HandlerCpiWriteback.byteArrayReadU64_patch_disjoint fit (by omega)]

/-! Small bit facts, proved bit by bit so that they rest on the standard axioms only. -/

private theorem high_word (lo hi : UInt32) : ((lo.toUInt64 ||| hi.toUInt64 <<< 32) >>> 32).toUInt32 = hi := by
  apply UInt32.toBitVec_inj.mp
  apply BitVec.eq_of_getLsbD_eq
  intro i bound
  have past : ¬ 32 + i < 32 := by omega
  have small : 32 + i < 64 := by omega
  simp [bound, past, small, BitVec.getLsbD_of_ge]

private theorem low_byte (x y : UInt8) : (x.toUInt64 ||| y.toUInt64 <<< 8).toUInt8 = x := by
  apply UInt8.toBitVec_inj.mp
  apply BitVec.eq_of_getLsbD_eq
  intro i bound
  simp [bound]

private theorem next_byte (x y : UInt8) : ((x.toUInt64 ||| y.toUInt64 <<< 8) >>> 8).toUInt8 = y := by
  apply UInt8.toBitVec_inj.mp
  apply BitVec.eq_of_getLsbD_eq
  intro i bound
  have past : ¬ 8 + i < 8 := by omega
  have small : 8 + i < 64 := by omega
  simp [bound, past, small, BitVec.getLsbD_of_ge]

private theorem low32 (d : ByteArray) (o : Nat) : byteArrayReadU32 d o = (byteArrayReadU64 d o).toUInt32 :=
  byteArrayReadU32_eq_u64_toUInt32 d o

private theorem high32 (d : ByteArray) (o : Nat) :
    byteArrayReadU32 d (o + 4) = (byteArrayReadU64 d o >>> 32).toUInt32 :=
  (high_word (byteArrayReadU32 d o) (byteArrayReadU32 d (o + 4))).symm

private theorem byte0 (d : ByteArray) (o : Nat) : byteArrayRead d o = (byteArrayReadU64 d o).toUInt8 := by
  apply UInt8.toBitVec_inj.mp
  apply BitVec.eq_of_getLsbD_eq
  intro i bound
  have low : i < 64 := by omega
  have word : i < 32 := by omega
  have b1 : i < 8 := bound
  have b2 : i < 16 := by omega
  have b3 : i < 24 := by omega
  simp [byteArrayReadU64, byteArrayReadU32, bound, BitVec.getElem_eq_testBit_toNat, BitVec.toNat_umod]
  simp only [show (256 : Nat) = 2 ^ 8 from rfl, Nat.testBit_mod_two_pow, Nat.testBit_shiftLeft,
    ge_iff_le, show ¬ 8 ≤ i by omega, show ¬ 16 ≤ i by omega, show ¬ 24 ≤ i by omega, decide_false,
    Bool.false_and, Bool.and_false, Bool.or_false]

private theorem byte1 (d : ByteArray) (o : Nat) : byteArrayRead d (o + 1) = (byteArrayReadU64 d o >>> 8).toUInt8 := by
  apply UInt8.toBitVec_inj.mp
  apply BitVec.eq_of_getLsbD_eq
  intro i bound
  have past : ¬ 8 + i < 8 := by omega
  have low : 8 + i < 64 := by omega
  have word : 8 + i < 32 := by omega
  have b2 : 8 + i < 16 := by omega
  have b3 : 8 + i < 24 := by omega
  have over : ∀ x : UInt8, x.toNat.testBit (8 + i) = false := fun x =>
    Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le x.toNat_lt (Nat.pow_le_pow_right (by decide) (by omega)))
  have back : 8 + i - 8 = i := by omega
  simp [byteArrayReadU64, byteArrayReadU32, bound, BitVec.getElem_eq_testBit_toNat, BitVec.toNat_umod]
  simp only [show (256 : Nat) = 2 ^ 8 from rfl, show (4294967296 : Nat) = 2 ^ 32 from rfl, Nat.testBit_mod_two_pow,
    Nat.testBit_shiftLeft, Nat.testBit_or, ge_iff_le, over, back, show ¬ 16 ≤ 8 + i by omega,
    show ¬ 24 ≤ 8 + i by omega, show ¬ 32 ≤ 8 + i by omega, show (18446744073709551616 : Nat) = 2 ^ 64 from rfl,
    show 8 ≤ 8 + i by omega, show i < 8 from bound, Nat.testBit_shiftRight,
    word, decide_true, decide_false, Bool.false_and, Bool.and_false, Bool.or_false, Bool.false_or,
    Bool.true_and]

/-- The new context, field by field, as the old promises read it. -/
theorem context_after (a : ChainAcct) (ix : ByteArray) (owner : Pubkey) (size : a.data.size = 272) :
    let d := afterWrites a (contextWords ix owner)
    d.size = 272 ∧ byteArrayReadU32 d 0 = MAGIC_MRET ∧ byteArrayReadU32 d 4 = 0 ∧
    byteArrayReadPubkey d 144 = owner ∧ byteArrayReadU64 d 176 = byteArrayReadU64 ix 4 ∧
    byteArrayReadU64 d 184 = byteArrayReadU64 ix 12 ∧ byteArrayReadU64 d 192 = byteArrayReadU64 ix 20 ∧
    byteArrayRead d 200 = byteArrayRead ix 1 ∧ byteArrayRead d 201 = byteArrayRead ix 2 ∧
    (∀ i < 8, byteArrayReadU64 d (208 + i * 8) = market ix i) := by
  intro d
  have read : ∀ o, o % 8 = 0 → o + 8 ≤ 272 → byteArrayReadU64 d o =
      (contextWords ix owner).foldl (fun r w => if w.1.toNat = o then w.2 else r) (byteArrayReadU64 a.data o) := by
    intro o aligned fit
    have offsets : ∀ w ∈ contextWords ix owner, w.1.toNat % 8 = 0 ∧ w.1.toNat + 8 ≤ 272 := by
      intro w member
      have all : ((contextWords ix owner).map Prod.fst).all
          (fun o => o.toNat % 8 == 0 && decide (o.toNat + 8 ≤ 272)) = true := by
        simp only [contextWords, LeanSVM.Writes.put, LeanSVM.Writes.nil, List.map_cons, List.map_nil,
          PropOff.halfSpreadBps, PropOff.impactBps, PropOff.maxFillQty, PropOff.paused]
        set_option maxRecDepth 4000 in decide
      simpa using List.all_eq_true.mp all w.1 (List.mem_map_of_mem member)
    rw [show d = DslLifecycle.applyWordsBytes a.data (contextWords ix owner) from TypedRecord.afterWrites_eq ..]
    refine read_words o _ _ (by omega) fun w member => ?_
    have := offsets w member
    omega
  have words : ∀ i < 8, byteArrayReadU64 d (208 + i * 8) = market ix i := by
    intro i hi
    have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals
      rw [read _ (by decide) (by decide)]
      rfl
  have w0 : byteArrayReadU64 d 0 = MAGIC_MRET.toUInt64 := by rw [read 0 (by decide) (by decide)]; rfl
  have w200 : byteArrayReadU64 d 200 =
      (byteArrayRead ix 1).toUInt64 ||| ((byteArrayRead ix 2).toUInt64 <<< 8) := by
    rw [read 200 (by decide) (by decide)]; rfl
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, words⟩
  · rw [show d = DslLifecycle.applyWordsBytes a.data (contextWords ix owner) from TypedRecord.afterWrites_eq ..,
      DslLifecycle.applyWordsBytes_size, size]
  · rw [low32, w0]; decide
  · rw [show (4 : Nat) = 0 + 4 from rfl, high32, w0]; decide
  · unfold byteArrayReadPubkey
    rw [read 144 (by decide) (by decide), read (144 + 8) (by decide) (by decide),
      read (144 + 16) (by decide) (by decide), read (144 + 24) (by decide) (by decide)]
    rfl
  · rw [read 176 (by decide) (by decide)]; rfl
  · rw [read 184 (by decide) (by decide)]; rfl
  · rw [read 192 (by decide) (by decide)]; rfl
  · rw [byte0, w200]; exact low_byte _ _
  · rw [show (201 : Nat) = 200 + 1 from rfl, byte1, w200]; exact next_byte _ _

end Percolator.Matchers.Proofs.PropAmmInit
