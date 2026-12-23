import LeanSVM.Verify.TransactionStepFacts
import LeanSVM.Verify.DslPostStage
import Percolator.Insurance.Audit.InsuranceCpi
import Percolator.Insurance.Proofs.DepositRun

/-!
# Percolator.Insurance.Proofs.RecordRun

For the opcodes that call no other program: from a successful transaction on the deployed dispatcher to a run of the
opcode's own entry, and from the accounts after the instruction to those after the transaction.
-/
set_option autoImplicit false

namespace Percolator.Insurance.Proofs.RecordRun

open LeanSVM LeanSVM.Input LeanSVM.Verify LeanSVM.Verify.HandlerContract
open LeanSVM.Verify.ConstructiveChainAuto
open Percolator Percolator.InsuranceModule Percolator.Insurance.Audit

variable {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {pid : Pubkey}
  {cpi : VerifyCpiHandler} {linked : List (List UInt8)}

/-! ### Removing empty accounts at the end of the transaction -/

private theorem reaped_go (all : List TxAccMeta) (specs : List SerializedAccSpec) (post : SvmState) :
    ∀ (idx : Nat) (ms : List TxAccMeta) (ss : List SerializedAccSpec) (acc acc' : Pubkey → Option ChainAcct),
      (∀ k a, a.lamports ≠ 0 → acc k = some a → acc' k = some a) →
      ∀ k a, a.lamports ≠ 0 → commitIxAcctsGo all specs post idx ms ss acc k = some a →
        commitAcctsGo all specs post idx ms ss acc' k = some a := by
  intro idx ms
  induction ms generalizing idx with
  | nil => exact fun _ _ _ same => same
  | cons m ms ih =>
    intro ss acc acc' same
    cases ss with
    | nil => exact same
    | cons s ss =>
      refine ih (idx + 1) ss _ _ fun k a funded get => ?_
      dsimp only at get ⊢
      split at get
      · next wr =>
        rw [ite_eq_left wr]
        dsimp only at get ⊢
        split at get
        · next eq =>
          cases get
          rw [ite_eq_left eq, beq_false_of_ne funded]
          rfl
        · next ne =>
          rw [ite_eq_right ne]
          exact same k a funded get
      · next wr =>
        rw [ite_eq_right wr]
        exact same k a funded get

/-- An account that has lamports after the instruction is still there after the transaction. -/
theorem commitTx_of_commitIx {post : SvmState} {k : Pubkey} {a : ChainAcct} (funded : a.lamports ≠ 0)
    (get : (commitIx c ms sg post).accts k = some a) : (commitTx c ms sg post).accts k = some a :=
  reaped_go ms _ post 0 ms _ _ _ (fun _ _ _ h => h) k a funded get

private theorem unreaped_go (all : List TxAccMeta) (specs : List SerializedAccSpec) (post : SvmState) :
    ∀ (idx : Nat) (ms : List TxAccMeta) (ss : List SerializedAccSpec) (acc acc' : Pubkey → Option ChainAcct),
      (∀ k a, acc' k = some a → acc k = some a ∧ (a.lamports ≠ 0 ∨ c.accts k = some a)) →
      ∀ k a, commitAcctsGo all specs post idx ms ss acc' k = some a →
        commitIxAcctsGo all specs post idx ms ss acc k = some a ∧ (a.lamports ≠ 0 ∨ c.accts k = some a) := by
  intro idx ms
  induction ms generalizing idx with
  | nil => exact fun _ _ _ same => same
  | cons m ms ih =>
    intro ss acc acc' same
    cases ss with
    | nil => exact same
    | cons s ss =>
      refine ih (idx + 1) ss _ _ fun k a get => ?_
      dsimp only at get ⊢
      split at get
      · next wr =>
        rw [ite_eq_left wr]
        dsimp only at get ⊢
        split at get
        · next eq =>
          split at get
          · cases get
          · next funded =>
            cases get
            rw [ite_eq_left eq]
            exact ⟨rfl, .inl fun zero => funded (beq_iff_eq.mpr zero)⟩
        · next ne =>
          rw [ite_eq_right ne]
          exact same k a get
      · next wr =>
        rw [ite_eq_right wr]
        exact same k a get

/-- An account that is there after the transaction was there after the instruction. -/
theorem commitIx_of_commitTx {post : SvmState} {k : Pubkey} {a : ChainAcct}
    (get : (commitTx c ms sg post).accts k = some a) :
    (commitIx c ms sg post).accts k = some a ∧ (a.lamports ≠ 0 ∨ c.accts k = some a) :=
  unreaped_go ms _ post 0 ms _ _ _ (fun _ _ h => ⟨h, .inr h⟩) k a get

/-! ### From the dispatcher to the handler -/

/-- The entry that the dispatcher runs for a first data byte. -/
def entryOf (op : UInt8) : Ptr → SolanaM Unit := fun input =>
  if op == 0 then handleInitPool input
  else if op == 1 then handleDeposit input
  else if op == 2 then handleWithdraw input
  else if op == 3 then handleCloseReceipt input
  else if op == 4 then requestEntry input
  else if op == 5 then cancelEntry input
  else if op == 6 then forfeitEntry input
  else SolanaM.fail PErr.invalidInstruction

theorem dispatch_eq {st : SvmState} (bounds : AgaveTxBounds c ms sg ix)
    (same : st.mem = (serializeTx c ms sg ix pid).mem) (long : 0 < ix.size) :
    dispatch ACC_MEM_LO st = entryOf (byteArrayRead ix 0) ACC_MEM_LO st := by
  let b := DepositRun.slots bounds pid
  have valid := DepositRun.valid_at (pid := pid) bounds same
  have len : (UInt64.ofNat ix.size).toNat = ix.size := b.ixSlice_len_toNat
  have ge : UInt64.ofNat ix.size ≥ 1 := UInt64.le_iff_toNat_le.mpr (by
    rw [len]
    exact long)
  have tag : st.readU8 (afterAccsPtr ACC_MEM_LO (txAccSpecs c ms sg) + 8 + 0) = byteArrayRead ix 0 :=
    (congrFun same _).trans (TxBuilderAuto.readIxByte b 0 long)
  unfold InsuranceModule.dispatch
  rw [CheckedDispatch.bind_ok valid.parseIxOnly_valid]
  dsimp only
  simp only [SolanaM.require, decide_eq_true ge, ↓reduceIte, Bind.bind, SolanaM.bind, SolanaM.pure, loadU8, rawLoadU8]
  rw [tag]
  rfl

/-- A transaction that succeeds ran the entry of its opcode, and committed what this left. -/
theorem commit_of_ok {entry : Ptr → SolanaM Unit} (bounds : AgaveTxBounds c ms sg ix) (long : 0 < ix.size)
    (op : entryOf (byteArrayRead ix 0) = entry) (ok : insCpiOkL c pid ms sg ix cpi linked = true) :
    ∃ post, Ran entry c ms sg ix pid (commitIx c ms sg post) ∧
      runInsCpiL c pid ms sg ix cpi linked = commitTx c ms sg post := by
  have route := dispatch_eq (pid := pid) (st := DepositRun.start c ms sg ix pid cpi linked) bounds (by exact rfl) long
  rw [op] at route
  change Contract.succeeded (dispatch ACC_MEM_LO (DepositRun.start c ms sg ix pid cpi linked)) = true at ok
  cases run : dispatch ACC_MEM_LO (DepositRun.start c ms sg ix pid cpi linked) with
  | err e s =>
    rw [run] at ok
    cases ok
  | ok u post =>
    refine ⟨post, ⟨_, post, by exact rfl, by exact rfl, by exact rfl, route.symm.trans run, rfl⟩, ?_⟩
    change (match dispatch ACC_MEM_LO (DepositRun.start c ms sg ix pid cpi linked) with
      | .ok () s => commitTx c ms sg s
      | .err _ _ => c) = _
    rw [run]

/-- What the entry leaves in an account with lamports is there after the transaction. -/
theorem ran_of_ok {entry : Ptr → SolanaM Unit} (bounds : AgaveTxBounds c ms sg ix) (long : 0 < ix.size)
    (op : entryOf (byteArrayRead ix 0) = entry) (ok : insCpiOkL c pid ms sg ix cpi linked = true) :
    ∃ c', Ran entry c ms sg ix pid c' ∧ ∀ k a, a.lamports ≠ 0 → c'.accts k = some a →
      (runInsCpiL c pid ms sg ix cpi linked).accts k = some a := by
  obtain ⟨post, ran, after⟩ := commit_of_ok bounds long op ok
  refine ⟨_, ran, fun k a funded get => ?_⟩
  rw [after]
  exact commitTx_of_commitIx funded get

/-- If no writable account is without lamports, every account that is not written is as before, also one that does
    not exist. -/
theorem rest_of_ok {entry : Ptr → SolanaM Unit} (bounds : AgaveTxBounds c ms sg ix) (long : 0 < ix.size)
    (op : entryOf (byteArrayRead ix 0) = entry) (ok : insCpiOkL c pid ms sg ix cpi linked = true)
    (live : InsLive c ms) : ∃ c', Ran entry c ms sg ix pid c' ∧ ∀ writes, Wrote c c' pid writes →
      ∀ k, k ∉ writes.map Prod.fst → (runInsCpiL c pid ms sg ix cpi linked).accts k = c.accts k := by
  obtain ⟨post, ran, after⟩ := commit_of_ok bounds long op ok
  refine ⟨_, ran, fun writes wrote k out => ?_⟩
  rw [after]
  cases wr : metaIsWritable ms k with
  | false => exact commitTx_readOnly_eq c ms sg post wr
  | true =>
    cases get : c.accts k with
    | some a => exact commitTx_of_commitIx (live k wr a get) (wrote.kept k a get out)
    | none =>
      cases now : (commitTx c ms sg post).accts k with
      | none => rfl
      | some b =>
        obtain ⟨here, funded⟩ := commitIx_of_commitTx now
        have same := wrote.others k out
        simp only [Chain.acctOrEmpty, here, get] at same
        rcases funded with h | h
        · exact absurd (by rw [same]) h
        · cases get.symm.trans h

/-- Every address that is not written is as before, or it had an account without lamports, which is gone. -/
theorem every_other_address {entry : Ptr → SolanaM Unit} (bounds : AgaveTxBounds c ms sg ix) (long : 0 < ix.size)
    (op : entryOf (byteArrayRead ix 0) = entry) (ok : insCpiOkL c pid ms sg ix cpi linked = true) :
    ∃ c', Ran entry c ms sg ix pid c' ∧ ∀ writes, Wrote c c' pid writes → ∀ k, k ∉ writes.map Prod.fst →
      (runInsCpiL c pid ms sg ix cpi linked).accts k = c.accts k ∨
        (c.acctOrEmpty k).lamports = 0 ∧ (runInsCpiL c pid ms sg ix cpi linked).accts k = none := by
  obtain ⟨post, ran, after⟩ := commit_of_ok bounds long op ok
  refine ⟨_, ran, fun writes wrote k out => ?_⟩
  rw [after]
  cases now : (commitTx c ms sg post).accts k with
  | none =>
    by_cases broke : (c.acctOrEmpty k).lamports = 0
    · exact .inr ⟨broke, rfl⟩
    · cases get : c.accts k with
      | none => exact .inl rfl
      | some a =>
        have funded : a.lamports ≠ 0 := by simpa only [Chain.acctOrEmpty, get] using broke
        exact absurd (now.symm.trans (commitTx_of_commitIx funded (wrote.kept k a get out))) (by simp)
  | some b =>
    refine .inl ?_
    obtain ⟨here, funded⟩ := commitIx_of_commitTx now
    rcases funded with h | h
    · have same := wrote.others k out
      cases get : c.accts k with
      | none =>
        simp only [Chain.acctOrEmpty, here, get] at same
        exact absurd (by rw [same]) h
      | some a => exact here.symm.trans (wrote.kept k a get out)
    · exact h.symm

/-- The opcodes that can succeed. -/
theorem opcode_of_ok (bounds : AgaveTxBounds c ms sg ix) (long : 0 < ix.size)
    (ok : insCpiOkL c pid ms sg ix cpi linked = true) : let op := byteArrayRead ix 0
    op = 0 ∨ op = 1 ∨ op = 2 ∨ op = 3 ∨ op = 4 ∨ op = 5 ∨ op = 6 := by
  obtain ⟨_, ⟨_, _, _, _, _, run, _⟩, _⟩ := ran_of_ok bounds long rfl ok
  refine Classical.byContradiction fun none_ => ?_
  simp only [not_or] at none_
  obtain ⟨n0, n1, n2, n3, n4, n5, n6⟩ := none_
  simp only [entryOf, beq_false_of_ne n0, beq_false_of_ne n1, beq_false_of_ne n2, beq_false_of_ne n3,
    beq_false_of_ne n4, beq_false_of_ne n5, beq_false_of_ne n6, Bool.false_eq_true, ↓reduceIte] at run
  cases run

/-- One written account: what every account with lamports holds after the transaction. -/
theorem after_one {c' after : Chain} {t : Pubkey} {words : Contract.Words} (wrote : Wrote c c' pid [(t, words)])
    (kept : ∀ k a, a.lamports ≠ 0 → c'.accts k = some a → after.accts k = some a) (k : Pubkey) (a : ChainAcct)
    (get : c.accts k = some a) (funded : a.lamports ≠ 0) :
    after.accts k = some (if k = t then { a with data := afterWrites a words } else a) := by
  split
  · next same =>
    subst same
    exact kept _ _ (by exact funded) (wrote.written _ (.head _) a get)
  · next other => exact kept _ _ funded (wrote.kept k a get (by simpa using other))

/-- Two written accounts: what every account with lamports holds after the transaction. -/
theorem after_two {c' after : Chain} {t u : Pubkey} {words more : Contract.Words}
    (wrote : Wrote c c' pid [(t, words), (u, more)]) (apart : t ≠ u)
    (kept : ∀ k a, a.lamports ≠ 0 → c'.accts k = some a → after.accts k = some a) (k : Pubkey) (a : ChainAcct)
    (get : c.accts k = some a) (funded : a.lamports ≠ 0) :
    after.accts k = some (if k = t then { a with data := afterWrites a words } else
      if k = u then { a with data := afterWrites a more } else a) := by
  split
  · next same =>
    subst same
    exact kept _ _ (by exact funded) (wrote.written _ (.head _) a get)
  · next first =>
    split
    · next same =>
      subst same
      exact kept _ _ (by exact funded) (wrote.written _ (.tail _ (.head _)) a get)
    · next second => exact kept _ _ funded (wrote.kept k a get (by simpa using ⟨first, second⟩))

/-! ### Reading fields back -/

theorem patch_u8_disjoint {ba : ByteArray} {off p : Nat} {v : UInt64} (fit : p < ba.size)
    (apart : p < off ∨ off + 8 ≤ p) : byteArrayRead (patch ba off (u64ToLeBytes v)) p = byteArrayRead ba p := by
  have len : (u64ToLeBytes v).length = 8 := rfl
  rw [patch_byte fit]
  rcases apart with left | right
  · rw [ite_eq_right (by omega)]
    simp [byteArrayRead, fit]
  · rw [ite_eq_left (by omega), List.getElem?_eq_none (by omega), Option.getD_none]
    simp [byteArrayRead, fit]

theorem patch_u32_disjoint {ba : ByteArray} {off p : Nat} {v : UInt64}
    (hFit : p + 4 ≤ ba.size) (hDisj : p + 4 ≤ off ∨ off + 8 ≤ p) :
    byteArrayReadU32 (patch ba off (u64ToLeBytes v)) p = byteArrayReadU32 ba p := by
  have hLen8 : (u64ToLeBytes v).length = 8 := rfl
  have hB : ∀ j < 4, byteArrayRead (patch ba off (u64ToLeBytes v)) (p + j) = byteArrayRead ba (p + j) := by
    intro j hj
    have hlt : p + j < ba.size := by omega
    rw [patch_byte hlt]
    rcases hDisj with hL | hR
    · rw [ite_eq_right (by omega)]
      simp [byteArrayRead, hlt]
    · rw [ite_eq_left (by omega), List.getElem?_eq_none (by omega), Option.getD_none]
      simp [byteArrayRead, hlt]
  unfold byteArrayReadU32
  have hB0 : byteArrayRead (patch ba off (u64ToLeBytes v)) p = byteArrayRead ba p := hB 0 (by decide)
  have hB1 : byteArrayRead (patch ba off (u64ToLeBytes v)) (p + 1) = byteArrayRead ba (p + 1) := hB 1 (by decide)
  have hB2 : byteArrayRead (patch ba off (u64ToLeBytes v)) (p + 2) = byteArrayRead ba (p + 2) := hB 2 (by decide)
  have hB3 : byteArrayRead (patch ba off (u64ToLeBytes v)) (p + 3) = byteArrayRead ba (p + 3) := hB 3 (by decide)
  rw [hB0, hB1, hB2, hB3]

theorem patch_pk_disjoint {ba : ByteArray} {off p : Nat} {v : UInt64}
    (hFit : p + 32 ≤ ba.size) (hDisj : p + 32 ≤ off ∨ off + 8 ≤ p) :
    byteArrayReadPubkey (patch ba off (u64ToLeBytes v)) p = byteArrayReadPubkey ba p := by
  unfold byteArrayReadPubkey
  rw [HandlerCpiWriteback.byteArrayReadU64_patch_disjoint (by omega) (by omega),
    HandlerCpiWriteback.byteArrayReadU64_patch_disjoint (by omega) (by omega),
    HandlerCpiWriteback.byteArrayReadU64_patch_disjoint (by omega) (by omega),
    HandlerCpiWriteback.byteArrayReadU64_patch_disjoint (by omega) (by omega)]

end Percolator.Insurance.Proofs.RecordRun
