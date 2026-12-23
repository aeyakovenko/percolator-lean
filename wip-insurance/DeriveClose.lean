import Percolator.Insurance.Proofs.ClosePromises
import LeanSVM.Verify.ConstructiveChainAuto
open LeanSVM LeanSVM.Verify LeanSVM.Verify.ConstructiveChainAuto
open Percolator Percolator.InsuranceModule Percolator.Insurance.Audit
/-! From the new promises alone: when an old-style call succeeds, and the two old lists of conditions. -/
variable {c : Chain} {pid : Pubkey} {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray}

abbrev asCall (S : LocalTxSetup c ms sg ix pid) (n : 2 ≤ ms.length) (long : 0 < ix.size) (op : byteArrayRead ix 0 = 3) :
    Percolator.Insurance.Audit.CloseReceipt where
  c := c
  pid := pid
  sg := sg
  ix := ix
  metas := ms
  cpi := defaultCpiHandler
  linked := []
  returns := (serializeTx c ms sg ix pid).cpiReturnDataHandler
  enough := n
  fits := S.bounds
  opcode := ⟨long, op⟩
  policy := defaultCpiHandler_satisfies_cpiPolicyNested pid
  unlinked := unlinked_nil

theorem ok_iff (S : LocalTxSetup c ms sg ix pid) (n : 2 ≤ ms.length) (long : 0 < ix.size)
    (op : byteArrayRead ix 0 = 3) : (asCall S n long op).ok ↔ insOk c pid ms sg ix = true := by
  change (∃ post, dispatch ACC_MEM_LO (serializeTx c ms sg ix pid) = .ok () post) ↔
    LeanSVM.Verify.HandlerContract.Contract.succeeded (dispatch ACC_MEM_LO (serializeTx c ms sg ix pid)) = true
  cases dispatch ACC_MEM_LO (serializeTx c ms sg ix pid) with
  | ok u s => exact ⟨fun _ => rfl, fun _ => ⟨s, rfl⟩⟩
  | err e s => exact ⟨fun ⟨_, h⟩ => (nomatch h), fun h => absurd h Bool.false_ne_true⟩

/-- The old refusals, from the new promises only. -/
example (new : Percolator.Insurance.Audit.CloseReceipt.Promises) (receipt owner : TxAccMeta) (rest : List TxAccMeta)
    (S : LocalTxSetup c (receipt :: owner :: rest) sg ix pid) (long : 0 < ix.size) (op : byteArrayRead ix 0 = 3)
    (bad : owner.key ∉ sg ∨ (InsReceiptView.readBytes (c.acctOrEmpty receipt.key).data).owner ≠ owner.key ∨
      (InsReceiptView.readBytes (c.acctOrEmpty receipt.key).data).shares ≠ 0) :
    insOk c pid (receipt :: owner :: rest) sg ix = false := by
  refine Bool.eq_false_iff.mpr fun ok => ?_
  have allowed := (new.1.2 _).mp ((ok_iff S (by simp) long op).mpr ok)
  obtain ⟨_, _, _, _, _, named, signed, empty, _⟩ := allowed
  rcases bad with h | h | h
  · exact h signed
  · exact h named
  · exact h empty

/-- The old success, from the new promises only. -/
example (new : Percolator.Insurance.Audit.CloseReceipt.Promises) (receiptKey ownerKey : Pubkey) (rec : ChainAcct)
    (S : LocalTxSetup c [⟨receiptKey, true⟩, ⟨ownerKey, true⟩] [ownerKey] ix pid) (long : 0 < ix.size)
    (op : byteArrayRead ix 0 = 3) (live : InsLive c [⟨receiptKey, true⟩, ⟨ownerKey, true⟩])
    (get : c.accts receiptKey = some rec) (own : rec.owner = pid) (size : rec.data.size = InsRecOff.size.toNat)
    (mark : (InsReceiptView.readBytes rec.data).magic = MAGIC_INS_RECPT)
    (named : (InsReceiptView.readBytes rec.data).owner = ownerKey)
    (empty : (InsReceiptView.readBytes rec.data).shares = 0)
    (distinct : [receiptKey, ownerKey].Nodup)
    (room : (c.acctOrEmpty ownerKey).lamports.toNat + rec.lamports.toNat < 2 ^ 64) :
    insOk c pid [⟨receiptKey, true⟩, ⟨ownerKey, true⟩] [ownerKey] ix = true := by
  have here : c.acctOrEmpty receiptKey = rec := by
    unfold Chain.acctOrEmpty
    rw [get]
  refine (ok_iff S (by simp) long op).mp ((new.1.2 _).mpr ⟨rfl, distinct, ?_, ?_, ?_, ?_, .head _, ?_, ?_⟩)
  · change metaIsWritable [⟨receiptKey, true⟩, ⟨ownerKey, true⟩] receiptKey = true
    simp [metaIsWritable]
  · change metaIsWritable [⟨receiptKey, true⟩, ⟨ownerKey, true⟩] ownerKey = true
    simp [metaIsWritable]
  · change IsRecord (c.acctOrEmpty receiptKey) pid _ _
    rw [here]
    exact ⟨live receiptKey (by simp [metaIsWritable]) rec get, own, size, mark⟩
  · change (InsReceiptView.readBytes (c.acctOrEmpty receiptKey).data).owner = _
    rw [here]
    exact named
  · change (InsReceiptView.readBytes (c.acctOrEmpty receiptKey).data).shares = _
    rw [here]
    exact empty
  · change _ + (c.acctOrEmpty receiptKey).lamports.toNat < _
    rw [here]
    exact room

/-- The old effects, from the new promises only, on a chain without empty accounts. -/
example (new : Percolator.Insurance.Audit.CloseReceipt.Promises) (receipt owner : TxAccMeta) (rest : List TxAccMeta)
    (S : LocalTxSetup c (receipt :: owner :: rest) sg ix pid) (long : 0 < ix.size) (op : byteArrayRead ix 0 = 3)
    (live : LiveChain c) (ok : insOk c pid (receipt :: owner :: rest) sg ix = true) :
    let after := runIns c pid (receipt :: owner :: rest) sg ix
    after.accts receipt.key = none ∧
    after.accts owner.key = some { c.acctOrEmpty owner.key with
      lamports := (c.acctOrEmpty owner.key).lamports + (c.acctOrEmpty receipt.key).lamports } ∧
    ∀ k, k ≠ receipt.key → k ≠ owner.key → after.accts k = c.accts k := by
  have two : 2 ≤ (receipt :: owner :: rest).length := by simp
  have done := (ok_iff S two long op).mpr ok
  obtain ⟨⟨empty, _⟩, paid, only, _⟩ := new.2.1 _ done
  obtain ⟨_, _, _, _, record, _, _, _, room⟩ := (new.1.2 _).mp done
  intro after
  have same : after = reapZeroLamportAccounts (asCall S two long op).committed := by
    obtain ⟨post, run⟩ := done
    have run' : dispatch ACC_MEM_LO (serializeTx c (receipt :: owner :: rest) sg ix pid) = .ok () post := run
    unfold after Attempt.committed
    rw [run]
    dsimp only
    rw [reapZeroLamportAccounts_commitIx_eq_commitTx c _ sg post live]
    unfold runIns executeChainTxn
    dsimp only
    split
    · next h => cases h.symm.trans run'; rfl
    · next h => cases h.symm.trans run'
  have at_ (k : Pubkey) : after.accts k = (reapZeroLamportAccounts (asCall S two long op).committed).accts k := by
    rw [same]
  have paid' : (asCall S two long op).committed.acctOrEmpty owner.key = { c.acctOrEmpty owner.key with
      lamports := (c.acctOrEmpty owner.key).lamports + (c.acctOrEmpty receipt.key).lamports } := paid
  have empty' : ((asCall S two long op).committed.acctOrEmpty receipt.key).lamports = 0 := empty
  have only' : ∀ k, k ∉ [receipt.key, owner.key] → (asCall S two long op).committed.acctOrEmpty k = c.acctOrEmpty k := only
  clear paid empty only same
  generalize (asCall S two long op).committed = left at at_ paid' empty' only'
  have gone (k : Pubkey) (z : (left.acctOrEmpty k).lamports = 0) : after.accts k = none := by
    rw [at_]
    cases h : left.accts k with
    | none => simp [reapZeroLamportAccounts, h]
    | some a =>
      simp only [Chain.acctOrEmpty, h] at z
      simp [reapZeroLamportAccounts, h, z]
  have stays (k : Pubkey) (nz : (left.acctOrEmpty k).lamports ≠ 0) : after.accts k = some (left.acctOrEmpty k) := by
    rw [at_]
    cases h : left.accts k with
    | none => exact absurd (by simp [Chain.acctOrEmpty, h]) nz
    | some a =>
      simp only [Chain.acctOrEmpty, h] at nz ⊢
      simp [reapZeroLamportAccounts, h, nz]
  refine ⟨gone _ empty', ?_, fun k r o => ?_⟩
  · rw [stays _ ?_, paid']
    rw [paid']
    intro zero
    have nz : (c.acctOrEmpty receipt.key).lamports ≠ 0 := record.1
    have room' : (c.acctOrEmpty owner.key).lamports.toNat + (c.acctOrEmpty receipt.key).lamports.toNat < 2 ^ 64 := room
    have sum := congrArg UInt64.toNat zero
    rw [UInt64.toNat_add, Nat.mod_eq_of_lt room'] at sum
    exact nz (UInt64.toNat_inj.mp (Nat.eq_zero_of_add_eq_zero_left sum))
  · have kept : left.acctOrEmpty k = c.acctOrEmpty k := only' k (by
      intro h
      rcases List.mem_cons.mp h with h | h
      · exact r h
      · exact o (List.mem_singleton.mp h))
    cases h : c.accts k with
    | none => exact gone k (by rw [kept]; simp [Chain.acctOrEmpty, h])
    | some a =>
      have here : c.acctOrEmpty k = a := by simp [Chain.acctOrEmpty, h]
      rw [stays k (by rw [kept, here]; exact live k a h), kept, here]

/-- What `compiled_closeReceipt_auth` said, for a real instruction: whoever closed a receipt signed as its stored owner,
    it was an empty receipt of this program, and right after it the address holds nothing. From the new promises only. -/
example (new : Percolator.Insurance.Audit.CloseReceipt.Promises) (d : Percolator.Insurance.Audit.CloseReceipt)
    (ok : d.ok) : ∃ receipt owner : Pubkey, d.metas.map TxAccMeta.key = [receipt, owner] ∧ receipt ≠ owner ∧
      owner ∈ d.sg ∧ (d.c.acctOrEmpty receipt).owner = d.pid ∧
      byteArrayReadU32 (d.c.acctOrEmpty receipt).data 0 = MAGIC_INS_RECPT ∧
      (InsReceiptView.readBytes (d.c.acctOrEmpty receipt).data).owner = owner ∧
      (InsReceiptView.readBytes (d.c.acctOrEmpty receipt).data).shares = 0 ∧
      (d.committed.acctOrEmpty receipt).lamports = 0 ∧ (d.committed.acctOrEmpty receipt).data.size = 0 ∧
      (d.committed.acctOrEmpty receipt).owner = systemProgId := by
  obtain ⟨count, distinct, _, _, record, named, signed, empty, _⟩ := (new.1.2 d).mp ok
  obtain ⟨⟨noLamports, noData, system⟩, _⟩ := new.2.1 d ok
  have two : d.metas.map TxAccMeta.key = [d.receipt.key, d.owner.key] := by
    refine List.ext_getElem (by simp [count]) fun i less _ => ?_
    have small : i < 2 := by simpa [count] using less
    match i, small with
    | 0, _ => simp only [List.getElem_map]; rfl
    | 1, _ => simp only [List.getElem_map]; rfl
  have ne : d.receipt.key ≠ d.owner.key := by
    have apart : (d.metas.map TxAccMeta.key).Nodup := distinct
    rw [two] at apart
    exact fun same => (List.nodup_cons.mp apart).1 (List.mem_singleton.mpr same)
  exact ⟨d.receipt.key, d.owner.key, two, ne, signed, record.2.1, record.2.2.2, named, empty, noLamports, noData,
    system⟩
