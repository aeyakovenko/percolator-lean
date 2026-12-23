import Percolator.Insurance.Audit.InsuranceStart
import Percolator.Insurance.Proofs.CancelPromises
import Percolator.Insurance.Proofs.ForfeitPromises
import Percolator.Insurance.Proofs.InsuranceLedgerKit

/-!
# Percolator.Insurance.Proofs.ExitFrames

Ops 4 `RequestWithdraw`, 5 `CancelWithdraw` and 6 `Forfeit` for the promises about all operations: whose receipt they
change, that the program's accounts keep their kind, and that receipts never hold more shares than their pool.
-/
set_option autoImplicit false

namespace Percolator.Insurance.Proofs.ExitFrames

open LeanSVM LeanSVM.Verify LeanSVM.Verify.VerifiedHandler LeanSVM.Verify.HandlerContract
open LeanSVM.Verify.ConstructiveChainAuto
open Percolator Percolator.InsuranceModule Percolator.Insurance.Audit
open RecordRun

variable {c c' : Chain} {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {pid : Pubkey}
  {cpi : VerifyCpiHandler} {linked : List (List UInt8)}

/-- The receipt `k` of a signer stays a receipt of the same pool. -/
structure Receipt (c c' : Chain) (pid : Pubkey) (sg : List Pubkey) (k : Pubkey) (r r' : ChainAcct) : Prop where
  old : c.accts k = some r
  new : c'.accts k = some r'
  owned : r.owner = pid
  size : r.data.size = InsRecOff.size.toNat
  tag : (InsReceiptView.readBytes r.data).magic = MAGIC_INS_RECPT
  signed : (InsReceiptView.readBytes r.data).owner ∈ sg
  same' : r' = { r with data := r'.data }
  size' : r'.data.size = r.data.size
  tag' : (InsReceiptView.readBytes r'.data).magic = (InsReceiptView.readBytes r.data).magic
  pool' : (InsReceiptView.readBytes r'.data).pool = (InsReceiptView.readBytes r.data).pool
  start' : (InsReceiptView.readBytes r'.data).startSlot = c.slot ∨
    ((InsReceiptView.readBytes r'.data).startSlot = (InsReceiptView.readBytes r.data).startSlot ∧
      (InsReceiptView.readBytes r'.data).earning ≤ (InsReceiptView.readBytes r.data).earning)

/-- The pool `k` has `less` shares fewer. -/
structure Pool (c c' : Chain) (pid : Pubkey) (less : UInt64) (k : Pubkey) (p p' : ChainAcct) : Prop where
  old : c.accts k = some p
  new : c'.accts k = some p'
  owned : p.owner = pid
  size : InsPoolOff.size.toNat ≤ p.data.size
  tag : (InsPoolView.readBytes p.data).magic = MAGIC_INS_POOL
  same' : p' = { p with data := p'.data }
  size' : p'.data.size = p.data.size
  view' : InsPoolView.readBytes p'.data =
    { InsPoolView.readBytes p.data with totalShares := (InsPoolView.readBytes p'.data).totalShares }
  total' : (InsPoolView.readBytes p'.data).totalShares.toNat + less.toNat =
    (InsPoolView.readBytes p.data).totalShares.toNat

theorem Receipt.owner' {k : Pubkey} {r r' : ChainAcct} (R : Receipt c c' pid sg k r r') : r'.owner = r.owner := by
  rw [R.same']

/-- Only the receipt of a signer changes, and it keeps its shares. Or all its shares go, and its pool counts them no
    longer. -/
def Exit (c c' : Chain) (pid : Pubkey) (sg : List Pubkey) : Prop := ∃ k r r', Receipt c c' pid sg k r r' ∧
  (((InsReceiptView.readBytes r'.data).shares = (InsReceiptView.readBytes r.data).shares ∧
      ∀ j, j ≠ k → c'.accts j = c.accts j) ∨
    ∃ p p', Pool c c' pid (InsReceiptView.readBytes r.data).shares (InsReceiptView.readBytes r.data).pool p p' ∧
      (InsReceiptView.readBytes r'.data).shares = 0 ∧
      ∀ j, j ≠ k → j ≠ (InsReceiptView.readBytes r.data).pool → c'.accts j = c.accts j)

theorem of_empty {c : Chain} {k : Pubkey} {a : ChainAcct} (get : c.accts k = some a) : c.acctOrEmpty k = a := by
  simp [Chain.acctOrEmpty, get]

theorem request_exit (live : InsLive c ms) (bounds : AgaveTxBounds c ms sg ix) (long : 0 < ix.size)
    (op : byteArrayRead ix 0 = 4) (ok : insCpiOkL c pid ms sg ix cpi linked = true) :
    Exit c (runInsCpiL c pid ms sg ix cpi linked) pid sg := by
  have four := (RequestPromises.nothing_left_out c pid ms sg ix cpi linked bounds long op ok).1
  match ms, four with
  | [pool, receipt, owner, mkt], _ =>
    let d : Request := ⟨c, pid, sg, ix, cpi, linked, pool, receipt, owner, mkt, bounds, long, op⟩
    obtain ⟨signed, bound, r, a, b, _, get, _, now⟩ := RequestPromises.facts d ok
    obtain ⟨⟨owned, size, tag, _, named⟩, _⟩ := bound
    rw [of_empty get] at owned size tag named
    obtain ⟨seen, same⟩ := RequestPromises.read_after r size a c.slot b
    refine ⟨receipt.key, r, _, ⟨get, now, owned, size, tag, named ▸ signed, rfl, same, ?_, ?_, ?_⟩, .inl ⟨?_, ?_⟩⟩
    · rw [seen]
    · rw [seen]
    · refine .inr ⟨by rw [seen], ?_⟩
      rw [seen]
      have none_ := (RequestPromises.one_request_at_a_time d ok).2.2.2
      unfold Request.receiptAt at none_
      rw [of_empty get] at none_
      simp only [InsReceiptView.earning, none_]
      exact Nat.sub_le_sub_left (Nat.zero_le _) _
    · rw [seen]
    · obtain ⟨c', ran, rest⟩ := rest_of_ok bounds long (entry := requestEntry) (by
        rw [op]
        rfl) ok live
      obtain ⟨_, _, x, _, _, saw, _, _, _, wrote⟩ := RequestRun.did bounds ran
      intro j other
      refine rest _ wrote j ?_
      rw [← (RequestPromises.keys (d := d) saw).2.1] at other
      simpa using other

theorem cancel_exit (live : InsLive c ms) (bounds : AgaveTxBounds c ms sg ix) (long : 0 < ix.size)
    (op : byteArrayRead ix 0 = 5) (ok : insCpiOkL c pid ms sg ix cpi linked = true) :
    Exit c (runInsCpiL c pid ms sg ix cpi linked) pid sg := by
  have two := CancelPromises.nothing_left_out c pid ms sg ix cpi linked bounds long op ok
  match ms, two with
  | [receipt, owner], _ =>
    let d : Cancel := ⟨c, pid, sg, ix, cpi, linked, receipt, owner, bounds, long, op⟩
    obtain ⟨signed, ⟨owned, size, tag, _, named⟩, _, r, get, _, now⟩ := CancelPromises.facts d ok
    have view := (CancelPromises.request_is_gone d ok).2
    have stay := (CancelPromises.receipt_stays d ok).2.1
    unfold Cancel.receiptAt at view
    rw [of_empty now, of_empty get] at view stay
    rw [of_empty get] at owned size tag named
    refine ⟨receipt.key, r, _, ⟨get, now, owned, size, tag, named ▸ signed, rfl, stay, ?_, ?_, ?_⟩, .inl ⟨?_, ?_⟩⟩
    · rw [view]
    · rw [view]
    · exact .inl (by rw [view])
    · rw [view]
    · obtain ⟨c', ran, rest⟩ := rest_of_ok bounds long (entry := cancelEntry) (by
        rw [op]
        rfl) ok live
      obtain ⟨_, x, saw, _, _, _, wrote⟩ := CancelRun.did bounds ran
      intro j other
      refine rest _ wrote j ?_
      rw [← (CancelPromises.keys (d := d) saw).1] at other
      simpa using other

theorem forfeit_exit (live : InsLive c ms) (bounds : AgaveTxBounds c ms sg ix) (long : 0 < ix.size)
    (op : byteArrayRead ix 0 = 6) (ok : insCpiOkL c pid ms sg ix cpi linked = true) :
    Exit c (runInsCpiL c pid ms sg ix cpi linked) pid sg := by
  have four := ForfeitPromises.nothing_left_out c pid ms sg ix cpi linked bounds long op ok
  match ms, four with
  | [pool, receipt, owner, mkt], _ =>
    let d : Forfeit := ⟨c, pid, sg, ix, cpi, linked, pool, receipt, owner, mkt, bounds, long, op⟩
    obtain ⟨signed, ⟨rb, pb⟩, _, _, _, p, r, total, getP, _, getR, _, sum, nowP, nowR⟩ := ForfeitPromises.facts d ok
    obtain ⟨owned, size, tag, inPool, named⟩ := rb
    obtain ⟨ownedP, sizeP, tagP, _⟩ := pb
    unfold Forfeit.receiptAt Forfeit.poolAt at sum
    rw [of_empty getR, of_empty getP] at sum
    rw [of_empty getR] at owned size tag inPool named
    rw [of_empty getP] at ownedP sizeP tagP
    obtain ⟨seenR, sameR⟩ := ForfeitPromises.receipt_after r size
    obtain ⟨seenP, sameP⟩ := ForfeitPromises.pool_after p sizeP total
    generalize afterWrites p (ForfeitPromises.poolWords total) = data at nowP seenP sameP
    refine ⟨receipt.key, r, _, ⟨getR, nowR, owned, size, tag, named ▸ signed, rfl, sameR, ?_, ?_, ?_⟩, .inr ⟨p, _,
      ⟨inPool ▸ getP, inPool ▸ nowP, ownedP, sizeP, tagP, rfl, sameP, ?_, ?_⟩, ?_, ?_⟩⟩
    · rw [seenR]
    · rw [seenR]
    · refine .inr ⟨by rw [seenR], ?_⟩
      rw [seenR]
      simp [InsReceiptView.earning]
    · rw [seenP]
    · rw [seenP]
      exact sum
    · rw [seenR]
    · obtain ⟨c', ran, rest⟩ := rest_of_ok bounds long (entry := forfeitEntry) (by
        rw [op]
        rfl) ok live
      obtain ⟨_, x, _, _, saw, _, _, _, _, wrote⟩ := ForfeitRun.did bounds ran
      intro j other apart
      refine rest _ wrote j ?_
      rw [inPool] at apart
      obtain ⟨k0, k1, _⟩ := ForfeitPromises.keys (d := d) saw
      rw [← k1] at other
      rw [show pool.key = x.key 0 from k0.symm] at apart
      simpa using ⟨apart, other⟩

/-- Every account is as before, or the program owns it and only its data changed, not the length. -/
theorem Exit.owned (did : Exit c c' pid sg) (j : Pubkey) : c'.accts j = c.accts j ∨ ∃ a b, c.accts j = some a ∧
    a.owner = pid ∧ c'.accts j = some b ∧ b.owner = pid ∧ b.data.size = a.data.size := by
  obtain ⟨k, r, r', R, how⟩ := did
  by_cases here : j = k
  · subst here
    exact .inr ⟨r, r', R.old, R.owned, R.new, R.owner'.trans R.owned, R.size'⟩
  rcases how with ⟨_, rest⟩ | ⟨p, p', P, _, rest⟩
  · exact .inl (rest j here)
  · by_cases pool : j = (InsReceiptView.readBytes r.data).pool
    · subst pool
      exact .inr ⟨p, p', P.old, P.owned, P.new, (by rw [P.same'] : p'.owner = p.owner).trans P.owned, P.size'⟩
    · exact .inl (rest j here pool)

/-- What the three opcodes do. -/
theorem exit_of_ok (live : InsLive c ms) (bounds : AgaveTxBounds c ms sg ix) (long : 0 < ix.size)
    (op : byteArrayRead ix 0 = 4 ∨ byteArrayRead ix 0 = 5 ∨ byteArrayRead ix 0 = 6)
    (ok : insCpiOkL c pid ms sg ix cpi linked = true) :
    Exit c (runInsCpiL c pid ms sg ix cpi linked) pid sg := by
  rcases op with op | op | op
  · exact request_exit live bounds long op ok
  · exact cancel_exit live bounds long op ok
  · exact forfeit_exit live bounds long op ok

/-- The program's accounts stay pools and receipts. -/
theorem Exit.typed (did : Exit c c' pid sg) (typed : InsOwnedTyped c pid) : InsOwnedTyped c' pid := by
  obtain ⟨k, r, r', R, how⟩ := did
  intro j a get own
  by_cases here : j = k
  · subst here
    cases R.new.symm.trans get
    exact .inr ⟨R.size'.trans R.size, .inr (R.tag'.trans R.tag)⟩
  rcases how with ⟨_, rest⟩ | ⟨p, p', P, _, rest⟩
  · exact typed j a ((rest j here).symm.trans get) own
  · by_cases pool : j = (InsReceiptView.readBytes r.data).pool
    · subst pool
      cases P.new.symm.trans get
      rcases typed _ p P.old P.owned with ⟨_, _, core⟩ | ⟨_, zero | receipt⟩
      · refine .inl ⟨P.size' ▸ P.size, ?_, ?_⟩
        · rw [P.view']
          exact P.tag
        · rw [P.view']
          exact core
      · exact absurd (P.tag.symm.trans zero) (by decide)
      · exact absurd (P.tag.symm.trans receipt) (by decide)
    · exact typed j a ((rest j here pool).symm.trans get) own

/-- The receipt of somebody who did not sign is as before. -/
theorem Exit.kept (did : Exit c c' pid sg) {j : Pubkey} {a : ChainAcct} (get : c.accts j = some a)
    (tag : (InsReceiptView.readBytes a.data).magic = MAGIC_INS_RECPT)
    (unsigned : (InsReceiptView.readBytes a.data).owner ∉ sg) : c'.accts j = some a := by
  obtain ⟨k, r, r', R, how⟩ := did
  have here : j ≠ k := by
    rintro rfl
    cases R.old.symm.trans get
    exact unsigned R.signed
  rcases how with ⟨_, rest⟩ | ⟨p, p', P, _, rest⟩
  · exact (rest j here).trans get
  · refine (rest j here ?_).trans get
    rintro rfl
    cases P.old.symm.trans get
    exact absurd (P.tag.symm.trans tag) (by decide)

/-- Receipts never hold more shares than their pool. -/
theorem Exit.ledger (did : Exit c c' pid sg) {pool : Pubkey} {keys : List Pubkey} (target : TargetPoolLive c pid pool)
    (inv : ShareLedgerInv c pid pool keys) : ShareLedgerInv c' pid pool keys := by
  obtain ⟨k, r, r', R, how⟩ := did
  obtain ⟨t, getT, _, _, tagT⟩ := target
  obtain ⟨nodup, cover, sum⟩ := inv
  have apart : pool ≠ k := by
    rintro rfl
    cases R.old.symm.trans getT
    exact absurd (tagT.symm.trans R.tag) (by decide)
  have was {q : Pubkey} : isInsReceipt c' pid q k = true ↔ isInsReceipt c pid q k = true := by
    simp only [isInsReceipt, R.old, R.new, R.owner', R.size', R.tag', R.pool']
  rcases how with ⟨shares, rest⟩ | ⟨p, p', P, none_, rest⟩
  · have same (j : Pubkey) : receiptSharesOf c' pid pool j = receiptSharesOf c pid pool j := by
      by_cases here : j = k
      · subst here
        unfold receiptSharesOf
        rw [of_empty R.old, of_empty R.new, shares, Bool.eq_iff_iff.mpr was]
      · exact receiptSharesOf_eq_of_accts (rest j here)
    refine ⟨nodup, fun j is => ?_, ?_⟩
    · by_cases here : j = k
      · subst here
        exact cover _ (was.mp is)
      · exact cover j (isInsReceipt_eq_of_accts (rest j here) ▸ is)
    · rw [show c'.acctOrEmpty pool = c.acctOrEmpty pool by simp only [Chain.acctOrEmpty, rest pool apart]]
      exact Nat.le_trans (liveReceiptSum_le_of_pointwise fun j _ => Nat.le_of_eq (same j)) sum
  · have gone (j : Pubkey) (is : j = (InsReceiptView.readBytes r.data).pool) (q : Pubkey) :
        isInsReceipt c' pid q j = false := by
      subst is
      refine isInsReceipt_false_of_ne_magic P.new ?_
      change (InsPoolView.readBytes p'.data).magic ≠ _
      rw [P.view']
      exact P.tag ▸ magic_pool_ne_recpt
    have less (j : Pubkey) (here : j ≠ k) : receiptSharesOf c' pid pool j ≤ receiptSharesOf c pid pool j := by
      by_cases is : j = (InsReceiptView.readBytes r.data).pool
      · unfold receiptSharesOf
        rw [gone j is]
        exact Nat.zero_le _
      · exact Nat.le_of_eq (receiptSharesOf_eq_of_accts (rest j here is))
    have empty : receiptSharesOf c' pid pool k = 0 := by
      unfold receiptSharesOf
      rw [of_empty R.new, none_]
      split
      all_goals rfl
    refine ⟨nodup, fun j is => ?_, ?_⟩
    · by_cases here : j = k
      · subst here
        exact cover _ (was.mp is)
      · by_cases p_ : j = (InsReceiptView.readBytes r.data).pool
        · rw [gone j p_] at is
          cases is
        · exact cover j (isInsReceipt_eq_of_accts (rest j here p_) ▸ is)
    · by_cases mine : pool = (InsReceiptView.readBytes r.data).pool
      · have is : isInsReceipt c pid pool k = true :=
          isInsReceipt_true_iff.mpr ⟨r, R.old, R.owned, R.size, R.tag, mine.symm⟩
        have had : receiptSharesOf c pid pool k = (InsReceiptView.readBytes r.data).shares.toNat := by
          unfold receiptSharesOf
          rw [is, of_empty R.old]
          rfl
        have moved := liveReceiptSum_update_mem nodup (cover k is) fun j _ other => less j other
        have total := P.total'
        rw [mine, of_empty P.old] at sum
        rw [mine, of_empty P.new]
        rw [mine] at moved had empty
        omega
      · rw [show c'.acctOrEmpty pool = c.acctOrEmpty pool by simp only [Chain.acctOrEmpty, rest pool apart mine]]
        refine Nat.le_trans (liveReceiptSum_le_of_pointwise fun j _ => ?_) sum
        by_cases here : j = k
        · subst here
          rw [empty]
          exact Nat.zero_le _
        · exact less j here

end Percolator.Insurance.Proofs.ExitFrames

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Insurance.Proofs.ExitFrames."
