import Percolator.Insurance.Audit.InsuranceStart
import Percolator.Insurance.Proofs.CancelRun
import Percolator.Insurance.Proofs.ForfeitRun
import Percolator.Insurance.Proofs.RequestRun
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

/-! ### What the three handlers write, seen as fields -/

/-- The four words that a request writes. -/
abbrev requestWords (a : RequestRead) (slot : UInt64) (b : RequestPlan) : Contract.Words :=
  [(InsRecOff.pendingWithdrawShares, a.amount), (InsRecOff.withdrawRequestSlot, slot),
    (InsRecOff.withdrawUnlockSlot, b.unlock), (InsRecOff.exitCapPayout, b.limit)]

/-- The four writes, seen as fields of the receipt. -/
theorem request_after (r : ChainAcct) (size : r.data.size = 136) (a : RequestRead) (slot : UInt64) (b : RequestPlan) :
    InsReceiptView.readBytes (afterWrites r (requestWords a slot b)) = { InsReceiptView.readBytes r.data with
      pending := a.amount, requestSlot := slot, unlock := b.unlock, exitCap := b.limit } ∧
    (afterWrites r (requestWords a slot b)).size = r.data.size := by
  constructor
  · simp (disch := first | omega | (simp [patch_size, size])) [InsReceiptView.readBytes, afterWrites,
      Contract.words, Contract.apply,
      InsRecOff.pendingWithdrawShares, InsRecOff.withdrawRequestSlot, InsRecOff.withdrawUnlockSlot,
      InsRecOff.exitCapPayout, InsReceiptView.magicOff, InsReceiptView.sharesOff,
      InsReceiptView.poolOff, InsReceiptView.ownerOff, InsReceiptView.depositSlotOff, InsReceiptView.pendingOff,
      InsReceiptView.unlockOff, InsReceiptView.startSlotOff, InsReceiptView.requestSlotOff,
      InsReceiptView.exitCapOff, InsReceiptView.minSharesOff, patch_pk_disjoint, patch_u32_disjoint,
      HandlerCpiWriteback.byteArrayReadU64_patch_disjoint, Contract.byteArrayReadU64_patch_u64]
  · simp [afterWrites, Contract.words, Contract.apply, patch_size]

/-- The five writes, seen as fields of the receipt. -/
theorem cancel_after (a : ChainAcct) (size : a.data.size = 136) (slot : UInt64) :
    InsReceiptView.readBytes (afterWrites a (CancelRun.cancelWords slot)) = { InsReceiptView.readBytes a.data with
      pending := 0, requestSlot := 0, unlock := 0, exitCap := 0, startSlot := slot } ∧
    (afterWrites a (CancelRun.cancelWords slot)).size = a.data.size := by
  constructor
  · simp (disch := first | omega | (simp [patch_size, size])) [InsReceiptView.readBytes, afterWrites,
      Contract.words, Contract.apply,
      InsRecOff.pendingWithdrawShares, InsRecOff.withdrawRequestSlot, InsRecOff.withdrawUnlockSlot,
      InsRecOff.exitCapPayout, InsRecOff.startSlot, InsReceiptView.magicOff, InsReceiptView.sharesOff,
      InsReceiptView.poolOff, InsReceiptView.ownerOff, InsReceiptView.depositSlotOff, InsReceiptView.pendingOff,
      InsReceiptView.unlockOff, InsReceiptView.startSlotOff, InsReceiptView.requestSlotOff,
      InsReceiptView.exitCapOff, InsReceiptView.minSharesOff, patch_pk_disjoint, patch_u32_disjoint,
      HandlerCpiWriteback.byteArrayReadU64_patch_disjoint, Contract.byteArrayReadU64_patch_u64]
  · simp [afterWrites, Contract.words, Contract.apply, patch_size]

abbrev poolWords (total : UInt64) : Contract.Words := [(InsPoolOff.totalShares, total)]

/-- The six words that empty the receipt. -/
abbrev receiptWords : Contract.Words :=
  [(InsRecOff.shares, 0), (InsRecOff.minShares, 0), (InsRecOff.pendingWithdrawShares, 0),
    (InsRecOff.withdrawRequestSlot, 0), (InsRecOff.withdrawUnlockSlot, 0), (InsRecOff.exitCapPayout, 0)]

/-- The six writes, seen as fields of the receipt. -/
theorem receipt_after (r : ChainAcct) (size : r.data.size = 136) :
    InsReceiptView.readBytes (afterWrites r receiptWords) = { InsReceiptView.readBytes r.data with
      shares := 0, minShares := 0, pending := 0, requestSlot := 0, unlock := 0, exitCap := 0 } ∧
    (afterWrites r receiptWords).size = r.data.size := by
  constructor
  · simp (disch := first | omega | (simp [patch_size, size])) [InsReceiptView.readBytes, afterWrites,
      Contract.words, Contract.apply, InsRecOff.shares, InsRecOff.minShares,
      InsRecOff.pendingWithdrawShares, InsRecOff.withdrawRequestSlot, InsRecOff.withdrawUnlockSlot,
      InsRecOff.exitCapPayout, InsReceiptView.magicOff, InsReceiptView.sharesOff,
      InsReceiptView.poolOff, InsReceiptView.ownerOff, InsReceiptView.depositSlotOff, InsReceiptView.pendingOff,
      InsReceiptView.unlockOff, InsReceiptView.startSlotOff, InsReceiptView.requestSlotOff,
      InsReceiptView.exitCapOff, InsReceiptView.minSharesOff, patch_pk_disjoint, patch_u32_disjoint,
      HandlerCpiWriteback.byteArrayReadU64_patch_disjoint, Contract.byteArrayReadU64_patch_u64]
  · simp [afterWrites, Contract.words, Contract.apply, patch_size]

/-- The one write, seen as a field of the pool. -/
theorem pool_after (r : ChainAcct) (size : 168 ≤ r.data.size) (total : UInt64) :
    InsPoolView.readBytes (afterWrites r (poolWords total)) =
      { InsPoolView.readBytes r.data with totalShares := total } ∧
    (afterWrites r (poolWords total)).size = r.data.size := by
  constructor
  · simp (disch := omega) [InsPoolView.readBytes, afterWrites,
      Contract.words, Contract.apply, InsPoolOff.totalShares, InsPoolView.magicOff, InsPoolView.bumpOff,
      InsPoolView.kindOff, InsPoolView.cooldownOff, InsPoolView.totalSharesOff, InsPoolView.coreOff,
      InsPoolView.dexOff, InsPoolView.marketOff, InsPoolView.quoteMintOff, InsPoolView.delayOff,
      InsPoolView.marketIdOff, patch_u8_disjoint, patch_pk_disjoint, patch_u32_disjoint,
      HandlerCpiWriteback.byteArrayReadU64_patch_disjoint, Contract.byteArrayReadU64_patch_u64]
  · simp [afterWrites, Contract.words, Contract.apply, patch_size]

theorem only_total {new old : InsPoolView} {total : UInt64} (same : new = { old with totalShares := total }) :
    new = { old with totalShares := new.totalShares } := by
  subst same
  rfl

/-! ### The accounts that they saw -/

theorem small {n : Nat} {x : Query.Inputs (Fin n)} (bounds : AgaveTxBounds c ms sg ix) (saw : Saw x c ms sg ix pid)
    (i : Fin n) : (x.acct i).data.size < 2 ^ 64 := by
  have listed : x.key i ∈ (ms.take n).map TxAccMeta.key := saw.keys ▸ List.mem_ofFn.mpr ⟨i, rfl⟩
  obtain ⟨m, member, same⟩ := List.mem_map.mp listed
  rw [saw.acct i, ← same]
  have := bounds.2.1 m (List.mem_of_mem_take member)
  omega

theorem receipt_seen {n : Nat} {x : Query.Inputs (Fin n)} {i : Fin n} (bounds : AgaveTxBounds c ms sg ix)
    (saw : Saw x c ms sg ix pid) (sat : (Rec.Receipt.account { writable := true }).Sat x i) :
    ∃ r, c.accts (x.key i) = some r ∧ x.acct i = r ∧ r.owner = pid ∧ r.lamports ≠ 0 ∧
      r.data.size = InsRecOff.size.toNat ∧ (InsReceiptView.readBytes r.data).magic = MAGIC_INS_RECPT := by
  obtain ⟨r, get, same, owned, funded⟩ := saw.account sat rfl
  have size := congrArg UInt64.toNat (sat.exactSize _ rfl)
  have tag := sat.tag _ _ rfl
  rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (small bounds saw i)] at size
  rw [same] at size tag
  exact ⟨r, get, same, owned, funded, size, tag⟩

/-! ### The three opcodes -/

theorem request_exit (live : InsLive c ms) (bounds : AgaveTxBounds c ms sg ix) (long : 0 < ix.size)
    (op : byteArrayRead ix 0 = 4) (ok : insCpiOkL c pid ms sg ix cpi linked = true) :
    Exit c (runInsCpiL c pid ms sg ix cpi linked) pid sg := by
  obtain ⟨c', ran, kept, rest⟩ := ran_of_ok bounds long (entry := requestEntry) (by
    rw [op]
    rfl) ok
  obtain ⟨_, x, a, b, saw, sat, read, _, wrote⟩ := RequestRun.did bounds ran
  obtain ⟨r, get, same, owned, funded, size, tag⟩ := receipt_seen bounds saw (sat _ (.tail _ (.head _)))
  have now := after_one wrote kept _ r get funded
  rw [ite_eq_left rfl] at now
  have signed : x.key 2 ∈ sg := saw.signed (sat _ (.tail _ (.tail _ (.head _)))) rfl
  change _ = some { r with data := afterWrites r (requestWords a c.slot b) } at now
  obtain ⟨seen, stay⟩ := request_after r size a c.slot b
  have named := read.owner
  have none_ := read.pending
  unfold RequestRun.receiptOf at named none_
  rw [same] at named none_
  refine ⟨x.key 1, r, _, ⟨get, now, owned, size, tag, named ▸ signed, rfl, stay, ?_, ?_, ?_⟩, .inl ⟨?_, ?_⟩⟩
  · rw [seen]
  · rw [seen]
  · refine .inr ⟨by rw [seen], ?_⟩
    rw [seen]
    simp only [InsReceiptView.earning, none_]
    exact Nat.sub_le_sub_left (Nat.zero_le _) _
  · rw [seen]
  · exact fun j other => rest live _ wrote j (by simpa using other)

theorem cancel_exit (live : InsLive c ms) (bounds : AgaveTxBounds c ms sg ix) (long : 0 < ix.size)
    (op : byteArrayRead ix 0 = 5) (ok : insCpiOkL c pid ms sg ix cpi linked = true) :
    Exit c (runInsCpiL c pid ms sg ix cpi linked) pid sg := by
  obtain ⟨c', ran, kept, rest⟩ := ran_of_ok bounds long (entry := cancelEntry) (by
    rw [op]
    rfl) ok
  obtain ⟨_, x, saw, sat, named, _, wrote⟩ := CancelRun.did bounds ran
  obtain ⟨r, get, same, owned, funded, size, tag⟩ := receipt_seen bounds saw (sat _ (.head _))
  have now := after_one wrote kept _ r get funded
  rw [ite_eq_left rfl] at now
  have signed : x.key 1 ∈ sg := saw.signed (sat _ (.tail _ (.head _))) rfl
  obtain ⟨seen, stay⟩ := cancel_after r size c.slot
  rw [same] at named
  change (InsReceiptView.readBytes r.data).owner = x.key 1 at named
  refine ⟨x.key 0, r, _, ⟨get, now, owned, size, tag, named ▸ signed, rfl, stay, ?_, ?_, ?_⟩, .inl ⟨?_, ?_⟩⟩
  · rw [seen]
  · rw [seen]
  · exact .inl (by rw [seen])
  · rw [seen]
  · exact fun j other => rest live _ wrote j (by simpa using other)

theorem forfeit_exit (live : InsLive c ms) (bounds : AgaveTxBounds c ms sg ix) (long : 0 < ix.size)
    (op : byteArrayRead ix 0 = 6) (ok : insCpiOkL c pid ms sg ix cpi linked = true) :
    Exit c (runInsCpiL c pid ms sg ix cpi linked) pid sg := by
  obtain ⟨c', ran, kept, rest⟩ := ran_of_ok bounds long (entry := forfeitEntry) (by
    rw [op]
    rfl) ok
  obtain ⟨_, x, a, total, saw, sat, read, plan, apart, wrote⟩ := ForfeitRun.did bounds ran
  obtain ⟨r, getR, sameR, owned, fundedR, size, tag⟩ := receipt_seen bounds saw (sat _ (.tail _ (.head _)))
  have pool := sat _ (.head _)
  obtain ⟨p, getP, samePool, ownedP, fundedP⟩ := saw.account pool rfl
  have sizeP := pool.minSize_le
  have tagP := pool.tag _ _ rfl
  rw [samePool] at sizeP tagP
  have nowP := after_two wrote apart kept _ p getP fundedP
  have nowR := after_two wrote apart kept _ r getR fundedR
  rw [ite_eq_left rfl] at nowP
  rw [ite_eq_right apart.symm, ite_eq_left rfl] at nowR
  change _ = some { p with data := afterWrites p (poolWords total) } at nowP
  change _ = some { r with data := afterWrites r receiptWords } at nowR
  have signed : x.key 2 ∈ sg := saw.signed (sat _ (.tail _ (.tail _ (.head _)))) rfl
  obtain ⟨_, _, sum⟩ := ForfeitRun.plan_iff.mp plan
  have inPool := read.pool
  have named := read.owner
  rw [read.value] at sum
  unfold ForfeitRun.receiptOf at inPool named sum
  unfold ForfeitRun.poolOf at sum
  rw [sameR] at inPool named sum
  rw [samePool] at sum
  obtain ⟨seenR, stayR⟩ := receipt_after r size
  obtain ⟨seenP, stayP⟩ := pool_after p sizeP total
  refine ⟨x.key 1, r, _, ⟨getR, nowR, owned, size, tag, named ▸ signed, rfl, stayR, ?_, ?_, ?_⟩, .inr ⟨p, _,
    ⟨inPool ▸ getP, inPool ▸ nowP, ownedP, sizeP, tagP, rfl, stayP, ?_, ?_⟩, ?_, ?_⟩⟩
  · exact (congrArg InsReceiptView.magic seenR :)
  · exact (congrArg InsReceiptView.pool seenR :)
  · refine .inr ⟨(congrArg InsReceiptView.startSlot seenR :), ?_⟩
    refine Nat.le_trans (Nat.le_of_eq (congrArg InsReceiptView.earning seenR :)) ?_
    simp [InsReceiptView.earning]
  · exact only_total seenP
  · exact (congrArg (fun v : InsPoolView => v.totalShares.toNat + (InsReceiptView.readBytes r.data).shares.toNat)
      seenP).trans sum
  · exact (congrArg InsReceiptView.shares seenR :)
  · intro j other notPool
    rw [inPool] at notPool
    exact rest live _ wrote j (by simpa using ⟨notPool, other⟩)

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
