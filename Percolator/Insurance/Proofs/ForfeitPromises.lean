import Percolator.Insurance.Proofs.RecordRun
import Percolator.Insurance.Proofs.ForfeitRun
import Percolator.Insurance.Proofs.RequestPromises

/-!
# Percolator.Insurance.Proofs.ForfeitPromises

Op 6 `Forfeit`: each promise of `Audit/InsuranceForfeit.lean`, on the deployed dispatcher.
-/
set_option autoImplicit false

namespace Percolator.Insurance.Proofs.ForfeitPromises

open LeanSVM LeanSVM.Input LeanSVM.Verify LeanSVM.Verify.VerifiedHandler LeanSVM.Verify.HandlerContract
open LeanSVM.Verify.ConstructiveChainAuto
open Percolator Percolator.InsuranceModule Percolator.Insurance.Audit
open ForfeitRun RecordRun

variable {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {pid : Pubkey}
  {cpi : VerifyCpiHandler} {linked : List (List UInt8)}

abbrev poolWords (total : UInt64) : Contract.Words := [(InsPoolOff.totalShares, total)]

/-- The six words that empty the receipt. -/
abbrev receiptWords : Contract.Words :=
  [(InsRecOff.shares, 0), (InsRecOff.minShares, 0), (InsRecOff.pendingWithdrawShares, 0),
    (InsRecOff.withdrawRequestSlot, 0), (InsRecOff.withdrawUnlockSlot, 0), (InsRecOff.exitCapPayout, 0)]

/-- What a successful Forfeit saw, and the accounts after the transaction. -/
theorem done (bounds : AgaveTxBounds c ms sg ix) (long : 0 < ix.size) (op : byteArrayRead ix 0 = 6)
    (ok : insCpiOkL c pid ms sg ix cpi linked = true) :
    ms.length = 4 ∧ ∃ x a total, Saw x c ms sg ix pid ∧ (∀ p ∈ forfeit.specs, p.2.Sat x p.1) ∧
      ReadOk x a ∧ (forfeitPlan a c.slot).eval = .ok total ∧ x.key 0 ≠ x.key 1 ∧
      ∀ k r, c.accts k = some r → r.lamports ≠ 0 → (runInsCpiL c pid ms sg ix cpi linked).accts k =
        some (if k = x.key 0 then { r with data := afterWrites r (poolWords total) } else
          if k = x.key 1 then { r with data := afterWrites r receiptWords } else r) := by
  obtain ⟨c', ran, kept⟩ := ran_of_ok bounds long (entry := forfeitEntry) (by
    rw [op]
    rfl) ok
  obtain ⟨four, x, a, total, saw, sat, read, plan, apart, wrote⟩ := did bounds ran
  exact ⟨four, x, a, total, saw, sat, read, plan, apart, after_two wrote apart kept⟩

theorem nothing_left_out : Forfeit.NothingLeftOut :=
  fun _ _ _ _ _ _ _ bounds long op ok => (done bounds long op ok).1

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

/-- The four accounts are the named ones. -/
theorem keys {d : Forfeit} {x : Query.Inputs (Fin 4)} (saw : Saw x d.c d.metas d.sg d.ix d.pid) :
    x.key 0 = d.pool.key ∧ x.key 1 = d.receipt.key ∧ x.key 2 = d.owner.key ∧ x.key 3 = d.mkt.key := by
  have keys := saw.keys
  simp only [List.ofFn_succ] at keys
  have k0 := List.cons.inj keys
  have k1 := List.cons.inj k0.2
  have k2 := List.cons.inj k1.2
  have k3 := List.cons.inj k2.2
  exact ⟨k0.1.symm, k1.1.symm, k2.1.symm, k3.1.symm⟩

/-- The money that the handler reads is the money of the text. -/
theorem money_is (d : Forfeit) {x : Query.Inputs (Fin 4)} (a0 : x.acct 0 = d.c.acctOrEmpty d.pool.key)
    (a3 : x.acct 3 = d.c.acctOrEmpty d.mkt.key) : moneyOf x = insPoolNav d.c d.pool.key d.mkt.key := by
  have small : (d.c.acctOrEmpty d.mkt.key).data.size < 2 ^ 64 := by
    have := d.bounds.2.1 d.mkt (.tail _ (.tail _ (.tail _ (.head _))))
    omega
  have alive : Alive x ↔ insMktMatchesPool d.c d.pool.key d.mkt.key = true := by
    unfold Alive insMktMatchesPool poolOf marketOf
    rw [a0, a3]
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, and_assoc]
    rw [UInt64.le_iff_toNat_le, UInt64.toNat_ofNat', Nat.mod_eq_of_lt small]
  unfold moneyOf insPoolNav
  by_cases there : Alive x
  · rw [ite_eq_left there, ite_eq_left (alive.mp there)]
    unfold poolOf marketOf
    rw [a0, a3]
  · rw [ite_eq_right there, ite_eq_right fun h => there (alive.mpr h)]

/-- What `done` says about the named accounts of `d`. -/
theorem facts (d : Forfeit) (ok : d.ok) : d.owner.key ∈ d.sg ∧ d.Bound ∧ 0 < (d.receiptAt d.c).shares ∧ d.worth = 0 ∧
    d.pool.key ≠ d.receipt.key ∧ ∃ p r total, d.c.accts d.pool.key = some p ∧ p.lamports ≠ 0 ∧
      d.c.accts d.receipt.key = some r ∧ r.lamports ≠ 0 ∧
      total.toNat + (d.receiptAt d.c).shares.toNat = (d.poolAt d.c).totalShares.toNat ∧
      d.after.accts d.pool.key = some { p with data := afterWrites p (poolWords total) } ∧
      d.after.accts d.receipt.key = some { r with data := afterWrites r receiptWords } := by
  obtain ⟨_, x, a, total, saw, sat, read, plan, apart, after⟩ := done d.bounds d.isForfeit.1 d.isForfeit.2 ok
  obtain ⟨k0, k1, k2, k3⟩ := keys saw
  have a0 : x.acct 0 = d.c.acctOrEmpty d.pool.key := k0 ▸ saw.acct 0
  have a1 : x.acct 1 = d.c.acctOrEmpty d.receipt.key := k1 ▸ saw.acct 1
  have a3 : x.acct 3 = d.c.acctOrEmpty d.mkt.key := k3 ▸ saw.acct 3
  have pool := sat _ (.head _)
  have receipt := sat _ (.tail _ (.head _))
  have owner := sat _ (.tail _ (.tail _ (.head _)))
  obtain ⟨p, getP, _, _, fundedP⟩ := saw.account pool rfl
  obtain ⟨r, getR, _, _, fundedR⟩ := saw.account receipt rfl
  have nowP := after _ p getP fundedP
  have nowR := after _ r getR fundedR
  rw [ite_eq_left rfl, k0] at nowP
  rw [ite_eq_right apart.symm, ite_eq_left rfl, k1] at nowR
  have small : (x.acct 1).data.size < 2 ^ 64 := by
    rw [a1]
    have := d.bounds.2.1 d.receipt (.tail _ (.head _))
    omega
  obtain ⟨rPool, rOwner, market, positive, _, value⟩ := read
  have poolOwned : (x.acct 0).owner = x.pid := pool.owner
  have poolSize := pool.minSize_le
  have poolTag := pool.tag _ _ rfl
  have recOwned : (x.acct 1).owner = x.pid := receipt.owner
  have recSize : (x.acct 1).data.size = InsRecOff.size.toNat := by
    rw [← receipt.exactSize InsRecOff.size rfl, UInt64.toNat_ofNat', Nat.mod_eq_of_lt small]
  have recTag := receipt.tag _ _ rfl
  dsimp only at poolSize poolTag recTag
  rw [saw.program] at poolOwned recOwned
  obtain ⟨_, worth, sum⟩ := plan_iff.mp plan
  rw [value] at worth sum
  dsimp only at worth sum
  rw [money_is d a0 a3] at worth
  unfold receiptOf at rPool rOwner positive worth sum
  unfold poolOf at market worth sum
  rw [a0] at poolOwned poolSize poolTag market worth sum
  rw [a1] at recOwned recSize recTag rPool rOwner positive worth sum
  rw [k0] at rPool
  rw [k2] at rOwner
  rw [k3] at market
  exact ⟨k2 ▸ saw.signed owner rfl, ⟨⟨recOwned, recSize, recTag, rPool, rOwner⟩,
    ⟨poolOwned, poolSize, poolTag, rfl, rfl, market, rfl⟩⟩, positive, worth, k0 ▸ k1 ▸ apart,
    p, r, total, k0 ▸ getP, fundedP, k1 ▸ getR, fundedR, sum, nowP, nowR⟩

theorem only_the_owner : Forfeit.OnlyTheOwner := fun d ok => ⟨(facts d ok).1, (facts d ok).2.1⟩

theorem only_worthless : Forfeit.OnlyWorthless := fun d ok => ⟨(facts d ok).2.2.1, (facts d ok).2.2.2.1⟩

/-- The pool and the receipt before and after, as accounts. -/
theorem accounts (d : Forfeit) (ok : d.ok) : ∃ p r total, p.lamports ≠ 0 ∧ r.lamports ≠ 0 ∧
    168 ≤ p.data.size ∧ r.data.size = 136 ∧
    total.toNat + (d.receiptAt d.c).shares.toNat = (d.poolAt d.c).totalShares.toNat ∧
    d.c.acctOrEmpty d.pool.key = p ∧ d.c.acctOrEmpty d.receipt.key = r ∧
    d.after.acctOrEmpty d.pool.key = { p with data := afterWrites p (poolWords total) } ∧
    d.after.acctOrEmpty d.receipt.key = { r with data := afterWrites r receiptWords } := by
  obtain ⟨_, ⟨rb, pb⟩, _, _, _, p, r, total, getP, fundedP, getR, fundedR, sum, nowP, nowR⟩ := facts d ok
  have oldP : d.c.acctOrEmpty d.pool.key = p := by simp [Chain.acctOrEmpty, getP]
  have oldR : d.c.acctOrEmpty d.receipt.key = r := by simp [Chain.acctOrEmpty, getR]
  exact ⟨p, r, total, fundedP, fundedR, oldP ▸ pb.2.1, oldR ▸ rb.2.1, sum, oldP, oldR,
    by simp only [Chain.acctOrEmpty, nowP], by simp only [Chain.acctOrEmpty, nowR]⟩

theorem receipt_is_empty : Forfeit.ReceiptIsEmpty := fun d ok => by
  obtain ⟨p, r, total, _, _, _, size, _, _, oldR, _, newR⟩ := accounts d ok
  unfold Forfeit.receiptAt
  rw [oldR, newR]
  exact (receipt_after r size).1

theorem pool_has_fewer : Forfeit.PoolHasFewer := fun d ok => by
  obtain ⟨p, r, total, _, _, size, _, sum, oldP, _, newP, _⟩ := accounts d ok
  have new : d.poolAt d.after = { d.poolAt d.c with totalShares := total } := by
    unfold Forfeit.poolAt
    rw [oldP, newP]
    exact (pool_after p size total).1
  dsimp only
  rw [new]
  exact ⟨rfl, sum⟩

theorem accounts_stay : Forfeit.AccountsStay := fun d ok a member => by
  obtain ⟨p, r, total, fundedP, fundedR, sizeP, sizeR, _, oldP, oldR, newP, newR⟩ := accounts d ok
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  dsimp only
  rcases member with rfl | rfl
  · rw [oldP, newP]
    exact ⟨rfl, (pool_after p sizeP total).2, fundedP⟩
  · rw [oldR, newR]
    exact ⟨rfl, (receipt_after r sizeR).2, fundedR⟩

theorem nothing_else_changes : Forfeit.NothingElseChanges := fun d k ok notPool notReceipt => by
  obtain ⟨_, ran, rest⟩ := every_other_address d.bounds d.isForfeit.1 (entry := forfeitEntry) (by
    rw [d.isForfeit.2]
    rfl) ok
  obtain ⟨_, x, _, _, saw, _, _, _, _, wrote⟩ := did d.bounds ran
  exact rest _ wrote k (by simpa using ⟨(keys saw).1 ▸ notPool, (keys saw).2.1 ▸ notReceipt⟩)

/-! ### The owner can forfeit -/

theorem owner_can_forfeit : Forfeit.OwnerCanForfeit := fun d signed bound different both positive held worth => by
  obtain ⟨⟨rOwned, rSize, rTag, rPool, rOwner⟩, ⟨pOwned, pSize, pTag, _, _, market, _⟩⟩ := bound
  obtain ⟨poolWritable, poolFunded⟩ := both _ (.head _)
  obtain ⟨recWritable, recFunded⟩ := both _ (.tail _ (.head _))
  have four : 4 ≤ d.metas.length := Nat.le_refl 4
  have N : ((d.metas.take 4).map TxAccMeta.key).Nodup := by simpa [Forfeit.metas] using different
  let s := DepositRun.slots d.bounds d.pid
  let idx := prefixIndex 4 four
  have full (j : Fin 4) : s.nonDup (idx j) = true :=
    (⟨d.bounds, N⟩ : StrictInput.Prefix 4 d.c d.metas d.sg d.ix d.pid).full _ j.isLt
  let x := Query.inputs d.c d.metas d.sg d.ix d.pid idx
  let st := DepositRun.start d.c d.metas d.sg d.ix d.pid d.cpi d.linked
  have big (m : TxAccMeta) (member : m ∈ d.metas) (n : UInt64)
      (le : n.toNat ≤ (d.c.acctOrEmpty m.key).data.size) :
      n ≤ UInt64.ofNat (d.c.acctOrEmpty m.key).data.size := by
    have := d.bounds.2.1 m member
    rw [UInt64.le_iff_toNat_le, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
    exact le
  have sat : ∀ p ∈ forfeit.specs, p.2.Sat x p.1 := by
    intro p member
    simp only [forfeit, DslMultiWrite.VerifiedHandlerNEv.mk2, List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl
    · exact {
        writable := fun _ => poolWritable
        signer := nofun
        owner := pOwned
        minSize := fun _ => big d.pool (.head _) _ pSize
        magic := nofun
        tag := fun _ _ same => by
          cases same
          exact pTag
        lamports := fun _ => poolFunded }
    · exact {
        writable := fun _ => recWritable
        signer := nofun
        owner := rOwned
        minSize := fun _ => big d.receipt (.tail _ (.head _)) _ (Nat.le_of_eq rSize.symm)
        magic := nofun
        tag := fun _ _ same => by
          cases same
          exact rTag
        lamports := fun _ => recFunded
        exactSize := fun _ same => by
          cases same
          change UInt64.ofNat (d.c.acctOrEmpty d.receipt.key).data.size = _
          rw [rSize]
          rfl }
    · exact {
        writable := nofun
        signer := fun _ => decide_eq_true signed
        owner := trivial
        minSize := fun h => absurd h (by decide)
        magic := nofun
        tag := nofun
        lamports := nofun }
  have apart : ∀ q ∈ forfeit.distinct, x.key q.1 ≠ x.key q.2 := by
    intro q member
    simp only [forfeit, DslMultiWrite.VerifiedHandlerNEv.mk2, List.mem_cons, List.not_mem_nil, or_false] at member
    subst member
    intro same
    simp only [Forfeit.metas, List.map_cons, List.nodup_cons] at different
    exact different.1 (List.mem_cons.mpr (.inl same))
  let a : ForfeitRead := { shares := (d.receiptAt d.c).shares, total := (d.poolAt d.c).totalShares, money := moneyOf x }
  let total := (d.poolAt d.c).totalShares - (d.receiptAt d.c).shares
  have heldNat := UInt64.le_iff_toNat_le.mp held
  have positiveNat := UInt64.lt_iff_toNat_lt.mp positive
  have read : forfeit.read.eval x = .ok a := read_iff.mpr ⟨rPool, rOwner, market, positive, held, rfl⟩
  have plan : (forfeit.compute a d.c.slot).eval = .ok total := by
    refine (plan_iff (slot := d.c.slot)).mpr ⟨fun none => ?_, ?_, ?_⟩
    · have none := congrArg UInt64.toNat none
      change (d.poolAt d.c).totalShares.toNat = 0 at none
      omega
    · change _ * (moneyOf x).toNat / _ = 0
      rw [money_is d (x := x) rfl rfl]
      exact worth
    · change ((d.poolAt d.c).totalShares - (d.receiptAt d.c).shares).toNat + _ = _
      rw [u64_sub_toNat_noWrap heldNat]
      exact Nat.sub_add_cancel heldNat
  obtain ⟨w, clock, _⟩ := DepositRun.clocked d.bounds d.pid d.cpi d.linked
  have eval : forfeit.toUpdateNEv.eval x d.c.slot =
      .ok (fun i => (forfeit.fields i a d.c.slot total).words, forfeit.event a d.c.slot total) :=
    (forfeit.toUpdateNEv.eval_ok_iff ..).mpr
      ⟨d.isForfeit.1, a, (guardedRead_eval_ok_iff ..).mpr ⟨sat, apart, read⟩, total, plan, rfl, rfl⟩
  have run := forfeit.toUpdateNEv.performs forfeit_bounded (x := x) (p := Query.slotCursor s idx) (s := st)
    s.ixSlice_len_toNat (fun h => Query.decodeSlots s idx full (Query.Update.memStackOr_of_mem_eq rfl) h) clock
  rw [eval] at run
  have entry : forfeitEntry ACC_MEM_LO st =
      forfeit.toUpdateNEv.run LeanSVM.getClockSlot (Query.slotCursor s idx) st := by
    rw [forfeitEntry_eq, CheckedDispatch.exactly_run (pid := d.pid) d.bounds (by exact rfl),
      ite_eq_right (show ¬ [d.pool, d.receipt, d.owner, d.mkt].length < 4 from Nat.lt_irrefl 4),
      ite_eq_right (show ¬ 4 < [d.pool, d.receipt, d.owner, d.mkt].length from Nat.lt_irrefl 4)]
    exact CheckedDispatch.bind_ok (parsePrefixStrict_valid_mem 4 PErr.aliasedAccounts s four full
      (by exact rfl))
  change Contract.succeeded (dispatch ACC_MEM_LO st) = true
  rw [dispatch_eq (pid := d.pid) d.bounds (by exact rfl) d.isForfeit.1, d.isForfeit.2,
    show entryOf 6 = forfeitEntry from rfl, entry,
    run.trans (DslPostStage.wordStoresN_eq ..)]
  rfl

/-! ### Request or forfeit -/

/-- Both opcodes count the same money when the market is there. -/
theorem nav_is (d : Request) (there : insMktMatchesPool d.c d.pool.key d.mkt.key = true) :
    (insPoolNav d.c d.pool.key d.mkt.key).toNat = d.money := by
  unfold insPoolNav Request.money
  rw [ite_eq_left there]
  change (if (d.pool0.kind == 0) = true then InsuranceModule.satAdd64 d.market.insurance d.market.insFronted else
    d.market.buffer).toNat = _
  by_cases kind : d.pool0.kind = 0
  · rw [ite_eq_left kind, ite_eq_left (beq_iff_eq.mpr kind), sat_eq]
    split
    · next fit =>
      rw [UInt64.toNat_add, Nat.mod_eq_of_lt fit]
      omega
    · next big =>
      change 2 ^ 64 - 1 = _
      omega
  · rw [ite_eq_right kind, ite_eq_right (mt beq_iff_eq.mp kind)]

theorem request_or_forfeit : Forfeit.RequestOrForfeit := fun f r same signedF signedR bound different both writable
    nine all positive held idle delay slot => by
  obtain ⟨c, pid, sgF, ixF, cpiF, linkedF, pool, receipt, owner, mkt, boundsF, isF⟩ := f
  obtain ⟨c', pid', sgR, ixR, cpiR, linkedR, pool', receipt', owner', mkt', boundsR, isR⟩ := r
  simp only [Forfeit.SameAs, Prod.mk.injEq] at same
  obtain ⟨rfl, rfl, kPool, kReceipt, kOwner, kMkt⟩ := same
  let f : Forfeit := ⟨c', pid', sgF, ixF, cpiF, linkedF, pool, receipt, owner, mkt, boundsF, isF⟩
  let r : Request := ⟨c', pid', sgR, ixR, cpiR, linkedR, pool', receipt', owner', mkt', boundsR, isR⟩
  have poolSame : r.pool0 = f.poolAt f.c := congrArg (fun k => InsPoolView.readBytes (c'.acctOrEmpty k).data) kPool
  have recSame : r.receiptAt r.c = f.receiptAt f.c :=
    congrArg (fun k => InsReceiptView.readBytes (c'.acctOrEmpty k).data) kReceipt
  have worth (there : insMktMatchesPool c' pool.key mkt.key = true) : r.worth = f.worth := by
    have nav := nav_is r (by
      change insMktMatchesPool c' pool'.key mkt'.key = true
      rw [kPool, kMkt]
      exact there)
    unfold Request.worth Forfeit.worth
    rw [all, poolSame, ← nav]
    change _ * (insPoolNav c' pool'.key mkt'.key).toNat / _ = _
    rw [kPool, kMkt]
  constructor
  · intro ok not
    have there := (RequestPromises.facts r ok).2.1.2.2
    change insMktMatchesPool c' pool'.key mkt'.key = true at there
    rw [kPool, kMkt] at there
    have some_ := (RequestPromises.request_is_queued r ok).2.2.2.2
    rw [worth there] at some_
    exact absurd (facts f not).2.2.2.1 (Nat.ne_of_gt some_)
  · intro no
    have some_ : f.worth ≠ 0 := fun zero =>
      no (owner_can_forfeit f signedF bound different both positive held zero)
    have there : insMktMatchesPool c' pool.key mkt.key = true := by
      by_cases there : insMktMatchesPool c' pool.key mkt.key = true
      · exact there
      · refine absurd ?_ some_
        unfold Forfeit.worth insPoolNav
        rw [ite_eq_right there]
        simp
    have heldNat := UInt64.le_iff_toNat_le.mp held
    have positiveNat := UInt64.lt_iff_toNat_lt.mp positive
    have small : f.worth < 2 ^ 64 := by
      refine Nat.lt_of_le_of_lt ?_ (insPoolNav c' pool.key mkt.key).toNat_lt
      refine Nat.div_le_of_le_mul ?_
      exact Nat.mul_le_mul_right _ heldNat
    refine RequestPromises.owner_can_request r nine signedR ?_ ?_ writable ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · refine ⟨?_, ?_, ?_⟩
      · change RecBound c' pid' receipt'.key pool'.key owner'.key
        rw [kReceipt, kPool, kOwner]
        exact bound.1
      · rw [poolSame]
        change PoolBound c' pid' pool'.key _ _ mkt'.key _
        rw [kPool, kMkt]
        exact bound.2
      · change insMktMatchesPool c' pool'.key mkt'.key = true
        rw [kPool, kMkt]
        exact there
    · change [pool'.key, receipt'.key, owner'.key, mkt'.key].Nodup
      rw [kPool, kReceipt, kOwner, kMkt]
      exact different
    · change (c'.acctOrEmpty pool'.key).lamports ≠ 0
      rw [kPool]
      exact (both _ (.head _)).2
    · change (c'.acctOrEmpty receipt'.key).lamports ≠ 0
      rw [kReceipt]
      exact (both _ (.tail _ (.head _))).2
    · rw [all]
      exact positive
    · rw [all, recSame]
      exact UInt64.le_refl _
    · rw [poolSame]
      exact delay
    · rw [recSame]
      exact idle
    · rw [poolSame]
      exact UInt64.lt_iff_toNat_lt.mpr (Nat.lt_of_lt_of_le positiveNat heldNat)
    · rw [worth there]
      exact Nat.pos_of_ne_zero some_
    · rw [worth there]
      exact small
    · rw [poolSame]
      exact slot

end Percolator.Insurance.Proofs.ForfeitPromises
