import Percolator.Insurance.Proofs.RecordRun
import Percolator.Insurance.Proofs.RequestRun

/-!
# Percolator.Insurance.Proofs.RequestPromises

Op 4 `RequestWithdraw`: each promise of `Audit/InsuranceRequest.lean`, on the deployed dispatcher.
-/
set_option autoImplicit false

namespace Percolator.Insurance.Proofs.RequestPromises

open LeanSVM LeanSVM.Input LeanSVM.Verify LeanSVM.Verify.VerifiedHandler LeanSVM.Verify.HandlerContract
open LeanSVM.Verify.ConstructiveChainAuto
open Percolator Percolator.InsuranceModule Percolator.Insurance.Audit
open RequestRun RecordRun

variable {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {pid : Pubkey}
  {cpi : VerifyCpiHandler} {linked : List (List UInt8)}

/-- The four words that a request writes. -/
abbrev requestWords (a : RequestRead) (slot : UInt64) (b : RequestPlan) : Contract.Words :=
  [(InsRecOff.pendingWithdrawShares, a.amount), (InsRecOff.withdrawRequestSlot, slot),
    (InsRecOff.withdrawUnlockSlot, b.unlock), (InsRecOff.exitCapPayout, b.limit)]

/-- What a successful request saw, and the accounts after the transaction. -/
theorem done (bounds : AgaveTxBounds c ms sg ix) (long : 0 < ix.size) (op : byteArrayRead ix 0 = 4)
    (ok : insCpiOkL c pid ms sg ix cpi linked = true) :
    ms.length = 4 ∧ 9 ≤ ix.size ∧ ∃ x a b, Saw x c ms sg ix pid ∧ (∀ p ∈ request.specs, p.2.Sat x p.1) ∧
      ReadOk x a ∧ (requestPlan a c.slot).eval = .ok b ∧
      ∀ k r, c.accts k = some r → r.lamports ≠ 0 → (runInsCpiL c pid ms sg ix cpi linked).accts k =
        some (if k = x.key 1 then { r with data := afterWrites r (requestWords a c.slot b) } else r) := by
  obtain ⟨c', ran, kept⟩ := ran_of_ok bounds long (entry := requestEntry) (by
    rw [op]
    rfl) ok
  obtain ⟨four, nine, x, a, b, saw, sat, read, plan, wrote⟩ := did bounds ran
  exact ⟨four, nine, x, a, b, saw, sat, read, plan, after_one wrote kept⟩

theorem nothing_left_out : Request.NothingLeftOut :=
  fun _ _ _ _ _ _ _ bounds long op ok => ⟨(done bounds long op ok).1, (done bounds long op ok).2.1⟩

/-- The four writes, seen as fields of the receipt. -/
theorem read_after (r : ChainAcct) (size : r.data.size = 136) (a : RequestRead) (slot : UInt64) (b : RequestPlan) :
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

/-- The four accounts are the named ones. -/
theorem keys {d : Request} {x : Query.Inputs (Fin 4)} (saw : Saw x d.c d.metas d.sg d.ix d.pid) :
    x.key 0 = d.pool.key ∧ x.key 1 = d.receipt.key ∧ x.key 2 = d.owner.key ∧ x.key 3 = d.mkt.key := by
  have keys := saw.keys
  simp only [List.ofFn_succ] at keys
  have k0 := List.cons.inj keys
  have k1 := List.cons.inj k0.2
  have k2 := List.cons.inj k1.2
  have k3 := List.cons.inj k2.2
  exact ⟨k0.1.symm, k1.1.symm, k2.1.symm, k3.1.symm⟩

theorem size_of {n : Nat} {s : UInt64} (small : n < 2 ^ 64) (same : UInt64.ofNat n = s) : n = s.toNat := by
  rw [← same, UInt64.toNat_ofNat', Nat.mod_eq_of_lt small]

/-- What the plan reads and computes, in the words of `d`. -/
structure Planned (d : Request) (a : RequestRead) (b : RequestPlan) : Prop where
  positive : 0 < d.amount
  held : d.amount ≤ (d.receiptAt d.c).shares
  delay : 0 < d.pool0.delay
  pending : (d.receiptAt d.c).pending = 0
  amount : a.amount = d.amount
  unlock : b.unlock.toNat = d.c.slot.toNat + d.pool0.delay.toNat
  total : 0 < d.pool0.totalShares
  limit : b.limit.toNat = d.worth
  some_ : 0 < d.worth

/-- What `done` says about the named accounts of `d`. -/
theorem facts (d : Request) (ok : d.ok) : d.owner.key ∈ d.sg ∧ d.Bound ∧
    ∃ r a b, Planned d a b ∧ d.c.accts d.receipt.key = some r ∧ r.lamports ≠ 0 ∧
      d.after.accts d.receipt.key = some { r with data := afterWrites r (requestWords a d.c.slot b) } := by
  obtain ⟨_, _, x, a, b, saw, sat, read, plan, after⟩ := done d.bounds d.isRequest.1 d.isRequest.2 ok
  obtain ⟨k0, k1, k2, k3⟩ := keys saw
  have a0 : x.acct 0 = d.c.acctOrEmpty d.pool.key := k0 ▸ saw.acct 0
  have a1 : x.acct 1 = d.c.acctOrEmpty d.receipt.key := k1 ▸ saw.acct 1
  have a3 : x.acct 3 = d.c.acctOrEmpty d.mkt.key := k3 ▸ saw.acct 3
  have pool := sat _ (.head _)
  have receipt := sat _ (.tail _ (.head _))
  have owner := sat _ (.tail _ (.tail _ (.head _)))
  have mkt := sat _ (.tail _ (.tail _ (.tail _ (.head _))))
  obtain ⟨r, get, same, owned, funded⟩ := saw.account receipt rfl
  have now := after _ r get funded
  rw [ite_eq_left rfl, k1] at now
  have small : (x.acct 1).data.size < 2 ^ 64 := by
    rw [a1]
    have := d.bounds.2.1 d.receipt (.tail _ (.head _))
    omega
  obtain ⟨rPool, rOwner, market, core, id, delay, pending, positive, held, value⟩ := read
  have poolOwned : (x.acct 0).owner = x.pid := pool.owner
  have poolSize := pool.minSize_le
  have poolTag := pool.tag _ _ rfl
  have recOwned : (x.acct 1).owner = x.pid := receipt.owner
  have recSize := size_of small (receipt.exactSize _ rfl)
  have recTag := receipt.tag _ _ rfl
  have mktSize := mkt.minSize_le
  have mktTag := mkt.tag _ _ rfl
  dsimp only at poolSize poolTag recTag mktSize mktTag
  rw [saw.program] at poolOwned recOwned
  unfold receiptOf at rPool rOwner pending held
  unfold poolOf at market core id delay
  unfold marketOf at id
  rw [a0] at poolOwned poolSize poolTag market core id delay
  rw [a1] at recOwned recSize recTag rPool rOwner pending held
  rw [a3] at mktSize mktTag core id
  rw [k0] at rPool
  rw [k2] at rOwner
  rw [k3] at market
  rw [saw.data] at positive held
  have planned : Planned d a b := by
    obtain ⟨total, limit, some_, unlock⟩ := plan_iff.mp plan
    have money : moneyOf a = d.money := by
      rw [value]
      unfold moneyOf Request.money Request.pool0 Request.market poolOf marketOf
      rw [a0, a3]
    have amount : a.amount = d.amount := by
      rw [value, saw.data]
      rfl
    have totals : a.total = d.pool0.totalShares := by
      rw [value]
      unfold poolOf
      rw [a0]
      rfl
    have delays : a.delay = d.pool0.delay := by
      rw [value]
      unfold poolOf
      rw [a0]
      rfl
    have worth : b.limit.toNat = d.worth := by
      rw [limit, money, amount, totals]
      rfl
    exact ⟨positive, held, delay, pending, amount, delays ▸ unlock, UInt64.pos_iff_ne_zero.mpr (totals ▸ total),
      worth, worth ▸ UInt64.lt_iff_toNat_lt.mp some_⟩
  refine ⟨k2 ▸ saw.signed owner rfl, ⟨⟨recOwned, recSize, recTag, rPool, rOwner⟩,
    ⟨poolOwned, poolSize, poolTag, rfl, rfl, market, rfl⟩, ?_⟩, r, a, b, planned, k1 ▸ get, funded, now⟩
  unfold insMktMatchesPool
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
  exact ⟨⟨⟨core, mktSize⟩, mktTag⟩, id⟩

theorem only_the_owner : Request.OnlyTheOwner := fun d ok => ⟨(facts d ok).1, (facts d ok).2.1⟩

theorem one_request_at_a_time : Request.OneRequestAtATime := fun d ok => by
  obtain ⟨_, _, _, _, _, p, _⟩ := facts d ok
  exact ⟨p.positive, p.held, p.delay, p.pending⟩

theorem request_is_queued : Request.RequestIsQueued := fun d ok => by
  obtain ⟨_, bound, r, a, b, p, get, _, after⟩ := facts d ok
  have old : d.c.acctOrEmpty d.receipt.key = r := by simp [Chain.acctOrEmpty, get]
  have size : r.data.size = 136 := old ▸ bound.1.2.1
  have new : d.receiptAt d.after = { d.receiptAt d.c with
      pending := d.amount, requestSlot := d.c.slot, unlock := b.unlock, exitCap := b.limit } := by
    unfold Request.receiptAt
    rw [old, show d.after.acctOrEmpty d.receipt.key =
      { r with data := afterWrites r (requestWords a d.c.slot b) } by simp only [Chain.acctOrEmpty, after]]
    exact p.amount ▸ (read_after r size a d.c.slot b).1
  dsimp only
  rw [new]
  exact ⟨rfl, p.unlock, p.total, p.limit, p.some_⟩

theorem receipt_stays : Request.ReceiptStays := fun d ok => by
  obtain ⟨_, bound, r, a, b, _, get, funded, after⟩ := facts d ok
  have old : d.c.acctOrEmpty d.receipt.key = r := by simp [Chain.acctOrEmpty, get]
  have size : r.data.size = 136 := old ▸ bound.1.2.1
  dsimp only
  rw [old, show d.after.acctOrEmpty d.receipt.key =
    { r with data := afterWrites r (requestWords a d.c.slot b) } by simp only [Chain.acctOrEmpty, after]]
  exact ⟨rfl, (read_after r size a d.c.slot b).2, funded⟩

theorem nothing_else_changes : Request.NothingElseChanges := fun d k ok other => by
  obtain ⟨_, ran, rest⟩ := every_other_address d.bounds d.isRequest.1 (entry := requestEntry) (by
    rw [d.isRequest.2]
    rfl) ok
  obtain ⟨_, _, x, a, b, saw, _, _, _, wrote⟩ := did d.bounds ran
  exact rest _ wrote k (by simpa using (keys saw).2.1 ▸ other)

/-! ### The owner can request -/

theorem owner_can_request : Request.OwnerCanRequest := fun d nine signed bound different writable poolFunded
    recFunded positive held delay pending total worth fits unlock => by
  obtain ⟨⟨rOwned, rSize, rTag, rPool, rOwner⟩, ⟨pOwned, pSize, pTag, _, _, market, _⟩, matched⟩ := bound
  unfold insMktMatchesPool at matched
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at matched
  obtain ⟨⟨⟨core, mSize⟩, mTag⟩, id⟩ := matched
  have four : 4 ≤ d.metas.length := Nat.le_refl 4
  have N : ((d.metas.take 4).map TxAccMeta.key).Nodup := by simpa [Request.metas] using different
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
  have sat : ∀ p ∈ request.specs, p.2.Sat x p.1 := by
    intro p member
    simp only [request, List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl | rfl
    · exact {
        writable := nofun
        signer := nofun
        owner := pOwned
        minSize := fun _ => big d.pool (.head _) _ pSize
        magic := nofun
        tag := fun _ _ same => by
          cases same
          exact pTag
        lamports := fun _ => poolFunded }
    · exact {
        writable := fun _ => writable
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
    · exact {
        writable := nofun
        signer := nofun
        owner := trivial
        minSize := fun _ => big d.mkt (.tail _ (.tail _ (.tail _ (.head _)))) _ mSize
        magic := nofun
        tag := fun _ _ same => by
          cases same
          exact mTag
        lamports := nofun }
  let a : RequestRead := { amount := d.amount, delay := d.pool0.delay, kind := d.pool0.kind
                           total := d.pool0.totalShares, insurance := d.market.insurance
                           lent := d.market.insFronted, buffer := d.market.buffer }
  let b : RequestPlan := { limit := UInt64.ofNat d.worth
                           unlock := UInt64.ofNat (d.c.slot.toNat + d.pool0.delay.toNat) }
  have read : request.read.eval x = .ok a :=
    read_iff.mpr ⟨rPool, rOwner, market, core, id, delay, pending, positive, held, rfl⟩
  have limit : b.limit.toNat = d.worth := UInt64.toNat_ofNat_of_lt' fits
  have plan : (request.compute a d.c.slot).eval = .ok b :=
    plan_iff.mpr ⟨UInt64.pos_iff_ne_zero.mp total, limit, UInt64.lt_iff_toNat_lt.mpr (limit ▸ worth),
      UInt64.toNat_ofNat_of_lt' unlock⟩
  obtain ⟨w, clock, _⟩ := DepositRun.clocked d.bounds d.pid d.cpi d.linked
  have eval : request.toUpdateEv.eval x d.c.slot =
      .ok ((request.fields a d.c.slot b).words, request.event a d.c.slot b) :=
    (request.toUpdateEv.eval_ok_iff ..).mpr
      ⟨nine, a, (guardedRead_eval_ok_iff ..).mpr ⟨sat, nofun, read⟩, b, plan, rfl, rfl⟩
  have run := request.toUpdateEv.performs request_bounded (x := x) (p := Query.slotCursor s idx) (s := st)
    s.ixSlice_len_toNat (fun h => Query.decodeSlots s idx full (Query.Update.memStackOr_of_mem_eq rfl) h) clock
  rw [eval] at run
  have entry : requestEntry ACC_MEM_LO st =
      request.toUpdateEv.run LeanSVM.getClockSlot (Query.slotCursor s idx) st := by
    rw [requestEntry_eq, CheckedDispatch.exactly_run (pid := d.pid) d.bounds (by exact rfl),
      ite_eq_right (show ¬ [d.pool, d.receipt, d.owner, d.mkt].length < 4 from Nat.lt_irrefl 4),
      ite_eq_right (show ¬ 4 < [d.pool, d.receipt, d.owner, d.mkt].length from Nat.lt_irrefl 4)]
    exact CheckedDispatch.bind_ok (parsePrefixStrict_valid_mem 4 PErr.aliasedAccounts s four full
      (by exact rfl))
  change Contract.succeeded (dispatch ACC_MEM_LO st) = true
  rw [dispatch_eq (pid := d.pid) d.bounds (by exact rfl) d.isRequest.1, d.isRequest.2,
    show entryOf 4 = requestEntry from rfl, entry,
    run.trans (DslPostStage.wordStores_eq ..)]
  rfl

end Percolator.Insurance.Proofs.RequestPromises
