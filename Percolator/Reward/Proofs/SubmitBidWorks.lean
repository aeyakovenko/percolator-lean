import LeanSVM.Verify.DslAuto
import LeanSVM.Verify.TransactionHandlerCall
import LeanSVM.Verify.TransferWrapped
import LeanSVM.Verify.PromiseHandler
import Percolator.Reward.Proofs.SubmitBidChecks
import Percolator.Reward.Proofs.SubmitBidRun

/-!
# Percolator.Reward.Proofs.SubmitBidWorks

Op 2 `SubmitBid`: a bidder who is ready is never refused.
-/
set_option autoImplicit false

namespace Percolator.Reward.Proofs.SubmitBid

open LeanSVM LeanSVM.Verify LeanSVM.Verify.VerifiedHandler LeanSVM.Verify.VerifiedCpiHandler
open LeanSVM.Verify.HandlerContract LeanSVM.Verify.ConstructiveChainAuto
open scoped LeanSVM.Verify LeanSVM.Verify.Query
open Percolator Percolator.Reward Percolator.Reward.Handlers Percolator.Reward
open Percolator.Reward.Audit.SubmitBid

/-- What the checks read from an allowed call. -/
def readOf (d : Call) : BidRead :=
  { amount := byteArrayReadU64 d.ix 1
    unused := byteArrayReadU32 d.receipt.old.data 0 == 0
    head := byteArrayReadU64 d.receipt.old.data 0
    counted := d.receipt.before.amount
    total := d.epoch.before.totalBids
    virtBids := d.epoch.before.virtBids
    endSlot := d.epoch.before.endSlot
    epochId := d.epoch.before.epochId
    configKey := d.config.key, epochKey := d.epoch.key, bidderKey := d.bidder.key }

theorem read_ok {d : Call} (A : d.Allowed) {x : Query.Inputs (Fin 7)} (saw : Saw x d.c d.metas d.sg d.ix d.pid)
    (named : Keys d x) : bidRead.eval x = .ok (readOf d) := by
  have cfg : (x.acct Bid.config).data = d.config.old.data := by
    rw [saw.acct, named.config]
    rfl
  have epoch : (x.acct Bid.epoch).data = d.epoch.old.data := by
    rw [saw.acct, named.epoch]
    rfl
  have receipt : (x.acct Bid.receipt).data = d.receipt.old.data := by
    rw [saw.acct, named.receipt]
    rfl
  have quote : 0 < byteArrayReadU64 d.config.old.data Rec.Reward.activeQuoteOff.toNat :=
    UInt64.lt_iff_toNat_lt.mpr A.config.2.1
  have current : d.epoch.key = byteArrayReadPubkey d.config.old.data Rec.Reward.activeEpochAccOff.toNat :=
    A.config.2.2.symm
  have parent : byteArrayReadPubkey d.epoch.old.data Rec.Epoch.cfgOff.toNat = d.config.key := A.epoch.2.1
  have unsettled : byteArrayRead d.epoch.old.data Rec.Epoch.settledOff.toNat = 0 := A.epoch.2.2.1
  have escrow : d.escrow.key = byteArrayReadPubkey d.config.old.data Rec.Reward.targetEscrowOff.toNat := A.accounts.1
  have spl : d.token.key = splTokenProgId := A.accounts.2
  have positive : 0 < byteArrayReadU64 d.ix 1 := UInt64.lt_iff_toNat_lt.mpr A.data.2
  unfold bidRead
  svm_query_ok [LeanSVM.Verify.DslPubkeyQuery.readKey, LeanSVM.Verify.DslPubkeyQuery.pubkeyField]
  simp only [saw.data, cfg, epoch, receipt, named.config, named.epoch, named.bidder, named.escrow,
    named.token, branch_eval, UInt64.toNat_zero]
  refine ⟨quote, decide_eq_true current, decide_eq_true parent, unsettled, decide_eq_true escrow,
    (LeanSVM.Verify.DslArith.pubkeyEq4_eq_true_iff _ _).mpr spl, positive, ?_, rfl⟩
  by_cases blank : byteArrayReadU32 d.receipt.old.data 0 = 0
  · rw [show (byteArrayReadU32 d.receipt.old.data 0 == 0) = true from beq_iff_eq.mpr blank, ite_eq_left rfl]
    have signs : x.signer Bid.receipt = true := by
      rw [saw.signer, named.receipt]
      rcases A.receipt with ⟨_, signed⟩ | ⟨record, _⟩
      · exact decide_eq_true signed
      · exact absurd (record.2.2.2.symm.trans blank) (by decide)
    change (if x.signer Bid.receipt = true then Except.ok () else _) = Except.ok ()
    exact ite_eq_left signs
  · rw [show (byteArrayReadU32 d.receipt.old.data 0 == 0) = false from beq_eq_false_iff_ne.mpr blank,
      ite_eq_right Bool.false_ne_true]
    rcases A.receipt with ⟨record, _⟩ | ⟨record, cfg_, epochAcc, bidder, id⟩
    · exact absurd record.2.2.2 blank
    svm_query_ok [LeanSVM.Verify.DslPubkeyQuery.readKey, LeanSVM.Verify.DslPubkeyQuery.pubkeyField]
    simp only [receipt, epoch, named.config, named.epoch, named.bidder]
    exact ⟨record.2.2.2, decide_eq_true cfg_, decide_eq_true epochAcc, decide_eq_true bidder, id⟩

/-- The three additions of an allowed bid do not overflow. -/
theorem count_ok {d : Call} (A : d.Allowed) : ∃ b, (bidCount (readOf d) d.c.slot).eval = .ok b := by
  have sent : (byteArrayReadU64 d.ix 1).toNat = d.amount := rfl
  obtain ⟨room, mine⟩ := A.room
  have old : (if (readOf d).unused then (0 : UInt64) else (readOf d).counted).toNat = d.bidSoFar := by
    unfold Call.bidSoFar Call.blank readOf
    by_cases blank : byteArrayReadU32 d.receipt.old.data 0 = 0
    · simp only [blank, beq_self_eq_true, ↓reduceIte, UInt64.toNat_zero]
    · simp only [beq_eq_false_iff_ne.mpr blank, blank, Bool.false_eq_true, ↓reduceIte]
  have total : (readOf d).total.toNat + (readOf d).amount.toNat < 2 ^ 64 := by
    change d.epoch.before.totalBids.toNat + (byteArrayReadU64 d.ix 1).toNat < 2 ^ 64
    omega
  have sum : ((readOf d).total + (readOf d).amount).toNat = d.epoch.before.totalBids.toNat + d.amount := by
    rw [UInt64.toNat_add, Nat.mod_eq_of_lt total]
    rfl
  have open_ : d.c.slot < (readOf d).endSlot := UInt64.lt_iff_toNat_lt.mpr A.epoch.2.2.2
  have counted : (if (readOf d).unused then (0 : UInt64) else (readOf d).counted).toNat + (readOf d).amount.toNat <
      2 ^ 64 := by
    rw [old]
    exact mine
  have virt : ((readOf d).total + (readOf d).amount).toNat + (readOf d).virtBids.toNat < 2 ^ 64 := by
    rw [sum]
    exact room
  refine ⟨⟨(readOf d).total + (readOf d).amount,
    (if (readOf d).unused then 0 else (readOf d).counted) + (readOf d).amount⟩, ?_⟩
  unfold bidCount
  simp only [Bind.bind, Query.Scalar.bind, Query.Scalar.require, Query.Scalar.add, Pure.pure, Query.Scalar.pure,
    Except.bind, decide_eq_true open_, ite_eq_left total, ite_eq_left virt, ite_eq_left counted, ↓reduceIte]

theorem works : Works := by
  intro d A grants tokens
  have count : 7 ≤ d.metas.length := d.enough
  have distinct : ((d.metas.take 7).map TxAccMeta.key).Nodup := by
    rw [List.take_of_length_le (Nat.le_of_eq A.count)]
    exact A.distinct
  let x := Query.trailingInputs d.c d.metas d.sg d.ix d.pid (prefixIndex 7 count) 7
  have saw : Saw x d.c d.metas d.sg d.ix d.pid := by
    have s := Saw.of_inputs (c := d.c) (ms := d.metas) (sg := d.sg) (ix := d.ix) (pid := d.pid) count
    exact ⟨s.keys, s.acct, s.writable, s.signer, s.data, s.program⟩
  have keys : (d.metas.take 7).map TxAccMeta.key = List.ofFn x.key := saw.keys
  have named : Keys d x :=
    ⟨(d.key_eq saw Bid.config).symm, (d.key_eq saw Bid.epoch).symm, (d.key_eq saw Bid.receipt).symm,
      (d.key_eq saw Bid.bidder).symm, (d.key_eq saw Bid.source).symm, (d.key_eq saw Bid.escrow).symm,
      (d.key_eq saw Bid.token).symm⟩
  have config : x.key Bid.config = d.config.key := named.config
  have epoch : x.key Bid.epoch = d.epoch.key := named.epoch
  have receipt : x.key Bid.receipt = d.receipt.key := named.receipt
  have bidder : x.key Bid.bidder = d.bidder.key := named.bidder
  have source : x.key Bid.source = d.source.key := named.source
  have escrow : x.key Bid.escrow = d.escrow.key := named.escrow
  have token : x.key Bid.token = d.token.key := named.token
  have record : IsRecord d.receipt.old d.pid Rec.Bid.size (byteArrayReadU32 d.receipt.old.data 0) := by
    rcases A.receipt with ⟨record, _⟩ | ⟨record, _⟩
    all_goals exact ⟨record.1, record.2.1, record.2.2.1, rfl⟩
  obtain ⟨ready, sourcePlain, escrowPlain⟩ := tokens
  have spl : d.token.key = splTokenProgId := A.accounts.2
  have aConfig : x.acct Bid.config = d.c.acctOrEmpty d.config.key := by rw [saw.acct, config]
  have aEpoch : x.acct Bid.epoch = d.c.acctOrEmpty d.epoch.key := by rw [saw.acct, epoch]
  have aReceipt : x.acct Bid.receipt = d.c.acctOrEmpty d.receipt.key := by rw [saw.acct, receipt]
  have aSource : x.acct Bid.source = d.c.acctOrEmpty d.source.key := by rw [saw.acct, source]
  have aEscrow : x.acct Bid.escrow = d.c.acctOrEmpty d.escrow.key := by rw [saw.acct, escrow]
  have aBidder : x.acct Bid.bidder = d.c.acctOrEmpty d.bidder.key := by rw [saw.acct, bidder]
  have exactly : ∀ (i : Fin 7) (w : UInt64), (x.acct i).data.size = w.toNat → UInt64.ofNat (x.acct i).data.size = w :=
    fun i w h => by rw [h, UInt64.ofNat_toNat]
  have configSize : UInt64.ofNat (x.acct Bid.config).data.size = Rec.Reward.size :=
    exactly _ _ (by rw [aConfig]; exact A.config.1.2.2.1)
  have epochSize : UInt64.ofNat (x.acct Bid.epoch).data.size = Rec.Epoch.size :=
    exactly _ _ (by rw [aEpoch]; exact A.epoch.1.2.2.1)
  have receiptSize : UInt64.ofNat (x.acct Bid.receipt).data.size = Rec.Bid.size :=
    exactly _ _ (by rw [aReceipt]; exact record.2.2.1)
  have escrowSize : UInt64.ofNat (x.acct Bid.escrow).data.size = 165 :=
    exactly _ _ (by rw [aEscrow]; exact ready.destination.2.1)
  have writable : ∀ i : Fin 7, x.key i ∈ [d.epoch.key, d.receipt.key, d.source.key, d.escrow.key] →
      x.writable i = true := fun i listed => (saw.writable i).trans (by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at listed
      rcases listed with h | h | h | h
      · rw [h]
        exact A.writable.1
      · rw [h]
        exact A.writable.2.1
      · rw [h]
        exact grants.1
      · rw [h]
        exact A.writable.2.2)
  have sat : ∀ q ∈ submitBid.specs, q.2.Sat x q.1 := by
    refine List.forall_mem_cons.2 ⟨
      { writable := fun h => (nomatch h), signer := fun h => (nomatch h), magic := fun _ _ h => (nomatch h)
        owner := by
          change (x.acct Bid.config).owner = x.pid
          rw [aConfig, saw.program]
          exact A.config.1.2.1
        minSize := fun _ => by
          change Rec.Reward.size ≤ UInt64.ofNat (x.acct Bid.config).data.size
          rw [configSize]
          exact UInt64.le_refl _
        tag := fun _ _ h => by
          cases h
          rw [aConfig]
          exact A.config.1.2.2.2
        lamports := fun _ => by
          rw [aConfig]
          exact A.config.1.1
        exactSize := fun _ h => by
          cases h
          exact configSize },
      List.forall_mem_cons.2 ⟨
      { signer := fun h => (nomatch h), magic := fun _ _ h => (nomatch h)
        writable := fun _ => writable _ (epoch ▸ List.mem_cons_self ..)
        owner := by
          change (x.acct Bid.epoch).owner = x.pid
          rw [aEpoch, saw.program]
          exact A.epoch.1.2.1
        minSize := fun _ => by
          change Rec.Epoch.size ≤ UInt64.ofNat (x.acct Bid.epoch).data.size
          rw [epochSize]
          exact UInt64.le_refl _
        tag := fun _ _ h => by
          cases h
          rw [aEpoch]
          exact A.epoch.1.2.2.2
        lamports := fun _ => by
          rw [aEpoch]
          exact A.epoch.1.1
        exactSize := fun _ h => by
          cases h
          exact epochSize },
      List.forall_mem_cons.2 ⟨
      { signer := fun h => (nomatch h), magic := fun _ _ h => (nomatch h), tag := fun _ _ h => (nomatch h)
        writable := fun _ => writable _ (receipt ▸ List.mem_cons_of_mem _ (List.mem_cons_self ..))
        owner := by
          change (x.acct Bid.receipt).owner = x.pid
          rw [aReceipt, saw.program]
          exact record.2.1
        minSize := fun _ => by
          change Rec.Bid.size ≤ UInt64.ofNat (x.acct Bid.receipt).data.size
          rw [receiptSize]
          exact UInt64.le_refl _
        lamports := fun _ => by
          rw [aReceipt]
          exact record.1
        exactSize := fun _ h => by
          cases h
          exact receiptSize },
      List.forall_mem_cons.2 ⟨
      { writable := fun h => (nomatch h), magic := fun _ _ h => (nomatch h), tag := fun _ _ h => (nomatch h)
        signer := fun _ => (saw.signer _).trans (decide_eq_true (bidder ▸ A.signed))
        owner := trivial
        minSize := fun h => absurd h (by decide)
        lamports := fun h => (nomatch h)
        exactSize := fun _ h => (nomatch h) },
      List.forall_mem_cons.2 ⟨
      { signer := fun h => (nomatch h), magic := fun _ _ h => (nomatch h), tag := fun _ _ h => (nomatch h)
        writable := fun _ => writable _
          (escrow ▸ List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))))
        owner := by
          change (x.acct Bid.escrow).owner = x.key Bid.token
          rw [aEscrow, token, spl]
          exact ready.destination.1
        minSize := fun _ => by
          change 165 ≤ UInt64.ofNat (x.acct Bid.escrow).data.size
          rw [escrowSize]
          exact UInt64.le_refl _
        lamports := fun _ => by
          rw [aEscrow]
          exact A.escrow.1
        exactSize := fun _ h => (nomatch h) },
      fun _ none => (nomatch none)⟩⟩⟩⟩⟩
  have apart : x.key Bid.epoch ≠ x.key Bid.receipt := by
    intro same
    have pairs := List.pairwise_iff_getElem.mp (keys ▸ distinct : (List.ofFn x.key).Nodup)
    exact pairs 1 2 (by simp) (by simp) (by decide) (by
      rw [List.getElem_ofFn, List.getElem_ofFn]
      exact same)
  obtain ⟨b, hComp⟩ := count_ok A
  have hRead : bidRead.eval x = .ok (readOf d) := read_ok A saw named
  have long : 9 ≤ x.ix.size := saw.data ▸ A.data.1
  have different : ∀ i j : Fin 7, i ≠ j → x.key i ≠ x.key j := fun i j ne same => by
    have pairs := List.pairwise_iff_getElem.mp (keys ▸ distinct : (List.ofFn x.key).Nodup)
    rcases Nat.lt_trichotomy i.val j.val with less | equal | more
    · exact pairs i.val j.val (by simp) (by simp) less (by
        rw [List.getElem_ofFn, List.getElem_ofFn]
        exact same)
    · exact ne (Fin.ext equal)
    · exact pairs j.val i.val (by simp) (by simp) more (by
        rw [List.getElem_ofFn, List.getElem_ofFn]
        exact same.symm)
  have sources : x.key Bid.source ∈ [d.epoch.key, d.receipt.key, d.source.key, d.escrow.key] :=
    source ▸ List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
  have escrows : x.key Bid.escrow ∈ [d.epoch.key, d.receipt.key, d.source.key, d.escrow.key] :=
    escrow ▸ List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
  have entries : (bidTransfer.entries (readOf d) d.c.slot b).list =
      [(Bid.source, true, false), (Bid.escrow, true, false), (Bid.bidder, false, true)] := rfl
  have apartEntries : [Bid.source, Bid.escrow, Bid.bidder].map x.key |>.Nodup := by
    refine List.pairwise_map.mpr (List.Pairwise.imp (fun {a b : Fin 7} (ne : a ≠ b) => different a b ne) ?_)
    decide
  let dep : Deployment :=
    { progId := d.pid, entrypoint := Handlers.dispatch, isOffCurve := fun _ => False, isProgPda := fun _ => False
      userSigns := fun _ => True, pdaSigns := fun _ => False }
  have same : Handler.start d.c d.metas d.sg d.ix d.pid d.cpi d.linked d.returns = d.start := rfl
  have mem : d.start.mem = (serializeTx d.c d.metas d.sg d.ix d.pid).mem := rfl
  have routed : dep.entrypoint ACC_MEM_LO
        (Handler.start d.c d.metas d.sg d.ix d.pid d.cpi d.linked d.returns) =
      Handler.entry (fun _ => submitBid) LeanSVM.getClockSlot PErr.aliasedAccounts ACC_MEM_LO
        (Handler.start d.c d.metas d.sg d.ix d.pid d.cpi d.linked d.returns) := by
    change Handlers.dispatch ACC_MEM_LO d.start = _
    rw [dispatch_eq d.fits mem d.opcode.1 d.opcode.2, handle_eq, CheckedDispatch.exactly_run (pid := d.pid) d.fits mem,
      ite_eq_right (by simp [A.count, Bid.count]), ite_eq_right (by simp [A.count, Bid.count])]
    rfl
  obtain ⟨_, _, _, _, _, post, success, -, -, accepted⟩ :=
    Handler.works_call (fun _ => submitBid) bid_safe bid_bounded (spec := bidTransfer)
      (when_ := fun _ _ _ => true) sized (fun _ _ _ _ => rfl) (fun _ _ _ => rfl) (dupErr := PErr.aliasedAccounts) dep
      (cpi := d.cpi) (linked := d.linked) (returns := d.returns) d.policy d.unlinked routed
      (fun _ _ => Or.inl ⟨trivial, id⟩) d.fits count distinct long (v := readOf d) (new := b) sat
      (fun q hq => by
        obtain rfl := List.mem_singleton.mp hq
        exact apart) hRead hComp
      (fun _ =>
        { program := rfl
          different := apartEntries
          writable := fun e listed flag_ => by
            change e ∈ [(Bid.source, true, false), (Bid.escrow, true, false), (Bid.bidder, false, true)] at listed
            simp only [List.mem_cons, List.not_mem_nil, or_false] at listed
            rcases listed with rfl | rfl | rfl
            · refine ⟨writable _ sources, ?_⟩
              change (x.acct Bid.source).executable = false
              rw [aSource]
              exact sourcePlain
            · refine ⟨writable _ escrows, ?_⟩
              change (x.acct Bid.escrow).executable = false
              rw [aEscrow]
              exact escrowPlain
            · cases flag_
          signed := fun e listed flag_ => by
            change e ∈ [(Bid.source, true, false), (Bid.escrow, true, false), (Bid.bidder, false, true)] at listed
            simp only [List.mem_cons, List.not_mem_nil, or_false] at listed
            rcases listed with rfl | rfl | rfl
            · cases flag_
            · cases flag_
            · change x.key Bid.bidder ∈ d.sg
              rw [bidder]
              exact A.signed })
      (fun _ c₁ wrote => by
        have untouched : ∀ i : Fin 7, i ≠ Bid.epoch → i ≠ Bid.receipt →
            c₁.acctOrEmpty (x.key i) = d.c.acctOrEmpty (x.key i) := fun i one two => by
          refine wrote.others _ ?_
          change x.key i ∉ [x.key Bid.epoch, x.key Bid.receipt]
          simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
          exact ⟨different _ _ one, different _ _ two⟩
        have src : c₁.acctOrEmpty d.source.key = d.c.acctOrEmpty d.source.key :=
          source ▸ untouched _ (by decide) (by decide)
        have dst : c₁.acctOrEmpty d.escrow.key = d.c.acctOrEmpty d.escrow.key :=
          escrow ▸ untouched _ (by decide) (by decide)
        have held : SplTransfer.TransferReady c₁ d.source.key d.escrow.key d.bidder.key d.sent := by
          have sourceHeld : IsTokenAccount c₁ (c₁.acctOrEmpty d.source.key).splMint d.source.key := by
            unfold IsTokenAccount
            rw [src]
            exact ready.source
          refine
            { source := sourceHeld
              destination := ?_
              initialized := by rw [src, dst]; exact ready.initialized
              native := by rw [src, dst]; exact ready.native
              allowed := by rw [src]; exact ready.allowed
              balance := by rw [src]; exact ready.balance
              room := by rw [dst]; exact ready.room
              lamports := by rw [src, dst]; exact ready.lamports }
          unfold IsTokenAccount
          rw [src, dst]
          exact ready.destination
        have nodup : [d.source.key, d.escrow.key, d.bidder.key].Nodup := by
          rw [← source, ← escrow, ← bidder]
          exact apartEntries
        have plain : (c₁.acctOrEmpty d.source.key).executable = false ∧
            (c₁.acctOrEmpty d.escrow.key).executable = false := by
          rw [src, dst]
          exact ⟨sourcePlain, escrowPlain⟩
        have target : bidTransfer.target.eval x = splTokenProgId := token.trans spl
        have data : (bidTransfer.data (readOf d) d.c.slot b).toBytes = SplTransfer.data d.sent := by
          change 3 :: u64ToLeBytes (byteArrayReadU64 d.ix 1) = _
          rfl
        have accounts : Handler.calledWith x bidTransfer (readOf d) d.c.slot b =
            SplTransfer.accounts d.source.key d.escrow.key d.bidder.key := by
          rw [← source, ← escrow, ← bidder]
          rfl
        rw [target, data, accounts]
        exact SplTransfer.accepts_of_ready_any d.policy nodup held plain)
  exact ⟨post, routed.trans success, accepted⟩

end Percolator.Reward.Proofs.SubmitBid
