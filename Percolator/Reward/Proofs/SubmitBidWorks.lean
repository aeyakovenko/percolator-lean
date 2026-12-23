import LeanSVM.Verify.DslAuto
import Percolator.Reward.Proofs.Sends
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
open Percolator Percolator.RewardModule Percolator.Reward.Handlers Percolator.Reward.Records
open Percolator.Reward.Audit.SubmitBid Percolator.Reward.Proofs

/-- What the checks read from a ready call. -/
def readOf (d : Call) : BidRead :=
  { amount := byteArrayReadU64 d.ix 1
    unused := bidMagic (d.receiptData d.c) == 0
    head := byteArrayReadU64 (d.receiptData d.c) BidOff.magic.toNat
    counted := byteArrayReadU64 (d.receiptData d.c) BidOff.amount.toNat
    total := epTotalBids (d.epochData d.c)
    virtBids := epVirtBids (d.epochData d.c)
    endSlot := epEndSlot (d.epochData d.c)
    epochId := epEpochId (d.epochData d.c)
    decimals := byteArrayRead d.cfgData RewOff.targetDecimals.toNat
    configKey := d.config.key, epochKey := d.epoch.key, bidderKey := d.bidder.key }

theorem read_ok {d : Call} (R : Ready d) {x : Query.Inputs (Fin 8)} (saw : Saw x d.c d.metas d.sg d.ix d.pid)
    (keys : [d.config.key, d.epoch.key, d.receipt.key, d.bidder.key, d.source.key, d.escrow.key, d.mint.key,
      d.token.key] = List.ofFn x.key) : bidRead.eval x = .ok (readOf d) := by
  simp only [List.ofFn_succ, List.ofFn_zero, List.cons.injEq, and_true] at keys
  obtain ⟨k0, k1, k2, k3, k4, k5, k6, k7⟩ := keys
  svm_query_ok [bidRead, LeanSVM.Verify.DslPubkeyQuery.readKey, LeanSVM.Verify.DslPubkeyQuery.pubkeyField]
  have config : x.key Bid.config = d.config.key := k0.symm
  have epoch : x.key Bid.epoch = d.epoch.key := k1.symm
  have receipt : x.key Bid.receipt = d.receipt.key := k2.symm
  have bidder : x.key Bid.bidder = d.bidder.key := k3.symm
  have escrow : x.key Bid.escrow = d.escrow.key := k5.symm
  have mint : x.key Bid.mint = d.mint.key := k6.symm
  have token : x.key Bid.token = d.token.key := k7.symm
  simp only [saw.acct, saw.data, config, epoch, receipt, bidder, escrow, mint, token, branch_eval]
  refine ⟨decide_eq_true R.openNow.1.symm, decide_eq_true R.epoch.2.2.2, R.openNow.2.1,
    decide_eq_true R.accounts.1, decide_eq_true R.accounts.2.1, decide_eq_true R.accounts.2.2.1,
    UInt64.lt_iff_toNat_lt.mpr R.data.2, ?_, ?_⟩
  · by_cases unused : d.unused
    · rw [show (byteArrayReadU32 (d.c.acctOrEmpty d.receipt.key).data BidOff.magic.toNat == 0) = true from
        beq_iff_eq.mpr unused, ite_eq_left rfl]
      have signs : x.signer Bid.receipt = true := by
        rw [saw.signer, receipt]
        exact decide_eq_true (R.receipt.2.2.1 unused)
      change (if x.signer Bid.receipt = true then Except.ok () else _) = Except.ok ()
      exact ite_eq_left signs
    · rw [show (byteArrayReadU32 (d.c.acctOrEmpty d.receipt.key).data BidOff.magic.toNat == 0) = false from
        beq_eq_false_iff_ne.mpr unused, ite_eq_right Bool.false_ne_true]
      svm_query_ok [LeanSVM.Verify.DslPubkeyQuery.readKey, LeanSVM.Verify.DslPubkeyQuery.pubkeyField]
      simp only [saw.acct, config, epoch, receipt, bidder]
      obtain ⟨magic, cfg, epochAcc, owner, id⟩ := R.receipt.2.2.2 unused
      exact ⟨magic, decide_eq_true cfg, decide_eq_true epochAcc, decide_eq_true owner, id⟩
  · rfl

/-- The three additions of a ready bid do not overflow. -/
theorem count_ok {d : Call} (R : Ready d) : ∃ b, (bidCount (readOf d) d.c.slot).eval = .ok b := by
  have sent : (byteArrayReadU64 d.ix 1).toNat = d.amount := rfl
  obtain ⟨room, mine⟩ := R.room
  have old : (if (readOf d).unused then (0 : UInt64) else (readOf d).counted).toNat = d.bidSoFar := by
    unfold Call.bidSoFar readOf
    by_cases unused : bidMagic (d.receiptData d.c) = 0
    · simp only [unused, beq_self_eq_true, ↓reduceIte, UInt64.toNat_zero]
    · simp only [beq_eq_false_iff_ne.mpr unused, unused, Bool.false_eq_true, ↓reduceIte]
  have total : (readOf d).total.toNat + (readOf d).amount.toNat < 2 ^ 64 := by
    change (epTotalBids (d.epochData d.c)).toNat + (byteArrayReadU64 d.ix 1).toNat < 2 ^ 64
    omega
  have sum : ((readOf d).total + (readOf d).amount).toNat =
      (epTotalBids (d.epochData d.c)).toNat + d.amount := by
    rw [UInt64.toNat_add, Nat.mod_eq_of_lt total]
    rfl
  have open_ : d.c.slot < (readOf d).endSlot := R.openNow.2.2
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

theorem bidWorks : BidWorks := by
  intro d R
  have eight : d.metas.length = 8 := by simp [Call.metas, R.noMore]
  have count : 8 ≤ d.metas.length := by omega
  have distinct : ((d.metas.take 8).map TxAccMeta.key).Nodup := by
    rw [List.take_of_length_le (by omega)]
    exact R.distinct
  let x := Query.trailingInputs d.c d.metas d.sg d.ix d.pid (prefixIndex 8 count) 8
  have saw : Saw x d.c d.metas d.sg d.ix d.pid := by
    have s := Saw.of_inputs (c := d.c) (ms := d.metas) (sg := d.sg) (ix := d.ix) (pid := d.pid) count
    exact ⟨s.keys, s.acct, s.writable, s.signer, s.data, s.program⟩
  have keys : [d.config.key, d.epoch.key, d.receipt.key, d.bidder.key, d.source.key, d.escrow.key, d.mint.key,
      d.token.key] = List.ofFn x.key := by
    have h := saw.keys
    simpa [Call.metas, R.noMore] using h
  have named := keys
  simp only [List.ofFn_succ, List.ofFn_zero, List.cons.injEq, and_true] at named
  obtain ⟨k0, k1, k2, k3, k4, k5, k6, k7⟩ := named
  have config : x.key Bid.config = d.config.key := k0.symm
  have epoch : x.key Bid.epoch = d.epoch.key := k1.symm
  have receipt : x.key Bid.receipt = d.receipt.key := k2.symm
  have bidder : x.key Bid.bidder = d.bidder.key := k3.symm
  have source : x.key Bid.source = d.source.key := k4.symm
  have escrow : x.key Bid.escrow = d.escrow.key := k5.symm
  have mint : x.key Bid.mint = d.mint.key := k6.symm
  have token : x.key Bid.token = d.token.key := k7.symm
  have facts := R.transfer
  have spl : d.token.key = splTokenProgId := R.accounts.2.2.2
  have aConfig : x.acct Bid.config = d.c.acctOrEmpty d.config.key := by rw [saw.acct, config]
  have aEpoch : x.acct Bid.epoch = d.c.acctOrEmpty d.epoch.key := by rw [saw.acct, epoch]
  have aReceipt : x.acct Bid.receipt = d.c.acctOrEmpty d.receipt.key := by rw [saw.acct, receipt]
  have aSource : x.acct Bid.source = d.c.acctOrEmpty d.source.key := by rw [saw.acct, source]
  have aEscrow : x.acct Bid.escrow = d.c.acctOrEmpty d.escrow.key := by rw [saw.acct, escrow]
  have aMint : x.acct Bid.mint = d.c.acctOrEmpty d.mint.key := by rw [saw.acct, mint]
  have aBidder : x.acct Bid.bidder = d.c.acctOrEmpty d.bidder.key := by rw [saw.acct, bidder]
  have exactly : ∀ (i : Fin 8) (w : UInt64), (x.acct i).data.size = w.toNat → UInt64.ofNat (x.acct i).data.size = w :=
    fun i w h => by rw [h, UInt64.ofNat_toNat]
  have configSize : UInt64.ofNat (x.acct Bid.config).data.size = RewOff.size :=
    exactly _ _ (by rw [aConfig]; exact R.config.2.1)
  have epochSize : UInt64.ofNat (x.acct Bid.epoch).data.size = EpochOff.size :=
    exactly _ _ (by rw [aEpoch]; exact R.epoch.2.1)
  have receiptSize : UInt64.ofNat (x.acct Bid.receipt).data.size = BidOff.size :=
    exactly _ _ (by rw [aReceipt]; exact R.receipt.2.1)
  have escrowSize : UInt64.ofNat (x.acct Bid.escrow).data.size = 165 :=
    exactly _ _ (by rw [aEscrow]; exact facts.dstSize)
  have writable : ∀ i : Fin 8, x.key i ∈ [d.epoch.key, d.receipt.key, d.source.key, d.escrow.key] →
      x.writable i = true := fun i listed => (saw.writable i).trans (R.writable _ listed)
  have sat : ∀ q ∈ submitBid.specs, q.2.Sat x q.1 := by
    refine List.forall_mem_cons.2 ⟨
      { writable := fun h => (nomatch h), signer := fun h => (nomatch h), magic := fun _ _ h => (nomatch h)
        owner := by
          change (x.acct Bid.config).owner = x.pid
          rw [aConfig, saw.program]
          exact R.config.1
        minSize := fun _ => by
          change RewOff.size ≤ UInt64.ofNat (x.acct Bid.config).data.size
          rw [configSize]
          exact UInt64.le_refl _
        tag := fun _ _ h => by
          cases h
          rw [aConfig]
          exact R.config.2.2
        lamports := fun _ => by
          rw [aConfig]
          exact R.funded _ (List.mem_cons_self ..)
        exactSize := fun _ h => by
          cases h
          exact configSize },
      List.forall_mem_cons.2 ⟨
      { signer := fun h => (nomatch h), magic := fun _ _ h => (nomatch h)
        writable := fun _ => writable _ (epoch ▸ List.mem_cons_self ..)
        owner := by
          change (x.acct Bid.epoch).owner = x.pid
          rw [aEpoch, saw.program]
          exact R.epoch.1
        minSize := fun _ => by
          change EpochOff.size ≤ UInt64.ofNat (x.acct Bid.epoch).data.size
          rw [epochSize]
          exact UInt64.le_refl _
        tag := fun _ _ h => by
          cases h
          rw [aEpoch]
          exact R.epoch.2.2.1
        lamports := fun _ => by
          rw [aEpoch]
          exact R.funded _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
        exactSize := fun _ h => by
          cases h
          exact epochSize },
      List.forall_mem_cons.2 ⟨
      { signer := fun h => (nomatch h), magic := fun _ _ h => (nomatch h), tag := fun _ _ h => (nomatch h)
        writable := fun _ => writable _ (receipt ▸ List.mem_cons_of_mem _ (List.mem_cons_self ..))
        owner := by
          change (x.acct Bid.receipt).owner = x.pid
          rw [aReceipt, saw.program]
          exact R.receipt.1
        minSize := fun _ => by
          change BidOff.size ≤ UInt64.ofNat (x.acct Bid.receipt).data.size
          rw [receiptSize]
          exact UInt64.le_refl _
        lamports := fun _ => by
          rw [aReceipt]
          exact R.funded _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
        exactSize := fun _ h => by
          cases h
          exact receiptSize },
      List.forall_mem_cons.2 ⟨
      { writable := fun h => (nomatch h), magic := fun _ _ h => (nomatch h), tag := fun _ _ h => (nomatch h)
        signer := fun _ => (saw.signer _).trans (decide_eq_true (bidder ▸ R.signed))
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
          exact facts.dstOwner
        minSize := fun _ => by
          change 165 ≤ UInt64.ofNat (x.acct Bid.escrow).data.size
          rw [escrowSize]
          exact UInt64.le_refl _
        lamports := fun _ => by
          rw [aEscrow]
          exact R.funded _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
            (List.mem_cons_self ..))))
        exactSize := fun _ h => (nomatch h) },
      fun _ none => (nomatch none)⟩⟩⟩⟩⟩
  have apart : x.key Bid.epoch ≠ x.key Bid.receipt := by
    rw [epoch, receipt]
    intro same
    have nodup := R.distinct
    simp only [Call.metas, List.map_cons, List.nodup_cons, List.mem_cons, not_or] at nodup
    exact nodup.2.1.1 same
  obtain ⟨b, hComp⟩ := count_ok R
  have hRead : bidRead.eval x = .ok (readOf d) := read_ok R saw keys
  have long : 9 ≤ x.ix.size := saw.data ▸ R.data.1
  have can : Handler.CanSend bidTransfer x d.sg (readOf d) b :=
    { token := token.trans spl
      facts := by
        change SplTransferFacts (x.acct Bid.source) (x.acct Bid.mint) (x.acct Bid.escrow) (x.key Bid.mint)
          (x.key Bid.bidder) _ _
        rw [aSource, aMint, aEscrow, mint, bidder]
        exact facts
      signs := by
        change x.key Bid.bidder ∈ d.sg
        rw [bidder]
        exact R.signed
      sourceWritable := writable _ (source ▸ List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
      destinationWritable := writable _ (escrow ▸ List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_cons_of_mem _ (List.mem_cons_self ..))))
      authoritySize := by
        change (x.acct Bid.bidder).data.size ≤ _
        rw [aBidder]
        exact R.bidderSize }
  let dep : Deployment :=
    { progId := d.pid, entrypoint := Handlers.dispatch, isOffCurve := fun _ => False, isProgPda := fun _ => False
      userSigns := fun _ => True, pdaSigns := fun _ => False }
  have routed : dep.entrypoint ACC_MEM_LO
        (Handler.start d.c d.metas d.sg d.ix d.pid d.cpi [] (fun _ _ => none)) =
      Handler.entry (fun _ => submitBid) LeanSVM.getClockSlot PErr.aliasedAccounts ACC_MEM_LO
        (Handler.start d.c d.metas d.sg d.ix d.pid d.cpi [] (fun _ _ => none)) := by
    have same : (Handler.start d.c d.metas d.sg d.ix d.pid d.cpi [] (fun _ _ => none)).mem =
      (serializeTx d.c d.metas d.sg d.ix d.pid).mem := rfl
    change Handlers.dispatch ACC_MEM_LO _ = _
    rw [dispatch_eq d.fits same d.isBid.1 d.isBid.2, handle_eq, CheckedDispatch.exactly_run (pid := d.pid) d.fits same,
      ite_eq_right (by simp [R.noMore]), ite_eq_right (by simp [R.noMore])]
  obtain ⟨_, _, _, post, _, _, _, success, _⟩ :=
    Handler.works (fun _ => submitBid) bid_safe bid_bounded (dupErr := PErr.aliasedAccounts) dep
      (cpi := d.cpi) (linked := []) (returns := fun _ _ => none) d.rules unlinked_nil routed
      (fun _ _ => Or.inl ⟨trivial, id⟩) d.fits count distinct long (v := readOf d) (new := b) sat
      (fun q hq => by
        obtain rfl := List.mem_singleton.mp hq
        exact apart) hRead hComp
      (fun s at_ => sends bidTransfer d.fits count distinct _ _ d.rules unlinked_nil
        (by
          change [Bid.source, Bid.mint, Bid.escrow, Bid.bidder].Nodup
          decide)
        (by
          change ∀ i : Fin 2, submitBid.targets i ≠ Bid.source ∧ submitBid.targets i ≠ Bid.mint ∧
            submitBid.targets i ≠ Bid.escrow
          decide)
        can s at_)
  have run := routed.trans success
  have same : Handler.start d.c d.metas d.sg d.ix d.pid d.cpi [] (fun _ _ => none) =
    serializeTxWithCpi d.c d.metas d.sg d.ix d.pid d.cpi := rfl
  change Handlers.dispatch ACC_MEM_LO _ = .ok () post at run
  rw [same] at run
  change Contract.succeeded (Handlers.dispatch ACC_MEM_LO (serializeTxWithCpi d.c d.metas d.sg d.ix d.pid d.cpi)) = true
  rw [run]
  rfl

end Percolator.Reward.Proofs.SubmitBid
