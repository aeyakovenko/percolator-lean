import LeanSVM.Verify.MemBytesCore
import Percolator.Reward.Proofs.SubmitBidWrites
import Percolator.Reward.Proofs.SubmitBidWorks
import Percolator.Reward.Proofs.ScalarFacts

/-!
# Percolator.Reward.Proofs.SubmitBidPromises

Op 2 `SubmitBid`: proofs of the promises in `Audit/SubmitBid.lean`.
-/
set_option autoImplicit false

namespace Percolator.Reward.Proofs.SubmitBid

open LeanSVM LeanSVM.Verify LeanSVM.Verify.VerifiedHandler LeanSVM.Verify.VerifiedCpiHandler
open LeanSVM.Verify.HandlerContract LeanSVM.Verify.ConstructiveChainAuto LeanSVM.Verify.HandlerCpiWriteback
open Percolator Percolator.RewardModule Percolator.Reward.Handlers Percolator.Reward
open Percolator.Reward.Audit.SubmitBid
open Percolator.Reward.Proofs.Scalar (ofNat_eq_iff)

variable {d : Call} {x : Query.Inputs (Fin 8)} {a : BidRead} {b : BidPlan}

theorem Ran.data (r : Ran d x a b) (i : Fin 8) : (x.acct i).data = (d.c.acctOrEmpty (x.key i)).data :=
  congrArg ChainAcct.data (r.saw.acct i)

theorem Ran.configData (r : Ran d x a b) : (x.acct Bid.config).data = d.config.old.data := by
  rw [r.data, r.named.config]
  rfl

theorem Ran.epochData (r : Ran d x a b) : (x.acct Bid.epoch).data = d.epoch.old.data := by
  rw [r.data, r.named.epoch]
  rfl

theorem Ran.receiptData (r : Ran d x a b) : (x.acct Bid.receipt).data = d.receipt.old.data := by
  rw [r.data, r.named.receipt]
  rfl

theorem Ran.amount (r : Ran d x a b) : a.amount = d.sent := by
  rw [r.checks.read]
  exact congrArg (byteArrayReadU64 · 1) r.saw.data

theorem Ran.decimals (r : Ran d x a b) : a.decimals = d.config.before.targetDecimals := by
  rw [r.checks.read]
  dsimp only
  rw [r.configData]
  rfl

theorem Ran.configSat (r : Ran d x a b) : AccountSpec.Sat x Bid.config (submitBid.specs[0]'(by decide)).2 :=
  r.sat (submitBid.specs[0]'(by decide)) (List.getElem_mem (by decide))

theorem Ran.epochSat (r : Ran d x a b) : AccountSpec.Sat x Bid.epoch (submitBid.specs[1]'(by decide)).2 :=
  r.sat (submitBid.specs[1]'(by decide)) (List.getElem_mem (by decide))

theorem Ran.receiptSat (r : Ran d x a b) : AccountSpec.Sat x Bid.receipt (submitBid.specs[2]'(by decide)).2 :=
  r.sat (submitBid.specs[2]'(by decide)) (List.getElem_mem (by decide))

theorem Ran.bidderSat (r : Ran d x a b) : AccountSpec.Sat x Bid.bidder (submitBid.specs[3]'(by decide)).2 :=
  r.sat (submitBid.specs[3]'(by decide)) (List.getElem_mem (by decide))

theorem Ran.escrowSat (r : Ran d x a b) : AccountSpec.Sat x Bid.escrow (submitBid.specs[4]'(by decide)).2 :=
  r.sat (submitBid.specs[4]'(by decide)) (List.getElem_mem (by decide))

theorem Ran.injective (r : Ran d x a b) : Function.Injective x.key := by
  have apart := List.pairwise_iff_getElem.mp r.distinct
  intro i j same
  rcases Nat.lt_trichotomy i.val j.val with less | equal | more
  · exact (apart i.val j.val (by simp) (by simp) less (by
      rw [List.getElem_ofFn, List.getElem_ofFn]
      exact same)).elim
  · exact Fin.ext equal
  · exact (apart j.val i.val (by simp) (by simp) more (by
      rw [List.getElem_ofFn, List.getElem_ofFn]
      exact same.symm)).elim

/-- The data of a passed account is small enough for its length to fit a word. -/
theorem small (d : Call) (i : Fin 8) : (d.c.acctOrEmpty (Attempt.key d i)).data.size < 2 ^ 64 :=
  Nat.lt_of_le_of_lt (Nat.le_add_right _ _) (d.fits.2.1 _ (List.getElem_mem _))

theorem Ran.receiptSize (r : Ran d x a b) : d.receipt.old.data.size = 120 := by
  have exact_ := r.receiptSat.exactSize Rec.Bid.size rfl
  rw [r.receiptData] at exact_
  exact (ofNat_eq_iff (small d Bid.receipt)).mp exact_

theorem Ran.epochSize (r : Ran d x a b) : d.epoch.old.data.size = 112 := by
  have exact_ := r.epochSat.exactSize Rec.Epoch.size rfl
  rw [r.epochData] at exact_
  exact (ofNat_eq_iff (small d Bid.epoch)).mp exact_

/-- A written account of the program: the same account, with the words in its data. -/
theorem Ran.written (r : Ran d x a b) {i : Fin 8} {spec : AccountSpec (Fin 8)} (sat : spec.Sat x i)
    (program : spec.owner = .program) {words : Contract.Words}
    (listed : (x.key i, words) ∈ [(x.key Bid.epoch, (bidEpochWrites b).words),
      (x.key Bid.receipt, (bidReceiptWrites a b).words)])
    (notSource : i ≠ Bid.source) (notEscrow : i ≠ Bid.escrow) :
    ∃ old, d.c.accts (x.key i) = some old ∧ old.owner = d.pid ∧ d.c.acctOrEmpty (x.key i) = old ∧
      d.committed.accts (x.key i) = some { old with data := patched old.data words } := by
  obtain ⟨old, found, same, owner, _⟩ := r.saw.account sat program
  have free : x.key i ∉ [x.key Bid.source, x.key Bid.escrow] := by
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
    exact ⟨fun h => notSource (r.injective h), fun h => notEscrow (r.injective h)⟩
  have after := r.wrote.written _ listed free old found
  rw [afterWrites_eq] at after
  exact ⟨old, found, owner, (r.saw.acct i).symm.trans same, after⟩

theorem Ran.epochAfter (r : Ran d x a b) : ∃ old, d.epoch.old = old ∧ old.owner = d.pid ∧
    d.committed.acctOrEmpty d.epoch.key =
      { old with data := patched old.data [(Rec.Epoch.totalBidsOff, b.total)] } := by
  obtain ⟨old, _, owner, before, after⟩ := r.written r.epochSat rfl (List.mem_cons_self ..) (by decide) (by decide)
  rw [r.named.epoch] at before after
  refine ⟨old, before, owner, ?_⟩
  unfold Chain.acctOrEmpty
  rw [after]
  rfl

/-- The words written into the receipt. -/
def receiptWords (a : BidRead) (b : BidPlan) : Contract.Words :=
  [(0, if a.unused then MAGIC_BID.toUInt64 else a.head),
    (8, a.configKey.w0), (16, a.configKey.w1), (24, a.configKey.w2), (32, a.configKey.w3),
    (40, a.epochKey.w0), (48, a.epochKey.w1), (56, a.epochKey.w2), (64, a.epochKey.w3),
    (72, a.bidderKey.w0), (80, a.bidderKey.w1), (88, a.bidderKey.w2), (96, a.bidderKey.w3),
    (104, a.epochId), (112, b.counted)]

theorem Ran.receiptAfter (r : Ran d x a b) : ∃ old, d.receipt.old = old ∧ old.owner = d.pid ∧
    d.committed.acctOrEmpty d.receipt.key = { old with data := patched old.data (receiptWords a b) } := by
  have words : (bidReceiptWrites a b).words = receiptWords a b := rfl
  obtain ⟨old, _, owner, before, after⟩ := r.written r.receiptSat rfl
    (by
      rw [words]
      exact List.mem_cons_of_mem _ (List.mem_cons_self ..)) (by decide) (by decide)
  rw [r.named.receipt] at before after
  refine ⟨old, before, owner, ?_⟩
  unfold Chain.acctOrEmpty
  rw [after]

/-- Each word of the receipt reads back. -/
theorem receipt_word (data : ByteArray) (size : data.size = 120) (a : BidRead) (b : BidPlan) :
    ∀ word ∈ receiptWords a b,
      byteArrayReadU64 (patched data (receiptWords a b)) word.1.toNat = word.2 := by
  refine word_patched data _ ?_ fun word listed => ?_
  · simp only [receiptWords, List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq, UInt64.toNat_ofNat]
    exact ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
      by decide, by decide, by decide, by decide, by decide, fun _ h => h.elim, List.Pairwise.nil⟩
  · simp only [receiptWords, List.mem_cons, List.not_mem_nil, or_false] at listed
    rcases listed with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals
      rw [size]
      dsimp only
      decide

/-- The receipt's data right after the instruction. -/
def receiptNow (d : Call) : ByteArray := (d.committed.acctOrEmpty d.receipt.key).data

theorem Ran.receiptRead (r : Ran d x a b) (off : UInt64) (v : UInt64) (listed : (off, v) ∈ receiptWords a b) :
    byteArrayReadU64 (receiptNow d) off.toNat = v := by
  obtain ⟨old, before, _, after⟩ := r.receiptAfter
  have now : receiptNow d = patched old.data (receiptWords a b) := by
    unfold receiptNow
    rw [after]
  rw [now]
  exact receipt_word old.data (before ▸ r.receiptSize) a b (off, v) listed

theorem Ran.receiptKey (r : Ran d x a b) (off : UInt64) (key : Pubkey)
    (w0 : (off, key.w0) ∈ receiptWords a b) (w1 : (off + 8, key.w1) ∈ receiptWords a b)
    (w2 : (off + 16, key.w2) ∈ receiptWords a b) (w3 : (off + 24, key.w3) ∈ receiptWords a b)
    (h1 : (off + 8).toNat = off.toNat + 8) (h2 : (off + 16).toNat = off.toNat + 16)
    (h3 : (off + 24).toNat = off.toNat + 24) : byteArrayReadPubkey (receiptNow d) off.toNat = key := by
  unfold byteArrayReadPubkey
  rw [r.receiptRead _ _ w0, ← h1, r.receiptRead _ _ w1, ← h2, r.receiptRead _ _ w2, ← h3, r.receiptRead _ _ w3]

theorem Ran.aUnused (r : Ran d x a b) : a.unused = (byteArrayReadU32 d.receipt.old.data 0 == 0) := by
  rw [r.checks.read]
  dsimp only
  rw [r.receiptData]

theorem Ran.keyFields (r : Ran d x a b) :
    a.configKey = d.config.key ∧ a.epochKey = d.epoch.key ∧ a.bidderKey = d.bidder.key ∧
      a.epochId = d.epoch.before.epochId ∧ a.head = byteArrayReadU64 d.receipt.old.data 0 := by
  rw [r.checks.read]
  dsimp only
  rw [r.epochData, r.receiptData]
  exact ⟨r.named.config, r.named.epoch, r.named.bidder, rfl, rfl⟩

/-- A receipt that is not blank was this bidder's, for this reward and epoch. -/
theorem Ran.oldReceipt (r : Ran d x a b) (used : ¬ d.blank) :
    byteArrayReadU32 d.receipt.old.data 0 = Rec.Bid.marker ∧ d.receipt.before.cfg = d.config.key ∧
      d.receipt.before.epochAcc = d.epoch.key ∧ d.receipt.before.bidder = d.bidder.key ∧
      d.receipt.before.epochId = d.epoch.before.epochId := by
  have checks := r.checks.receipt
  rw [r.receiptData, r.epochData, r.named.config, r.named.epoch, r.named.bidder] at checks
  rw [ite_eq_right (show byteArrayReadU32 d.receipt.old.data 0 ≠ 0 from used)] at checks
  exact checks

theorem Ran.ownReceipt (r : Ran d x a b) : d.OwnReceipt := by
  have owner : d.receipt.old.owner = d.pid := by
    obtain ⟨old, before, owner, _⟩ := r.receiptAfter
    exact before ▸ owner
  have funded : d.receipt.old.lamports ≠ 0 := by
    have held := r.receiptSat.lamports (by decide)
    rw [r.saw.acct, r.named.receipt] at held
    exact held
  have size : d.receipt.old.data.size = Rec.Bid.size.toNat := r.receiptSize
  by_cases blank : d.blank
  · have checks := r.checks.receipt
    rw [r.receiptData, ite_eq_left (show byteArrayReadU32 d.receipt.old.data 0 = 0 from blank), r.saw.signer,
      r.named.receipt] at checks
    have signed : d.receipt.key ∈ d.sg := of_decide_eq_true checks
    exact Or.inl ⟨⟨funded, owner, size, blank⟩, signed⟩
  · obtain ⟨magic, rest⟩ := r.oldReceipt blank
    exact Or.inr ⟨⟨funded, owner, size, magic⟩, rest⟩

private theorem allowed (d : Call) (ok : d.ok) : d.Allowed := by
  obtain ⟨x, a, b, r⟩ := ran d ok
  have flag : ∀ i : Fin 8, ∀ spec : AccountSpec (Fin 8), spec.Sat x i → spec.writable = true →
      metaIsWritable d.metas (x.key i) = true := fun i spec sat yes => (r.saw.writable i).symm.trans (sat.writable yes)
  have funded : ∀ i : Fin 8, ∀ spec : AccountSpec (Fin 8), spec.Sat x i → spec.owner.needsLamports = true →
      (d.c.acctOrEmpty (x.key i)).lamports ≠ 0 := fun i spec sat yes => by
    rw [← r.saw.acct]
    exact sat.lamports yes
  have record : ∀ i : Fin 8, ∀ spec : AccountSpec (Fin 8), spec.Sat x i → spec.owner.needsLamports = true →
      (x.acct i).owner = d.pid → ∀ key, x.key i = key → ∀ (size : UInt64) (tag : UInt32),
      UInt64.ofNat (x.acct i).data.size = size → byteArrayReadU32 (x.acct i).data 0 = tag →
      IsRecord (d.c.acctOrEmpty key) d.pid size tag := fun i spec sat yes own key named size tag sized tagged => by
    have held : x.acct i = d.c.acctOrEmpty key := by rw [r.saw.acct, named]
    refine ⟨named ▸ funded i spec sat yes, held ▸ own, held ▸ (ofNat_eq_iff ?_).mp sized, held ▸ tagged⟩
    rw [r.saw.acct]
    exact d.key_eq r.saw i ▸ small d i
  have config : (x.acct Bid.config).owner = d.pid := by simpa using (r.configSat.owner).trans r.saw.program
  have epoch : (x.acct Bid.epoch).owner = d.pid := by simpa using (r.epochSat.owner).trans r.saw.program
  have quote := r.checks.quote
  have current := r.checks.current
  have parent := r.checks.parent
  have unsettled := r.checks.unsettled
  have before := r.checks.before
  have escrow := r.checks.escrow
  have mint := r.checks.mint
  have token := r.checks.token
  have positive := r.checks.positive
  rw [r.configData] at quote current escrow mint token
  rw [r.epochData] at parent unsettled before
  rw [r.named.epoch] at current
  rw [r.named.config] at parent
  rw [r.named.escrow] at escrow
  rw [r.named.mint] at mint
  rw [r.named.token] at token
  rw [r.saw.data] at positive
  have sent : (byteArrayReadU64 x.ix 1).toNat = d.amount := by
    rw [r.saw.data]
    rfl
  refine
    { count := r.eight
      distinct := ?_
      signed := ?_
      writable := ⟨?_, ?_, ?_⟩
      data := ⟨r.long, UInt64.lt_iff_toNat_lt.mp positive⟩
      config := ⟨record _ _ r.configSat rfl config _ r.named.config _ _ (r.configSat.exactSize Rec.Reward.size rfl)
        (r.configSat.tag 0 _ rfl), UInt64.lt_iff_toNat_lt.mp quote, current.symm⟩
      epoch := ⟨record _ _ r.epochSat rfl epoch _ r.named.epoch _ _ (r.epochSat.exactSize Rec.Epoch.size rfl)
        (r.epochSat.tag 0 _ rfl), parent, unsettled, UInt64.lt_iff_toNat_lt.mp before⟩
      accounts := ⟨escrow, mint, token, r.named.token.symm.trans r.spl⟩
      escrow := ⟨?_, ?_, ?_⟩
      receipt := r.ownReceipt
      room := ⟨?_, ?_⟩ }
  · have all : d.metas.take 8 = d.metas := List.take_of_length_le (Nat.le_of_eq r.eight)
    unfold Attempt.Distinct
    rw [← all, show (d.metas.take 8).map TxAccMeta.key = List.ofFn x.key from r.saw.keys]
    exact r.distinct
  · change d.bidder.key ∈ d.sg
    exact r.named.bidder ▸ r.saw.signed r.bidderSat rfl
  · change metaIsWritable d.metas d.epoch.key = true
    exact r.named.epoch ▸ flag _ _ r.epochSat rfl
  · change metaIsWritable d.metas d.receipt.key = true
    exact r.named.receipt ▸ flag _ _ r.receiptSat rfl
  · change metaIsWritable d.metas d.escrow.key = true
    exact r.named.escrow ▸ flag _ _ r.escrowSat rfl
  · change (d.c.acctOrEmpty d.escrow.key).lamports ≠ 0
    exact r.named.escrow ▸ funded _ _ r.escrowSat rfl
  · change (d.c.acctOrEmpty d.escrow.key).owner = splTokenProgId
    rw [← r.named.escrow, ← r.saw.acct, ← r.spl]
    exact r.escrowSat.owner
  · change 165 ≤ (d.c.acctOrEmpty d.escrow.key).data.size
    have size := UInt64.le_iff_toNat_le.mp (r.escrowSat.minSize (by decide))
    rw [r.data, r.named.escrow] at size
    exact Nat.le_trans size (by
      rw [UInt64.toNat_ofNat']
      exact Nat.mod_le _ _)
  · have total := r.checks.total
    have room := r.checks.room
    rw [r.epochData, sent] at total
    rw [r.epochData] at room
    change (byteArrayReadU64 d.epoch.old.data Rec.Epoch.totalBidsOff.toNat).toNat + d.amount +
      (byteArrayReadU64 d.epoch.old.data Rec.Epoch.virtBidsOff.toNat).toNat < 2 ^ 64
    omega
  · have counted := r.checks.counted
    rw [r.receiptData, sent] at counted
    have old : (if byteArrayReadU32 d.receipt.old.data 0 = 0 then 0
        else (byteArrayReadU64 d.receipt.old.data Rec.Bid.amountOff.toNat).toNat) = d.bidSoFar := rfl
    rw [old] at counted
    rw [← counted]
    exact UInt64.toNat_lt _

/-- A call with another number of accounts than eight is refused. -/
private theorem eightOnly : Call.ExactlyThisManyAccounts := by
  intro d ok
  obtain ⟨st, post, same, stack, now, time, none, caller, privileges, lens, rent, policy, unlinked, run, after,
    recorded⟩ := d.ran ok
  rw [dispatch_eq d.fits same d.opcode.1 d.opcode.2] at run
  exact (RanCalling.exactly d.fits
    ⟨st, post, same, stack, now, time, none, caller, privileges, lens, rent, policy, unlinked, run, after, recorded⟩
    (by decide)).1

theorem onlyIf : OnlyIf := ⟨allowed, eightOnly⟩

theorem paysTheEscrow : PaysTheEscrow := by
  intro d ok
  obtain ⟨x, a, b, r⟩ := ran d ok
  have paid := r.paid
  rw [r.named.token, r.named.source, r.named.mint, r.named.escrow, r.named.bidder, r.amount, r.decimals] at paid
  exact paid

theorem tokensArrive : TokensArrive := by
  intro d ok
  obtain ⟨x, a, b, r⟩ := ran d ok
  have moved := r.moved
  rw [r.named.mint, r.named.source, r.named.escrow, r.named.bidder, r.amount] at moved
  exact moved

theorem countsTheBid : CountsTheBid := by
  intro d ok
  have A := allowed d ok
  obtain ⟨x, a, b, r⟩ := ran d ok
  obtain ⟨epoch, eBefore, eOwner, eAfter⟩ := r.epochAfter
  obtain ⟨receipt, rBefore, rOwner, rAfter⟩ := r.receiptAfter
  have eSize : epoch.data.size = 112 := eBefore ▸ r.epochSize
  have rSize : receipt.data.size = 120 := rBefore ▸ r.receiptSize
  have eFunded : epoch.lamports ≠ 0 := eBefore ▸ A.epoch.1.1
  have rFunded : receipt.lamports ≠ 0 := by
    rw [← rBefore]
    rcases A.receipt with ⟨record, _⟩ | ⟨record, _⟩
    all_goals exact record.1
  have eNew : d.epoch.new = d.committed.acctOrEmpty d.epoch.key :=
    d.after_acct ok (.inl (by
      change (d.committed.acctOrEmpty d.epoch.key).lamports ≠ 0
      rw [eAfter]
      exact eFunded))
  have rNew : d.receipt.new = d.committed.acctOrEmpty d.receipt.key :=
    d.after_acct ok (.inl (by
      change (d.committed.acctOrEmpty d.receipt.key).lamports ≠ 0
      rw [rAfter]
      exact rFunded))
  have eData : d.epoch.new.data = patched epoch.data [(Rec.Epoch.totalBidsOff, b.total)] := by rw [eNew, eAfter]
  have rData : d.receipt.new.data = receiptNow d := congrArg ChainAcct.data rNew
  have sent : (byteArrayReadU64 x.ix 1).toNat = d.amount := by
    rw [r.saw.data]
    rfl
  have totals := r.checks.total
  have counted := r.checks.counted
  rw [r.epochData, sent] at totals
  rw [r.receiptData, sent] at counted
  have total : b.total = UInt64.ofNat (d.epoch.before.totalBids.toNat + d.amount) := by
    change _ = UInt64.ofNat ((byteArrayReadU64 d.epoch.old.data Rec.Epoch.totalBidsOff.toNat).toNat + d.amount)
    rw [← totals, UInt64.ofNat_toNat]
  have mine : b.counted = UInt64.ofNat (d.bidSoFar + d.amount) := by
    have old : (if byteArrayReadU32 d.receipt.old.data 0 = 0 then 0
        else (byteArrayReadU64 d.receipt.old.data Rec.Bid.amountOff.toNat).toNat) = d.bidSoFar := rfl
    rw [old] at counted
    rw [← counted, UInt64.ofNat_toNat]
  obtain ⟨cfg, epochKey, bidder, epochId, head⟩ := r.keyFields
  have keep : ∀ i, i < 64 ∨ 72 ≤ i →
      byteArrayRead (patched epoch.data [(Rec.Epoch.totalBidsOff, b.total)]) i = byteArrayRead epoch.data i := by
    intro i out
    refine byte_patched_outside _ _ fun word listed => ?_
    obtain rfl := List.mem_singleton.mp listed
    change i < 64 ∨ 64 + 8 ≤ i
    omega
  have outside : ∀ {o w : Nat}, o + w ≤ 64 ∨ 72 ≤ o → ∀ i < w,
      byteArrayRead (patched epoch.data [(Rec.Epoch.totalBidsOff, b.total)]) (o + i) =
        byteArrayRead epoch.data (o + i) := fun {o w} out i lt => keep _ (by omega)
  have stored : byteArrayReadU64 (patched epoch.data [(Rec.Epoch.totalBidsOff, b.total)]) 64 = b.total := by
    refine Contract.byteArrayReadU64_patch_u64 ?_
    rw [eSize]
    decide
  have magic : byteArrayReadU32 (receiptNow d) 0 = Rec.Bid.marker := by
    have word := r.receiptRead 0 _ (List.mem_cons_self ..)
    refine (byteArrayReadU32_eq_u64_toUInt32 _ _).trans ((congrArg UInt64.toUInt32 word).trans ?_)
    rw [r.aUnused]
    by_cases blank : d.blank
    · rw [show (byteArrayReadU32 d.receipt.old.data 0 == 0) = true from beq_iff_eq.mpr blank]
      rfl
    · rw [show (byteArrayReadU32 d.receipt.old.data 0 == 0) = false from beq_eq_false_iff_ne.mpr blank]
      rw [head]
      exact ((byteArrayReadU32_eq_u64_toUInt32 _ _).symm).trans (r.oldReceipt blank).1
  refine ⟨?_, ⟨rBefore ▸ rFunded, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ?_, ⟨A.epoch.1.1, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩⟩
  · change Rec.Bid.readBytes d.receipt.new.data = _
    rw [rData]
    unfold Rec.Bid.readBytes
    rw [Rec.Bid.mk.injEq]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · exact (r.receiptKey Rec.Bid.cfgOff a.configKey (by simp [receiptWords, Rec.Bid.cfgOff])
        (by simp [receiptWords, Rec.Bid.cfgOff]) (by simp [receiptWords, Rec.Bid.cfgOff])
        (by simp [receiptWords, Rec.Bid.cfgOff]) rfl rfl rfl).trans cfg
    · exact (r.receiptKey Rec.Bid.epochAccOff a.epochKey (by simp [receiptWords, Rec.Bid.epochAccOff])
        (by simp [receiptWords, Rec.Bid.epochAccOff]) (by simp [receiptWords, Rec.Bid.epochAccOff])
        (by simp [receiptWords, Rec.Bid.epochAccOff]) rfl rfl rfl).trans epochKey
    · exact (r.receiptKey Rec.Bid.bidderOff a.bidderKey (by simp [receiptWords, Rec.Bid.bidderOff])
        (by simp [receiptWords, Rec.Bid.bidderOff]) (by simp [receiptWords, Rec.Bid.bidderOff])
        (by simp [receiptWords, Rec.Bid.bidderOff]) rfl rfl rfl).trans bidder
    · exact (r.receiptRead Rec.Bid.epochIdOff a.epochId (by simp [receiptWords, Rec.Bid.epochIdOff])).trans epochId
    · exact (r.receiptRead Rec.Bid.amountOff b.counted (by simp [receiptWords, Rec.Bid.amountOff])).trans mine
  · rw [rNew, rAfter, rBefore]
  · rw [rData, rBefore]
    unfold receiptNow
    rw [rAfter]
    exact patched_size ..
  · rw [rNew, rAfter]
    exact rFunded
  · rw [rNew, rAfter]
    exact rOwner
  · rw [rNew, rAfter]
    exact (patched_size ..).trans rSize
  · rw [rData]
    exact magic
  · change Rec.Epoch.readBytes d.epoch.new.data = _
    rw [eData, show d.epoch.before = Rec.Epoch.readBytes epoch.data by rw [← eBefore]; rfl]
    unfold Rec.Epoch.readBytes
    rw [Rec.Epoch.mk.injEq]
    refine ⟨outside (o := 4) (w := 1) (by omega) 0 (by omega), outside (o := 5) (w := 1) (by omega) 0 (by omega),
      MemBytes.byteArrayReadU16_congr (outside (o := 6) (w := 2) (by omega)),
      MemBytes.byteArrayReadPubkey_congr (outside (by decide)),
      MemBytes.byteArrayReadU64_congr (outside (by decide)),
      MemBytes.byteArrayReadU64_congr (outside (by decide)),
      MemBytes.byteArrayReadU64_congr (outside (by decide)),
      ?_, MemBytes.byteArrayReadU64_congr (outside (by decide)),
      MemBytes.byteArrayReadU64_congr (outside (by decide)),
      MemBytes.byteArrayReadU64_congr (outside (by decide)),
      MemBytes.byteArrayReadU64_congr (outside (by decide)),
      MemBytes.byteArrayReadU64_congr (outside (by decide))⟩
    change byteArrayReadU64 (patched epoch.data [(Rec.Epoch.totalBidsOff, b.total)]) 64 = _
    rw [stored, total, show d.epoch.before = Rec.Epoch.readBytes epoch.data by rw [← eBefore]; rfl]
    rfl
  · rw [eNew, eAfter, eBefore]
  · rw [eData, eBefore]
    exact patched_size ..
  · rw [eNew, eAfter]
    exact eFunded
  · rw [eNew, eAfter]
    exact eOwner
  · rw [eNew, eAfter]
    exact (patched_size ..).trans eSize
  · rw [eData]
    have tag := A.epoch.1.2.2.2
    change byteArrayReadU32 d.epoch.old.data 0 = _ at tag
    rw [eBefore] at tag
    exact (MemBytes.byteArrayReadU32_congr (outside (o := 0) (w := 4) (by omega))).trans tag

theorem nothingElseChanges : NothingElseChanges := by
  intro d ok k out
  obtain ⟨x, a, b, r⟩ := ran d ok
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at out
  refine r.wrote.others k ?_ ?_
  · simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false, not_or, r.named.epoch,
      r.named.receipt]
    exact ⟨out.1, out.2.1⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or, r.named.source, r.named.escrow]
    exact ⟨out.2.2.1, out.2.2.2⟩

theorem all : Promises :=
  ⟨onlyIf, works, paysTheEscrow, tokensArrive, countsTheBid, nothingElseChanges⟩

end Percolator.Reward.Proofs.SubmitBid
