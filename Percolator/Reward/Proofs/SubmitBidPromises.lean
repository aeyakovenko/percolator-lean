import Percolator.Reward.Proofs.SubmitBidWrites

/-!
# Percolator.Reward.Proofs.SubmitBidPromises

Op 2 `SubmitBid`: proofs of promises in `Audit/SubmitBid.lean`.
-/
set_option autoImplicit false

namespace Percolator.Reward.Proofs.SubmitBid

open LeanSVM LeanSVM.Verify LeanSVM.Verify.VerifiedHandler LeanSVM.Verify.VerifiedCpiHandler
open LeanSVM.Verify.HandlerContract LeanSVM.Verify.ConstructiveChainAuto LeanSVM.Verify.HandlerCpiWriteback
open Percolator Percolator.RewardModule Percolator.Reward.Handlers Percolator.Reward.Records
open Percolator.Reward.Audit.SubmitBid

variable {d : Call} {x : Query.Inputs (Fin 8)} {a : BidRead} {b : BidPlan}

/-- The accounts the handler names are those of the call. -/
structure Keys (d : Call) (x : Query.Inputs (Fin 8)) : Prop where
  config : x.key Bid.config = d.config.key
  epoch : x.key Bid.epoch = d.epoch.key
  receipt : x.key Bid.receipt = d.receipt.key
  bidder : x.key Bid.bidder = d.bidder.key
  source : x.key Bid.source = d.source.key
  escrow : x.key Bid.escrow = d.escrow.key
  mint : x.key Bid.mint = d.mint.key
  token : x.key Bid.token = d.token.key

theorem Ran.named (r : Ran d x a b) : Keys d x := by
  have keys := r.keys
  simp only [List.ofFn_succ, List.ofFn_zero, List.cons.injEq, and_true] at keys
  obtain ⟨config, epoch, receipt, bidder, source, escrow, mint, token⟩ := keys
  exact ⟨config.symm, epoch.symm, receipt.symm, bidder.symm, source.symm, escrow.symm, mint.symm, token.symm⟩

theorem Ran.data (r : Ran d x a b) (i : Fin 8) : (x.acct i).data = (d.c.acctOrEmpty (x.key i)).data :=
  congrArg ChainAcct.data (r.saw.acct i)

theorem Ran.amount (r : Ran d x a b) : a.amount = d.sent := by
  rw [r.checks.read]
  exact congrArg (byteArrayReadU64 · 1) r.saw.data

theorem Ran.configSat (r : Ran d x a b) : AccountSpec.Sat x Bid.config (submitBid.specs[0]'(by decide)).2 :=
  r.sat (submitBid.specs[0]'(by decide)) (List.getElem_mem (by decide))

theorem Ran.epochSat (r : Ran d x a b) : AccountSpec.Sat x Bid.epoch (submitBid.specs[1]'(by decide)).2 :=
  r.sat (submitBid.specs[1]'(by decide)) (List.getElem_mem (by decide))

theorem Ran.receiptSat (r : Ran d x a b) : AccountSpec.Sat x Bid.receipt (submitBid.specs[2]'(by decide)).2 :=
  r.sat (submitBid.specs[2]'(by decide)) (List.getElem_mem (by decide))

theorem Ran.bidderSat (r : Ran d x a b) : AccountSpec.Sat x Bid.bidder (submitBid.specs[3]'(by decide)).2 :=
  r.sat (submitBid.specs[3]'(by decide)) (List.getElem_mem (by decide))

/-- The length of a passed account fits in a word, so the exact size of the spec is its size. -/
theorem size_of_exact {m : TxAccMeta} (listed : m ∈ d.metas) {n : UInt64}
    (exact_ : UInt64.ofNat (d.c.acctOrEmpty m.key).data.size = n) : (d.c.acctOrEmpty m.key).data.size = n.toNat := by
  have small := d.fits.2.1 m listed
  rw [← exact_, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]

theorem Ran.epochSize (r : Ran d x a b) : (d.c.acctOrEmpty d.epoch.key).data.size = 112 := by
  refine size_of_exact (d := d) (m := d.epoch) (List.mem_cons_of_mem _ (List.mem_cons_self ..))
    (n := EpochOff.size) ?_
  rw [← r.named.epoch, ← r.data]
  exact r.epochSat.exactSize _ rfl

theorem Ran.receiptSize (r : Ran d x a b) : (d.c.acctOrEmpty d.receipt.key).data.size = 120 := by
  refine size_of_exact (d := d) (m := d.receipt)
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))) (n := BidOff.size) ?_
  rw [← r.named.receipt, ← r.data]
  exact r.receiptSat.exactSize _ rfl

/-- A written account of the program: the same account, with the words in its data. -/
theorem Ran.written (r : Ran d x a b) {i : Fin 8} {spec : AccountSpec (Fin 8)} (sat : spec.Sat x i)
    (program : spec.owner = .program) {words : Contract.Words}
    (listed : (x.key i, words) ∈ [(x.key Bid.epoch, (submitBid.fields₁ a d.c.slot b).words),
      (x.key Bid.receipt, (submitBid.fields₂ a d.c.slot b).words)])
    (notSource : i ≠ Bid.source) (notEscrow : i ≠ Bid.escrow) :
    ∃ old, d.c.accts (x.key i) = some old ∧ old.owner = d.pid ∧ d.c.acctOrEmpty (x.key i) = old ∧
      d.after.accts (x.key i) = some { old with data := patched old.data words } := by
  obtain ⟨old, found, same, owner, _⟩ := r.saw.account sat program
  have free : x.key i ∉ [x.key Bid.source, x.key Bid.escrow] := by
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
    exact ⟨fun h => notSource (r.distinct h), fun h => notEscrow (r.distinct h)⟩
  have after := r.wrote.written _ listed free old found
  rw [afterWrites_eq] at after
  exact ⟨old, found, owner, (r.saw.acct i).symm.trans same, after⟩

theorem Ran.epochAfter (r : Ran d x a b) : ∃ old, d.c.accts d.epoch.key = some old ∧ old.owner = d.pid ∧
    d.c.acctOrEmpty d.epoch.key = old ∧
    d.after.accts d.epoch.key = some { old with data := patched old.data [(EpochOff.totalBids, b.total)] } :=
  r.named.epoch ▸ r.written r.epochSat rfl (List.mem_cons_self ..) (by decide) (by decide)

/-- The words written into the receipt. -/
def receiptWords (a : BidRead) (b : BidPlan) : Contract.Words :=
  [(0, if a.unused then MAGIC_BID.toUInt64 else a.head),
    (8, a.configKey.w0), (16, a.configKey.w1), (24, a.configKey.w2), (32, a.configKey.w3),
    (40, a.epochKey.w0), (48, a.epochKey.w1), (56, a.epochKey.w2), (64, a.epochKey.w3),
    (72, a.bidderKey.w0), (80, a.bidderKey.w1), (88, a.bidderKey.w2), (96, a.bidderKey.w3),
    (104, a.epochId), (112, b.counted)]

theorem Ran.receiptAfter (r : Ran d x a b) : ∃ old, d.c.accts d.receipt.key = some old ∧ old.owner = d.pid ∧
    d.c.acctOrEmpty d.receipt.key = old ∧
    d.after.accts d.receipt.key = some { old with data := patched old.data (receiptWords a b) } := by
  have words : (submitBid.fields₂ a d.c.slot b).words = receiptWords a b := rfl
  exact r.named.receipt ▸ r.written r.receiptSat rfl
    (words ▸ List.mem_cons_of_mem _ (List.mem_cons_self ..)) (by decide) (by decide)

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

theorem Ran.receiptRead (r : Ran d x a b) (off : UInt64) (v : UInt64) (listed : (off, v) ∈ receiptWords a b) :
    byteArrayReadU64 (d.receiptData d.after) off.toNat = v := by
  obtain ⟨old, _, _, before, after⟩ := r.receiptAfter
  have now : d.receiptData d.after = patched old.data (receiptWords a b) := by
    unfold Call.receiptData Chain.acctOrEmpty
    rw [after]
  rw [now]
  exact receipt_word old.data (before ▸ r.receiptSize) a b (off, v) listed

theorem Ran.receiptKey (r : Ran d x a b) (off : UInt64) (key : Pubkey)
    (w0 : (off, key.w0) ∈ receiptWords a b) (w1 : (off + 8, key.w1) ∈ receiptWords a b)
    (w2 : (off + 16, key.w2) ∈ receiptWords a b) (w3 : (off + 24, key.w3) ∈ receiptWords a b)
    (h1 : (off + 8).toNat = off.toNat + 8) (h2 : (off + 16).toNat = off.toNat + 16)
    (h3 : (off + 24).toNat = off.toNat + 24) : byteArrayReadPubkey (d.receiptData d.after) off.toNat = key := by
  unfold byteArrayReadPubkey
  rw [r.receiptRead _ _ w0, ← h1, r.receiptRead _ _ w1, ← h2, r.receiptRead _ _ w2, ← h3, r.receiptRead _ _ w3]

/-- What the receipt held before is what the checks read. -/
theorem Ran.oldReceipt (r : Ran d x a b) (used : ¬ d.unused) :
    let old := d.receiptData d.c
    bidMagic old = MAGIC_BID ∧ bidCfg old = d.config.key ∧ bidEpochAcc old = d.epoch.key ∧
      bidBidder old = d.bidder.key ∧ bidEpochId old = epEpochId (d.epochData d.c) := by
  have checks := r.checks.receipt
  simp only [r.data, r.named.config, r.named.epoch, r.named.receipt, r.named.bidder] at checks
  rw [ite_eq_right (show byteArrayReadU32 (d.c.acctOrEmpty d.receipt.key).data BidOff.magic.toNat ≠ 0 from used)]
    at checks
  exact checks

theorem Ran.aMagic (r : Ran d x a b) : a.unused = (bidMagic (d.receiptData d.c) == 0) := by
  rw [r.checks.read]
  dsimp only
  rw [r.data, r.named.receipt]
  rfl

theorem Ran.keyFields (r : Ran d x a b) :
    a.configKey = d.config.key ∧ a.epochKey = d.epoch.key ∧ a.bidderKey = d.bidder.key ∧
      a.epochId = epEpochId (d.epochData d.c) ∧
      a.head = byteArrayReadU64 (d.receiptData d.c) BidOff.magic.toNat ∧
      a.counted = byteArrayReadU64 (d.receiptData d.c) BidOff.amount.toNat := by
  rw [r.checks.read]
  dsimp only
  simp only [r.data, r.named.config, r.named.epoch, r.named.receipt, r.named.bidder]
  repeat' apply And.intro
  all_goals first
    | trivial
    | rfl

theorem inTheSignersName : InTheSignersName := by
  intro d ok
  obtain ⟨x, a, b, r⟩ := ran d ok
  have signed : d.bidder.key ∈ d.sg := r.named.bidder ▸ r.saw.signed r.bidderSat rfl
  obtain ⟨old, _, owner, before, _⟩ := r.receiptAfter
  obtain ⟨cfg, epoch, bidder, epochId, head, _⟩ := r.keyFields
  have magic : bidMagic (d.receiptData d.after) = MAGIC_BID := by
    have word := r.receiptRead 0 _ (List.mem_cons_self ..)
    refine (byteArrayReadU32_eq_u64_toUInt32 _ _).trans ((congrArg UInt64.toUInt32 word).trans ?_)
    rw [r.aMagic]
    by_cases unused : d.unused
    · rw [show (bidMagic (d.receiptData d.c) == 0) = true from beq_iff_eq.mpr unused]
      rfl
    · rw [show (bidMagic (d.receiptData d.c) == 0) = false from beq_eq_false_iff_ne.mpr unused]
      rw [head]
      exact ((byteArrayReadU32_eq_u64_toUInt32 _ _).symm).trans (r.oldReceipt unused).1
  refine ⟨signed, before ▸ owner, magic, ?_, ?_, ?_, ?_, fun unused => ?_, r.oldReceipt⟩
  · exact (r.receiptKey BidOff.cfg a.configKey (by simp [receiptWords, BidOff.cfg])
      (by simp [receiptWords, BidOff.cfg]) (by simp [receiptWords, BidOff.cfg]) (by simp [receiptWords, BidOff.cfg])
      rfl rfl rfl).trans cfg
  · exact (r.receiptKey BidOff.epochAcc a.epochKey (by simp [receiptWords, BidOff.epochAcc])
      (by simp [receiptWords, BidOff.epochAcc]) (by simp [receiptWords, BidOff.epochAcc])
      (by simp [receiptWords, BidOff.epochAcc]) rfl rfl rfl).trans epoch
  · exact (r.receiptKey BidOff.bidder a.bidderKey (by simp [receiptWords, BidOff.bidder])
      (by simp [receiptWords, BidOff.bidder]) (by simp [receiptWords, BidOff.bidder])
      (by simp [receiptWords, BidOff.bidder]) rfl rfl rfl).trans bidder
  · exact (r.receiptRead BidOff.epochId a.epochId (by simp [receiptWords, BidOff.epochId])).trans epochId
  · have checks := r.checks.receipt
    simp only [r.data, r.named.receipt] at checks
    rw [ite_eq_left (show byteArrayReadU32 (d.c.acctOrEmpty d.receipt.key).data BidOff.magic.toNat = 0 from unused)]
      at checks
    rw [r.saw.signer, r.named.receipt] at checks
    exact of_decide_eq_true checks

theorem onlyWhileOpen : OnlyWhileOpen := by
  intro d ok
  obtain ⟨x, a, b, r⟩ := ran d ok
  have config := r.configSat
  have epoch := r.epochSat
  have checks := r.checks
  have cOwner : (x.acct Bid.config).owner = x.pid := config.owner
  have eOwner : (x.acct Bid.epoch).owner = x.pid := epoch.owner
  have cTag := config.tag _ _ rfl
  have eTag := epoch.tag _ _ rfl
  have current := checks.current
  have parent := checks.parent
  have unsettled := checks.unsettled
  have before := checks.before
  rw [r.saw.acct, r.saw.program, r.named.config] at cOwner
  rw [r.saw.acct, r.saw.program, r.named.epoch] at eOwner
  rw [r.data, r.named.config] at cTag current
  rw [r.data, r.named.epoch] at eTag parent unsettled before
  rw [r.named.epoch] at current
  rw [r.named.config] at parent
  exact ⟨cOwner, cTag, eOwner, eTag, parent, current.symm, unsettled, before⟩

theorem paysTheEscrow : PaysTheEscrow := by
  intro d ok
  obtain ⟨x, a, b, r⟩ := ran d ok
  have positive := r.checks.positive
  have escrow := r.checks.escrow
  have mint := r.checks.mint
  have token := r.checks.token
  rw [r.saw.data] at positive
  rw [r.data, r.named.config, r.named.escrow] at escrow
  rw [r.data, r.named.config, r.named.mint] at mint
  rw [r.data, r.named.config, r.named.token] at token
  have moved := r.moved
  rw [r.named.mint, r.named.source, r.named.escrow, r.named.bidder, r.amount] at moved
  refine ⟨UInt64.lt_iff_toNat_lt.mp positive, escrow, mint, token, r.named.token ▸ r.spl, fun same => ?_, moved⟩
  rw [← r.named.source, ← r.named.escrow] at same
  exact absurd (r.distinct same) (by decide)

theorem paysWithTheBiddersTokens : PaysWithTheBiddersTokens := by
  intro d ok
  obtain ⟨x, a, b, r⟩ := ran d ok
  have moved := r.moved
  rw [r.named.mint, r.named.source, r.named.escrow, r.named.bidder, r.amount] at moved
  exact moved.allowed

theorem countedOnce : CountedOnce := by
  intro d ok
  obtain ⟨x, a, b, r⟩ := ran d ok
  obtain ⟨epoch, eFound, _, eBefore, eAfter⟩ := r.epochAfter
  obtain ⟨receipt, rFound, _, rBefore, rAfter⟩ := r.receiptAfter
  have eSize : epoch.data.size = 112 := eBefore ▸ r.epochSize
  have rSize : receipt.data.size = 120 := rBefore ▸ r.receiptSize
  have eData : d.epochData d.c = epoch.data := congrArg ChainAcct.data eBefore
  have rData : d.receiptData d.c = receipt.data := congrArg ChainAcct.data rBefore
  have eNow : d.epochData d.after = patched epoch.data [(EpochOff.totalBids, b.total)] := by
    unfold Call.epochData Chain.acctOrEmpty
    rw [eAfter]
  have total : epTotalBids (d.epochData d.after) = b.total := by
    rw [eNow]
    refine Contract.byteArrayReadU64_patch_u64 ?_
    rw [eSize]
    decide
  have amount : bidAmount (d.receiptData d.after) = b.counted :=
    r.receiptRead BidOff.amount b.counted (by simp [receiptWords, BidOff.amount])
  have sent : (byteArrayReadU64 x.ix 1).toNat = d.amount := by
    rw [r.saw.data]
    rfl
  have totals := r.checks.total
  have room := r.checks.room
  have counted := r.checks.counted
  rw [r.data, r.named.epoch, sent] at totals
  rw [r.data, r.named.epoch] at room
  simp only [r.data, r.named.receipt, sent] at counted
  refine ⟨?_, ?_, ?_, ⟨epoch, _, eFound, eAfter, patched_size _ _, fun i out => ?_⟩,
    ⟨receipt, _, rFound, rAfter, patched_size _ _, fun i out => ?_⟩⟩
  · rw [amount]
    exact counted
  · rw [total]
    exact totals
  · rw [total]
    exact room
  · refine byte_patched_outside _ _ fun word listed => ?_
    obtain rfl := List.mem_singleton.mp listed
    exact out
  by_cases beyond : 120 ≤ i
  · unfold byteArrayRead
    rw [dite_eq_right (by rw [patched_size]; omega), dite_eq_right (by omega)]
  have used : bidMagic (d.receiptData d.c) ≠ 0 := fun unused => by
    rw [ite_eq_left unused] at out
    have : BidOff.size.toNat = 120 := rfl
    omega
  rw [ite_eq_right used] at out
  have below : i < 112 := by
    have : BidOff.amount.toNat = 112 := rfl
    have : BidOff.size.toNat = 120 := rfl
    omega
  -- the other words are written back as they were
  obtain ⟨magic, cfg, epochAcc, bidder, epochId⟩ := r.oldReceipt used
  obtain ⟨aCfg, aEpoch, aBidder, aId, aHead, _⟩ := r.keyFields
  have notUnused : a.unused = false := r.aMagic.trans (beq_eq_false_iff_ne.mpr used)
  have idSame : a.epochId = byteArrayReadU64 receipt.data 104 := by
    rw [aId, ← epochId, rData]
    rfl
  rw [← aCfg, rData] at cfg
  rw [← aEpoch, rData] at epochAcc
  rw [← aBidder, rData] at bidder
  have kept : ∀ word ∈ receiptWords a b, word.1.toNat < 112 → word.2 = byteArrayReadU64 receipt.data word.1.toNat := by
    intro word listed low
    simp only [receiptWords, List.mem_cons, List.not_mem_nil, or_false] at listed
    rcases listed with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rw [notUnused]
      exact aHead.trans (by rw [rData]; rfl)
    all_goals first
      | exact (congrArg Pubkey.w0 cfg).symm
      | exact (congrArg Pubkey.w1 cfg).symm
      | exact (congrArg Pubkey.w2 cfg).symm
      | exact (congrArg Pubkey.w3 cfg).symm
      | exact (congrArg Pubkey.w0 epochAcc).symm
      | exact (congrArg Pubkey.w1 epochAcc).symm
      | exact (congrArg Pubkey.w2 epochAcc).symm
      | exact (congrArg Pubkey.w3 epochAcc).symm
      | exact (congrArg Pubkey.w0 bidder).symm
      | exact (congrArg Pubkey.w1 bidder).symm
      | exact (congrArg Pubkey.w2 bidder).symm
      | exact (congrArg Pubkey.w3 bidder).symm
      | exact idSame
      | exact absurd low (Nat.lt_irrefl 112)
  have word : ∃ v, (UInt64.ofNat (8 * (i / 8)), v) ∈ receiptWords a b := by
    have : i / 8 < 14 := by omega
    generalize i / 8 = n at this
    match n, this with
    | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ | 8, _ | 9, _ | 10, _ | 11, _ | 12, _ | 13, _ =>
      exact ⟨_, by
        unfold receiptWords
        repeat' first
          | exact List.mem_cons_self ..
          | apply List.mem_cons_of_mem⟩
  obtain ⟨v, listed⟩ := word
  have offNat : (UInt64.ofNat (8 * (i / 8))).toNat = 8 * (i / 8) := by
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
  have read := receipt_word receipt.data rSize a b (UInt64.ofNat (8 * (i / 8)), v) listed
  have old := kept (UInt64.ofNat (8 * (i / 8)), v) listed (by
    change (UInt64.ofNat (8 * (i / 8))).toNat < 112
    rw [offNat]
    omega)
  dsimp only at read old
  rw [offNat] at read old
  have split : i = 8 * (i / 8) + i % 8 := (Nat.div_add_mod i 8).symm
  rw [split]
  exact byte_of_word (by omega) (patched_size _ _) (by omega) (read.trans old) (by omega) (Nat.mod_lt _ (by decide))

theorem nothingElseChanges : NothingElseChanges := by
  intro d ok k out
  obtain ⟨x, a, b, r⟩ := ran d ok
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at out
  have unwritten : k ∉ [(x.key Bid.epoch, (submitBid.fields₁ a d.c.slot b).words),
      (x.key Bid.receipt, (submitBid.fields₂ a d.c.slot b).words)].map Prod.fst := by
    simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false, not_or, r.named.epoch,
      r.named.receipt]
    exact ⟨out.1, out.2.1⟩
  have free : k ∉ [x.key Bid.source, x.key Bid.escrow] := by
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or, r.named.source, r.named.escrow]
    exact ⟨out.2.2.1, out.2.2.2⟩
  exact ⟨fun acct found => r.wrote.kept k acct found unwritten free, r.wrote.others k unwritten free⟩

theorem refusalChangesNothing : RefusalChangesNothing := by
  intro d refused
  change ¬ Contract.succeeded
    (Handlers.dispatch ACC_MEM_LO (serializeTxWithCpi d.c d.metas d.sg d.ix d.pid d.cpi)) = true at refused
  unfold Call.after executeChainIxWithCpi
  dsimp only
  cases h : Handlers.dispatch ACC_MEM_LO (serializeTxWithCpi d.c d.metas d.sg d.ix d.pid d.cpi) with
  | ok u post =>
    rw [h] at refused
    exact (refused rfl).elim
  | err e s => rfl

theorem nothingLeftOut : NothingLeftOut := by
  intro d ok
  obtain ⟨x, a, b, r⟩ := ran d ok
  exact ⟨r.noMore, r.long⟩

end Percolator.Reward.Proofs.SubmitBid
