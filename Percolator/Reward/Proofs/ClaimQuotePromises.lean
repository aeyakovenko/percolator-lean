import Percolator.Reward.Proofs.ClaimQuoteRun
import Percolator.Reward.Proofs.StartEpochPromises

/-!
# Percolator.Reward.Proofs.ClaimQuotePromises

Op 4 `ClaimQuote`: proofs of the promises in `Audit/ClaimQuote.lean`.
-/
set_option autoImplicit false

namespace Percolator.Reward.Proofs.ClaimQuote

open LeanSVM LeanSVM.Verify LeanSVM.Verify.VerifiedHandler LeanSVM.Verify.CallRecord
open LeanSVM.Verify.HandlerContract LeanSVM.Verify.HandlerContract.Contract
open LeanSVM.Verify.ConstructiveChainAuto LeanSVM.Verify.HandlerCpiWriteback
open Percolator Percolator.RewardModule Percolator.Reward.Handlers Percolator.Reward.Records
open Percolator.Reward.Audit.ClaimQuote
open Percolator.Reward.Proofs.SubmitBid (patched afterWrites_eq patched_size byte_patched_outside word_patched
  byte_of_word)
open Percolator.Reward.Proofs.StartEpoch (ofNat_eq_iff)

variable {d : Call} {x : Query.Inputs (Fin 9)} {a : ClaimRead} {b : ClaimPlan}

theorem Ran.data (r : Ran d x a b) (i : Fin 9) : (x.acct i).data = (d.c.acctOrEmpty (x.key i)).data :=
  congrArg ChainAcct.data (r.saw.acct i)

theorem Ran.configSat (r : Ran d x a b) : AccountSpec.Sat x Claim.config ((claimQuote 0).specs[0]'(by decide)).2 :=
  r.sat ((claimQuote 0).specs[0]'(by decide)) (List.getElem_mem (by
    show _ < (claimQuote 0).specs.length
    decide))

theorem Ran.epochSat (r : Ran d x a b) : AccountSpec.Sat x Claim.epoch ((claimQuote 0).specs[1]'(by decide)).2 :=
  r.sat ((claimQuote 0).specs[1]'(by decide)) (List.getElem_mem (by
    show _ < (claimQuote 0).specs.length
    decide))

theorem Ran.receiptSat (r : Ran d x a b) : AccountSpec.Sat x Claim.receipt ((claimQuote 0).specs[2]'(by decide)).2 :=
  r.sat ((claimQuote 0).specs[2]'(by decide)) (List.getElem_mem (by
    show _ < (claimQuote 0).specs.length
    decide))

theorem Ran.bidderSat (r : Ran d x a b) : AccountSpec.Sat x Claim.bidder ((claimQuote 0).specs[3]'(by decide)).2 :=
  r.sat ((claimQuote 0).specs[3]'(by decide)) (List.getElem_mem (by
    show _ < (claimQuote 0).specs.length
    decide))

theorem Ran.vaultSat (r : Ran d x a b) : AccountSpec.Sat x Claim.vault ((claimQuote 0).specs[4]'(by decide)).2 :=
  r.sat ((claimQuote 0).specs[4]'(by decide)) (List.getElem_mem (by
    show _ < (claimQuote 0).specs.length
    decide))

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

/-- A written record of the program: the same account, with the words in its data. -/
theorem Ran.written (r : Ran d x a b) {i : Fin 9} {spec : AccountSpec (Fin 9)} (sat : spec.Sat x i)
    (program : spec.owner = .program) {words : Contract.Words}
    (listed : (x.key i, words) ∈ [(x.key Claim.config, (claimConfigWrites b).words),
      (x.key Claim.receipt, claimReceiptWrites.words)])
    (notCalled : i ∉ [Claim.vault, Claim.bidderTok]) :
    ∃ old, d.c.accts (x.key i) = some old ∧ d.c.acctOrEmpty (x.key i) = old ∧
      d.after.accts (x.key i) = some { old with data := patched old.data words } := by
  obtain ⟨old, found, same, _, _⟩ := r.saw.account sat program
  have free : x.key i ∉ (if b.pay != 0 then [x.key Claim.vault, x.key Claim.bidderTok] else []) := by
    split
    · intro listed_
      apply notCalled
      simp only [List.mem_cons, List.not_mem_nil, or_false] at listed_ ⊢
      exact listed_.imp (fun h => r.injective h) (fun h => r.injective h)
    · exact List.not_mem_nil
  have after := r.wrote.written _ listed free old found
  rw [afterWrites_eq] at after
  exact ⟨old, found, (r.saw.acct i).symm.trans same, after⟩

theorem Ran.configData (r : Ran d x a b) : (x.acct Claim.config).data = d.cfgData d.c := by
  rw [r.data, r.named.config]
  rfl

theorem Ran.epochData (r : Ran d x a b) : (x.acct Claim.epoch).data = d.epochData := by
  rw [r.data, r.named.epoch]
  rfl

theorem Ran.receiptData (r : Ran d x a b) : (x.acct Claim.receipt).data = d.receiptData d.c := by
  rw [r.data, r.named.receipt]
  rfl

theorem Ran.fields (r : Ran d x a b) : a.pot = epQuotePot d.epochData ∧ a.total = epTotalBids d.epochData ∧
    a.virtBids = epVirtBids d.epochData ∧ a.bid = bidAmount (d.receiptData d.c) ∧
    a.pending = rewPending (d.cfgData d.c) ∧
    a.decimals = byteArrayRead (d.cfgData d.c) RewOff.quoteDecimals.toNat := by
  rw [r.read.read]
  dsimp only
  rw [r.configData, r.epochData, r.receiptData]
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem Ran.pay (r : Ran d x a b) : b.pay.toNat = d.pay := by
  obtain ⟨pot, total, virt, bid, _⟩ := r.fields
  rw [r.priced.pay, pot, total, virt, bid]
  rfl

theorem Ran.paidSome (r : Ran d x a b) : (b.pay != 0) = true ↔ d.pay ≠ 0 := by
  rw [bne_iff_ne, ← r.pay]
  exact not_congr UInt64.toNat_inj.symm

def configWords (b : ClaimPlan) : Contract.Words := [(376, b.pending)]

def receiptWords : Contract.Words := claimReceiptWrites.words

theorem Ran.configAfter (r : Ran d x a b) :
    d.cfgData d.after = patched (d.cfgData d.c) (configWords b) ∧ (d.cfgData d.c).size = 408 := by
  have words : (claimConfigWrites b).words = configWords b := rfl
  obtain ⟨old, _, before, after⟩ := r.written r.configSat rfl
    (by
      rw [words]
      exact List.mem_cons_self ..) (by decide)
  rw [r.named.config] at before after
  have now : d.cfgData d.after = patched old.data (configWords b) := by
    unfold Call.cfgData Chain.acctOrEmpty
    rw [after]
  refine ⟨by rw [now, ← before]; rfl, ?_⟩
  have exact_ := r.configSat.exactSize RewOff.size rfl
  rw [r.configData] at exact_
  exact (ofNat_eq_iff (Nat.lt_of_le_of_lt (Nat.le_add_right _ _) (d.fits.2.1 d.config (by simp)))).mp exact_

theorem Ran.receiptAfter (r : Ran d x a b) :
    d.receiptData d.after = patched (d.receiptData d.c) receiptWords ∧ (d.receiptData d.c).size = 120 := by
  obtain ⟨old, _, before, after⟩ := r.written r.receiptSat rfl
    (List.mem_cons_of_mem _ (List.mem_cons_self ..)) (by decide)
  rw [r.named.receipt] at before after
  have now : d.receiptData d.after = patched old.data receiptWords := by
    unfold Call.receiptData Chain.acctOrEmpty
    rw [after]
    rfl
  refine ⟨by rw [now, ← before]; rfl, ?_⟩
  have exact_ := r.receiptSat.exactSize BidOff.size rfl
  rw [r.receiptData] at exact_
  exact (ofNat_eq_iff (Nat.lt_of_le_of_lt (Nat.le_add_right _ _) (d.fits.2.1 d.receipt (by simp)))).mp exact_

/-- A closed receipt: the mark, then zeros. -/
def closed : ByteArray := ⟨⟨u64ToLeBytes MAGIC_CLOSED.toUInt64 ++ List.replicate 112 0⟩⟩

theorem closed_bytes : ∀ i, i < 120 → 4 ≤ i → byteArrayRead closed i = 0 := by decide +kernel

theorem closed_words : ∀ w ∈ receiptWords, byteArrayReadU64 closed w.1.toNat = w.2 := by decide +kernel

theorem receipt_byte (data : ByteArray) (size : data.size = 120) {i : Nat} (hi : i < 120) :
    byteArrayRead (patched data receiptWords) i = byteArrayRead closed i := by
  have written : ∀ w ∈ receiptWords, byteArrayReadU64 (patched data receiptWords) w.1.toNat = w.2 := by
    refine word_patched data _ (by decide) fun w listed => ?_
    have bounds : ∀ w ∈ receiptWords, w.1.toNat + 8 ≤ 120 := by decide
    rw [size]
    exact bounds w listed
  have covered : ∀ i, i < 120 → ∃ w ∈ receiptWords, w.1.toNat = 8 * (i / 8) := by decide +kernel
  obtain ⟨w, listed, at_⟩ := covered i hi
  have closedSize : closed.size = 120 := rfl
  have off : 8 * (i / 8) + 8 ≤ 120 := by omega
  have same := byte_of_word (new := patched data receiptWords) (old := closed) (off := 8 * (i / 8))
    (by omega) (by rw [patched_size, size, closedSize]) (by omega)
    (by rw [← at_, written w listed, closed_words w listed]) (by omega) (k := i % 8) (Nat.mod_lt _ (by decide))
  rwa [Nat.div_add_mod] at same

theorem onlyTheBidder : OnlyTheBidder := by
  intro d ok
  obtain ⟨x, a, b, r⟩ := ran d ok
  have cfg : (x.acct Claim.config).owner = d.pid := by simpa using (r.configSat.owner).trans r.saw.program
  have epoch : (x.acct Claim.epoch).owner = d.pid := by simpa using (r.epochSat.owner).trans r.saw.program
  have receipt : (x.acct Claim.receipt).owner = d.pid := by simpa using (r.receiptSat.owner).trans r.saw.program
  refine ⟨r.named.bidder ▸ r.saw.signed r.bidderSat rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← r.named.config, ← r.saw.acct]
    exact cfg
  · rw [← r.configData]
    exact r.configSat.tag _ _ rfl
  · rw [← r.named.epoch, ← r.saw.acct]
    exact epoch
  · rw [← r.epochData]
    exact r.epochSat.tag _ _ rfl
  · rw [← r.named.config, ← r.epochData]
    exact r.read.parent
  · rw [← r.epochData]
    exact r.read.settled
  · rw [← r.named.receipt, ← r.saw.acct]
    exact receipt
  · rw [← r.receiptData]
    exact r.receiptSat.tag _ _ rfl
  · rw [← r.named.config, ← r.receiptData]
    exact r.read.reward
  · rw [← r.named.epoch, ← r.receiptData]
    exact r.read.epoch
  · rw [← r.named.bidder, ← r.receiptData]
    exact r.read.bidder
  · rw [← r.receiptData, ← r.epochData]
    exact r.read.number
  · rw [← r.named.vault, ← r.configData]
    exact r.read.vault
  · rw [← r.named.quoteMint, ← r.configData]
    exact r.read.mint
  · rw [← r.named.bidderTok, ← r.named.vault]
    exact r.read.apart

theorem paysTheShare : PaysTheShare := by
  intro d ok
  obtain ⟨x, a, b, r⟩ := ran d ok
  obtain ⟨_, _, _, _, _, decimals⟩ := r.fields
  split
  · next none =>
    exact r.silent fun some_ => (r.paidSome.mp some_) none
  · next some_ =>
    obtain ⟨call, token, moved⟩ := r.paid (r.paidSome.mpr some_)
    have amount : b.pay = UInt64.ofNat d.pay := by rw [← r.pay, UInt64.ofNat_toNat]
    rw [r.named.token, r.named.vault, r.named.quoteMint, r.named.bidderTok, r.named.authority, amount,
      decimals] at call
    rw [r.named.quoteMint, r.named.vault, r.named.bidderTok, r.named.authority, amount] at moved
    exact ⟨call, r.named.token.symm.trans token, moved⟩

theorem owesLess : OwesLess := by
  intro d ok
  obtain ⟨x, a, b, r⟩ := ran d ok
  obtain ⟨_, _, _, _, pending, _⟩ := r.fields
  obtain ⟨cfgAfter, cfgSize⟩ := r.configAfter
  have stored : rewPending (d.cfgData d.after) = b.pending := by
    rw [cfgAfter]
    refine word_patched _ _ ?_ (fun w listed => ?_) (376, b.pending) (List.mem_cons_self ..)
    · exact List.pairwise_singleton _ _
    · simp only [configWords, List.mem_cons, List.not_mem_nil, or_false] at listed
      subst listed
      rw [cfgSize]
      change 376 + 8 ≤ 408
      decide
  refine ⟨?_, by rw [cfgAfter, patched_size], fun i out => ?_⟩
  · rw [stored, ← r.pay, ← pending]
    exact r.priced.owed
  · rw [cfgAfter, byte_patched_outside]
    intro w listed
    simp only [configWords, List.mem_cons, List.not_mem_nil, or_false] at listed
    subst listed
    exact out

theorem closesTheReceipt : ClosesTheReceipt := by
  intro d ok
  obtain ⟨x, a, b, r⟩ := ran d ok
  obtain ⟨after, size⟩ := r.receiptAfter
  have size' : (d.receiptData d.after).size = 120 := by rw [after, patched_size, size]
  have mark : bidMagic (d.receiptData d.after) = MAGIC_CLOSED := by
    have word : byteArrayReadU64 (patched (d.receiptData d.c) receiptWords) 0 = MAGIC_CLOSED.toUInt64 := by
      have written : ∀ w ∈ receiptWords,
          byteArrayReadU64 (patched (d.receiptData d.c) receiptWords) w.1.toNat = w.2 := by
        refine word_patched _ _ (by decide) fun w listed => ?_
        have bounds : ∀ w ∈ receiptWords, w.1.toNat + 8 ≤ 120 := by decide
        rw [size]
        exact bounds w listed
      exact written (0, MAGIC_CLOSED.toUInt64) (List.mem_cons_self ..)
    change byteArrayReadU32 (d.receiptData d.after) 0 = MAGIC_CLOSED
    rw [after, byteArrayReadU32_eq_u64_toUInt32, word]
    decide
  refine ⟨mark, by rw [mark]; decide, size', fun i low high => ?_⟩
  rw [size'] at high
  rw [after, receipt_byte _ size high]
  exact closed_bytes i high low

theorem nothingElseChanges : NothingElseChanges := by
  intro d ok
  obtain ⟨x, a, b, r⟩ := ran d ok
  intro k notConfig notReceipt notCalled
  refine r.wrote.others k ?_ ?_
  · simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false, not_or, r.named.config,
      r.named.receipt]
    exact ⟨notConfig, notReceipt⟩
  · split
    · next yes =>
      rw [r.named.vault, r.named.bidderTok]
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
      exact notCalled (r.paidSome.mp yes)
    · exact List.not_mem_nil

theorem refusalChangesNothing : RefusalChangesNothing := by
  intro d refused
  change d.after.accts = d.c.accts
  change ¬ Contract.succeeded d.run = true at refused
  unfold Call.after executeChainIxWithCpi
  unfold Call.run at refused
  dsimp only
  cases h : Handlers.dispatch ACC_MEM_LO (serializeTxWithCpi d.c d.metas d.sg d.ix d.pid d.cpi) with
  | err e s => rfl
  | ok u post =>
    rw [h] at refused
    exact absurd rfl refused

theorem promises : Promises :=
  ⟨onlyTheBidder, paysTheShare, owesLess, closesTheReceipt, nothingElseChanges, refusalChangesNothing⟩

end Percolator.Reward.Proofs.ClaimQuote
