import Percolator.Reward.Proofs.ClaimQuoteRun
import Percolator.Reward.Proofs.SubmitBidWrites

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
open Percolator.Reward.Proofs.Scalar (ofNat_eq_iff)

variable {d : Call} {x : Query.Inputs (Fin 9)} {a : ClaimRead} {b : ClaimPlan} {c₁ : Chain}

theorem Ran.data (r : Ran d x a b c₁) (i : Fin 9) : (x.acct i).data = (d.c.acctOrEmpty (x.key i)).data :=
  congrArg ChainAcct.data (r.saw.acct i)

theorem Ran.configSat (r : Ran d x a b c₁) : AccountSpec.Sat x Claim.config ((claimQuote 0).specs[0]'(by decide)).2 :=
  r.sat ((claimQuote 0).specs[0]'(by decide)) (List.getElem_mem (by
    show _ < (claimQuote 0).specs.length
    decide))

theorem Ran.epochSat (r : Ran d x a b c₁) : AccountSpec.Sat x Claim.epoch ((claimQuote 0).specs[1]'(by decide)).2 :=
  r.sat ((claimQuote 0).specs[1]'(by decide)) (List.getElem_mem (by
    show _ < (claimQuote 0).specs.length
    decide))

theorem Ran.receiptSat (r : Ran d x a b c₁) : AccountSpec.Sat x Claim.receipt ((claimQuote 0).specs[2]'(by decide)).2 :=
  r.sat ((claimQuote 0).specs[2]'(by decide)) (List.getElem_mem (by
    show _ < (claimQuote 0).specs.length
    decide))

theorem Ran.bidderSat (r : Ran d x a b c₁) : AccountSpec.Sat x Claim.bidder ((claimQuote 0).specs[3]'(by decide)).2 :=
  r.sat ((claimQuote 0).specs[3]'(by decide)) (List.getElem_mem (by
    show _ < (claimQuote 0).specs.length
    decide))

theorem Ran.vaultSat (r : Ran d x a b c₁) : AccountSpec.Sat x Claim.vault ((claimQuote 0).specs[4]'(by decide)).2 :=
  r.sat ((claimQuote 0).specs[4]'(by decide)) (List.getElem_mem (by
    show _ < (claimQuote 0).specs.length
    decide))

theorem Ran.injective (r : Ran d x a b c₁) : Function.Injective x.key := by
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
theorem Ran.written (r : Ran d x a b c₁) {i : Fin 9} {spec : AccountSpec (Fin 9)} (sat : spec.Sat x i)
    (program : spec.owner = .program) {words : Contract.Words}
    (listed : (x.key i, words) ∈ [(x.key Claim.config, (claimConfigWrites b).words),
      (x.key Claim.receipt, [])])
    (notCalled : i ∉ [Claim.vault, Claim.bidderTok]) :
    ∃ old, d.c.accts (x.key i) = some old ∧ d.c.acctOrEmpty (x.key i) = old ∧
      c₁.accts (x.key i) = some { old with data := patched old.data words } := by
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

/-- What the close left as it was: an account other than the receipt and the bidder, if its data did not grow. -/
theorem Ran.past (r : Ran d x a b c₁) {k : Pubkey} (notReceipt : k ≠ d.receipt.key) (notBidder : k ≠ d.bidder.key)
    (size : (c₁.acctOrEmpty k).data.size = (d.c.acctOrEmpty k).data.size) :
    d.after.acctOrEmpty k = c₁.acctOrEmpty k := by
  have kept := r.closed.others k (r.named.receipt.symm ▸ notReceipt) (r.named.bidder.symm ▸ notBidder)
    (by
      unfold Handler.InLimit
      omega)
  unfold Chain.acctOrEmpty
  rw [kept]

theorem Ran.apartKeys (r : Ran d x a b c₁) {i j : Fin 9} (ne : i ≠ j) : x.key i ≠ x.key j :=
  fun same => ne (r.injective same)

theorem Ran.configData (r : Ran d x a b c₁) : (x.acct Claim.config).data = d.cfgData d.c := by
  rw [r.data, r.named.config]
  rfl

theorem Ran.epochData (r : Ran d x a b c₁) : (x.acct Claim.epoch).data = d.epochData := by
  rw [r.data, r.named.epoch]
  rfl

theorem Ran.receiptData (r : Ran d x a b c₁) : (x.acct Claim.receipt).data = d.receiptData d.c := by
  rw [r.data, r.named.receipt]
  rfl

theorem Ran.fields (r : Ran d x a b c₁) : a.pot = epQuotePot d.epochData ∧ a.total = epTotalBids d.epochData ∧
    a.virtBids = epVirtBids d.epochData ∧ a.bid = bidAmount (d.receiptData d.c) ∧
    a.pending = rewPending (d.cfgData d.c) ∧
    a.decimals = byteArrayRead (d.cfgData d.c) RewOff.quoteDecimals.toNat := by
  rw [r.read.read]
  dsimp only
  rw [r.configData, r.epochData, r.receiptData]
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem Ran.pay (r : Ran d x a b c₁) : b.pay.toNat = d.pay := by
  obtain ⟨pot, total, virt, bid, _⟩ := r.fields
  rw [r.priced.pay, pot, total, virt, bid]
  rfl

theorem Ran.paidSome (r : Ran d x a b c₁) : (b.pay != 0) = true ↔ d.pay ≠ 0 := by
  rw [bne_iff_ne, ← r.pay]
  exact not_congr UInt64.toNat_inj.symm

def configWords (b : ClaimPlan) : Contract.Words := [(376, b.pending)]

theorem Ran.configAfter (r : Ran d x a b c₁) :
    d.cfgData d.after = patched (d.cfgData d.c) (configWords b) ∧ (d.cfgData d.c).size = 408 := by
  have words : (claimConfigWrites b).words = configWords b := rfl
  obtain ⟨old, _, before, after⟩ := r.written r.configSat rfl
    (by
      rw [words]
      exact List.mem_cons_self ..) (by decide)
  have notReceipt := r.apartKeys (i := Claim.config) (j := Claim.receipt) (by decide)
  have notBidder := r.apartKeys (i := Claim.config) (j := Claim.bidder) (by decide)
  rw [r.named.config, r.named.receipt] at notReceipt
  rw [r.named.config, r.named.bidder] at notBidder
  rw [r.named.config] at before after
  have now : c₁.acctOrEmpty d.config.key = { old with data := patched old.data (configWords b) } := by
    unfold Chain.acctOrEmpty
    rw [after]
  have closed := r.past notReceipt notBidder (by rw [now, before]; exact patched_size ..)
  refine ⟨by unfold Call.cfgData; rw [closed, now, before], ?_⟩
  have exact_ := r.configSat.exactSize RewOff.size rfl
  rw [r.configData] at exact_
  exact (ofNat_eq_iff (Nat.lt_of_le_of_lt (Nat.le_add_right _ _) (d.fits.2.1 d.config (by simp)))).mp exact_

theorem Ran.configKept (r : Ran d x a b c₁) :
    d.after.acctOrEmpty d.config.key = { d.c.acctOrEmpty d.config.key with data := d.cfgData d.after } := by
  obtain ⟨old, _, before, after⟩ := r.written r.configSat rfl (List.mem_cons_self ..) (by decide)
  have notReceipt := r.apartKeys (i := Claim.config) (j := Claim.receipt) (by decide)
  have notBidder := r.apartKeys (i := Claim.config) (j := Claim.bidder) (by decide)
  rw [r.named.config, r.named.receipt] at notReceipt
  rw [r.named.config, r.named.bidder] at notBidder
  rw [r.named.config] at before after
  have now : c₁.acctOrEmpty d.config.key = { old with data := patched old.data (claimConfigWrites b).words } := by
    unfold Chain.acctOrEmpty
    rw [after]
  have closed := r.past notReceipt notBidder (by rw [now, before]; exact patched_size ..)
  unfold Call.cfgData
  rw [closed, now, before]

theorem onlyTheBidder : OnlyTheBidder := by
  intro d ok
  obtain ⟨x, a, b, c₁, r⟩ := ran d ok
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
  obtain ⟨x, a, b, c₁, r⟩ := ran d ok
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
    have kept : ∀ i : Fin 9, i ≠ Claim.receipt → i ≠ Claim.bidder → ∀ key, x.key i = key →
        (c₁.acctOrEmpty key).data.size = (d.c.acctOrEmpty key).data.size →
        d.after.acctOrEmpty key = c₁.acctOrEmpty key := by
      intro i notReceipt notBidder key named size
      subst named
      exact r.past (r.named.receipt ▸ r.apartKeys notReceipt) (r.named.bidder ▸ r.apartKeys notBidder) size
    have source := kept Claim.vault (by decide) (by decide) _ r.named.vault moved.sourceBytes.2.1
    have destination := kept Claim.bidderTok (by decide) (by decide) _ r.named.bidderTok moved.destinationBytes.2.1
    refine ⟨call, r.named.token.symm.trans token, ?_⟩
    constructor
    · exact moved.source
    · exact moved.destination
    · exact moved.allowed
    all_goals
      simp only [source, destination]
      first
        | exact moved.left
        | exact moved.arrived
        | exact moved.sourceBytes
        | exact moved.sourceByOwner
        | exact moved.destinationBytes
        | exact moved.wrapped
        | exact moved.unwrapped

theorem owesLess : OwesLess := by
  intro d ok
  obtain ⟨x, a, b, c₁, r⟩ := ran d ok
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
  refine ⟨?_, r.configKept, by rw [cfgAfter, patched_size], fun i out => ?_⟩
  · rw [stored, ← r.pay, ← pending]
    exact r.priced.owed
  · rw [cfgAfter, byte_patched_outside]
    intro w listed
    simp only [configWords, List.mem_cons, List.not_mem_nil, or_false] at listed
    subst listed
    exact out

theorem closesTheReceipt : ClosesTheReceipt := by
  intro d ok
  obtain ⟨x, a, b, c₁, r⟩ := ran d ok
  have unpaid : ∀ i : Fin 9, i ∉ [Claim.vault, Claim.bidderTok] →
      x.key i ∉ (if b.pay != 0 then [x.key Claim.vault, x.key Claim.bidderTok] else []) := by
    intro i out listed
    split at listed
    · apply out
      simp only [List.mem_cons, List.not_mem_nil, or_false] at listed ⊢
      exact listed.imp (fun h => r.injective h) (fun h => r.injective h)
    · exact List.not_mem_nil listed
  have bidder : c₁.acctOrEmpty d.bidder.key = d.c.acctOrEmpty d.bidder.key := by
    rw [← r.named.bidder]
    refine r.wrote.others _ ?_ (unpaid _ (by decide))
    simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false, not_or]
    exact ⟨r.apartKeys (by decide), r.apartKeys (by decide)⟩
  have receipt : c₁.acctOrEmpty d.receipt.key = d.c.acctOrEmpty d.receipt.key := by
    obtain ⟨old, _, before, after⟩ := r.written r.receiptSat rfl
      (List.mem_cons_of_mem _ (List.mem_cons_self ..)) (by decide)
    rw [r.named.receipt] at before after
    rw [before]
    unfold Chain.acctOrEmpty
    rw [after]
    rfl
  have gone := r.closed.gone
  have lamports := r.closed.lamports
  have dest := r.closed.dest (by
    unfold Handler.InLimit
    rw [r.named.bidder, bidder]
    omega)
  rw [r.named.receipt] at gone
  rw [r.named.bidder, r.named.receipt, bidder, receipt] at lamports
  rw [r.named.bidder, bidder] at dest
  have empty : d.after.acctOrEmpty d.receipt.key =
      { c₁.acctOrEmpty d.receipt.key with owner := Pubkey.zero, lamports := 0, data := ByteArray.empty } := by
    unfold Chain.acctOrEmpty
    rw [gone]
    rfl
  dsimp only
  rw [empty]
  exact ⟨rfl, rfl, rfl, lamports, dest⟩

theorem nothingElseChanges : NothingElseChanges := by
  intro d ok
  obtain ⟨x, a, b, c₁, r⟩ := ran d ok
  intro k notConfig notReceipt notBidder notCalled
  have before : c₁.acctOrEmpty k = d.c.acctOrEmpty k := by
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
  rw [r.past notReceipt notBidder (by rw [before]), before]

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
