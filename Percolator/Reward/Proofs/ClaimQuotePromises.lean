import Percolator.Reward.Proofs.ClaimQuoteRun
import Percolator.Reward.Proofs.SubmitBidWrites
import LeanSVM.Verify.MemBytesCore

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
    d.committed.acctOrEmpty k = c₁.acctOrEmpty k := by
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
    a.decimals = byteArrayRead (d.cfgData d.c) Rec.Reward.quoteDecimalsOff.toNat := by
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
    d.cfgData d.committed = patched (d.cfgData d.c) (configWords b) ∧ (d.cfgData d.c).size = 408 := by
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
  have exact_ := r.configSat.exactSize Rec.Reward.size rfl
  rw [r.configData] at exact_
  exact (ofNat_eq_iff (d.small Claim.config)).mp exact_

theorem Ran.configKept (r : Ran d x a b c₁) :
    d.committed.acctOrEmpty d.config.key = { d.c.acctOrEmpty d.config.key with data := d.cfgData d.committed } := by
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

/-- The call, and the transfer as the program leaves it before the end of the transaction. -/
theorem paid (d : Call) (ok : d.ok) (some_ : d.pay ≠ 0) :
    (∃ made, d.calls = [made] ∧ made.Is d.token.key
      [(d.vault.key, true, false), (d.quoteMint.key, false, false), (d.bidderTok.key, true, false),
        (d.authority.key, false, true)]
      (CallRecord.transferCheckedData (UInt64.ofNat d.pay) d.config.before.quoteDecimals)) ∧
    d.token.key = splTokenProgId ∧
    Transferred d.c d.committed d.quoteMint.key d.vault.key d.bidderTok.key d.authority.key (UInt64.ofNat d.pay) := by
  obtain ⟨x, a, b, c₁, r⟩ := ran d ok
  obtain ⟨_, _, _, _, _, decimals⟩ := r.fields
  obtain ⟨call, token, moved⟩ := r.paid (r.paidSome.mpr some_)
  have amount : b.pay = UInt64.ofNat d.pay := by rw [← r.pay, UInt64.ofNat_toNat]
  rw [r.named.token, r.named.vault, r.named.quoteMint, r.named.bidderTok, r.named.authority, amount,
    decimals] at call
  rw [r.named.quoteMint, r.named.vault, r.named.bidderTok, r.named.authority, amount] at moved
  have kept : ∀ i : Fin 9, i ≠ Claim.receipt → i ≠ Claim.bidder → ∀ key, x.key i = key →
      (c₁.acctOrEmpty key).data.size = (d.c.acctOrEmpty key).data.size →
      d.committed.acctOrEmpty key = c₁.acctOrEmpty key := by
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

theorem paysTheShare : PaysTheShare := by
  intro d ok
  obtain ⟨x, a, b, c₁, r⟩ := ran d ok
  split
  · next none =>
    exact r.silent fun some_ => (r.paidSome.mp some_) none
  · next some_ => exact (paid d ok some_).1

theorem tokensArrive : TokensArrive := by
  intro d ok some_
  have moved := (paid d ok some_).2.2
  exact ⟨moved.source, moved.destination, fun funded => d.transferredFunded ok moved funded⟩

/-- The words of the config after the program. -/
private theorem owed (d : Call) (ok : d.ok) :
    (rewPending (d.cfgData d.committed)).toNat + d.pay = (rewPending (d.cfgData d.c)).toNat ∧
    d.committed.acctOrEmpty d.config.key = { d.c.acctOrEmpty d.config.key with data := d.cfgData d.committed } ∧
    (d.cfgData d.committed).size = (d.cfgData d.c).size ∧
    ∀ i, i < Rec.Reward.pendingClaimsOff.toNat ∨ Rec.Reward.pendingClaimsOff.toNat + 8 ≤ i →
      byteArrayRead (d.cfgData d.committed) i = byteArrayRead (d.cfgData d.c) i := by
  obtain ⟨x, a, b, c₁, r⟩ := ran d ok
  obtain ⟨_, _, _, _, pending, _⟩ := r.fields
  obtain ⟨cfgAfter, cfgSize⟩ := r.configAfter
  have stored : rewPending (d.cfgData d.committed) = b.pending := by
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

/-- The receipt and the bidder right after the instruction. -/
private theorem shut (d : Call) (ok : d.ok) :
    let gone := d.committed.acctOrEmpty d.receipt.key
    let before := d.c.acctOrEmpty d.bidder.key
    let now := d.committed.acctOrEmpty d.bidder.key
    gone.lamports = 0 ∧ gone.data.size = 0 ∧ gone.owner = systemProgId ∧
    now.lamports.toNat = before.lamports.toNat + (d.c.acctOrEmpty d.receipt.key).lamports.toNat ∧
    now = { before with lamports := now.lamports } := by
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
  have empty : d.committed.acctOrEmpty d.receipt.key =
      { c₁.acctOrEmpty d.receipt.key with owner := Pubkey.zero, lamports := 0, data := ByteArray.empty } := by
    unfold Chain.acctOrEmpty
    rw [gone]
    rfl
  dsimp only
  rw [empty]
  exact ⟨rfl, rfl, rfl, lamports, dest⟩

theorem nothingElseChanges : NothingElseChanges := by
  intro d ok k out
  simp only [List.cons_append, List.nil_append, List.mem_cons, not_or] at out
  obtain ⟨notConfig, notReceipt, notBidder, notPaid⟩ := out
  have notCalled : d.pay ≠ 0 → k ≠ d.vault.key ∧ k ≠ d.bidderTok.key := fun some_ => by
    rw [ite_eq_right some_] at notPaid
    simpa using notPaid
  obtain ⟨x, a, b, c₁, r⟩ := ran d ok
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

private theorem allowed (d : Call) (ok : d.ok) : d.Allowed := by
  have gone := (shut d ok).2.2.2.1
  obtain ⟨x, a, b, c₁, r⟩ := ran d ok
  obtain ⟨_, total, virt, _, pending, _⟩ := r.fields
  have acct : ∀ i, x.acct i = d.c.acctOrEmpty (x.key i) := r.saw.acct
  have flag : ∀ i : Fin 9, ∀ spec : AccountSpec (Fin 9), spec.Sat x i → spec.writable = true →
      metaIsWritable d.metas (x.key i) = true := fun i spec sat yes => (r.saw.writable i).symm.trans (sat.writable yes)
  have funded : ∀ i : Fin 9, ∀ spec : AccountSpec (Fin 9), spec.Sat x i → spec.owner.needsLamports = true →
      (d.c.acctOrEmpty (x.key i)).lamports ≠ 0 := fun i spec sat yes => by
    rw [← acct]
    exact sat.lamports yes
  have record : ∀ i : Fin 9, ∀ spec : AccountSpec (Fin 9), spec.Sat x i → spec.owner.needsLamports = true →
      (x.acct i).owner = d.pid → ∀ key, x.key i = key → ∀ (size : UInt64) (tag : UInt32),
      UInt64.ofNat (x.acct i).data.size = size → byteArrayReadU32 (x.acct i).data 0 = tag →
      IsRecord (d.c.acctOrEmpty key) d.pid size tag := fun i spec sat yes own key named size tag sized tagged => by
    have held : x.acct i = d.c.acctOrEmpty key := by rw [acct, named]
    refine ⟨named ▸ funded i spec sat yes, held ▸ own, held ▸ (ofNat_eq_iff ?_).mp sized, held ▸ tagged⟩
    rw [acct]
    exact d.key_eq r.saw i ▸ d.small i
  have cfg : (x.acct Claim.config).owner = d.pid := by simpa using (r.configSat.owner).trans r.saw.program
  have epoch : (x.acct Claim.epoch).owner = d.pid := by simpa using (r.epochSat.owner).trans r.saw.program
  have receipt : (x.acct Claim.receipt).owner = d.pid := by simpa using (r.receiptSat.owner).trans r.saw.program
  have cfgSize : UInt64.ofNat (x.acct Claim.config).data.size = Rec.Reward.size :=
    r.configSat.exactSize Rec.Reward.size rfl
  have epochSize : UInt64.ofNat (x.acct Claim.epoch).data.size = Rec.Epoch.size :=
    r.epochSat.exactSize Rec.Epoch.size rfl
  have receiptSize : UInt64.ofNat (x.acct Claim.receipt).data.size = Rec.Bid.size :=
    r.receiptSat.exactSize Rec.Bid.size rfl
  have cfgTag : byteArrayReadU32 (x.acct Claim.config).data 0 = Rec.Reward.marker := r.configSat.tag 0 _ rfl
  have epochTag : byteArrayReadU32 (x.acct Claim.epoch).data 0 = Rec.Epoch.marker := r.epochSat.tag 0 _ rfl
  have receiptTag : byteArrayReadU32 (x.acct Claim.receipt).data 0 = Rec.Bid.marker := r.receiptSat.tag 0 _ rfl
  refine
    { count := r.nine
      distinct := ?_
      signed := ?_
      writable := ⟨?_, ?_, ?_, ?_⟩
      config := record _ _ r.configSat rfl cfg _ r.named.config _ _ cfgSize cfgTag
      epoch := ⟨record _ _ r.epochSat rfl epoch _ r.named.epoch _ _ epochSize epochTag, ?_, ?_⟩
      receipt := ⟨record _ _ r.receiptSat rfl receipt _ r.named.receipt _ _ receiptSize receiptTag, ?_, ?_, ?_, ?_⟩
      accounts := ⟨?_, ?_, ?_⟩
      vault := ⟨?_, ?_, ?_⟩
      owed := ⟨?_, ?_⟩
      room := ?_ }
  · have all : d.metas.take 9 = d.metas := List.take_of_length_le (Nat.le_of_eq r.nine)
    unfold Attempt.Distinct
    rw [← all, show (d.metas.take 9).map TxAccMeta.key = List.ofFn x.key from r.saw.keys]
    exact r.distinct
  · change d.bidder.key ∈ d.sg
    exact r.named.bidder ▸ r.saw.signed r.bidderSat rfl
  · change metaIsWritable d.metas d.config.key = true
    exact r.named.config ▸ flag _ _ r.configSat rfl
  · change metaIsWritable d.metas d.receipt.key = true
    exact r.named.receipt ▸ flag _ _ r.receiptSat rfl
  · change metaIsWritable d.metas d.bidder.key = true
    exact r.named.bidder ▸ flag _ _ r.bidderSat rfl
  · change metaIsWritable d.metas d.vault.key = true
    exact r.named.vault ▸ flag _ _ r.vaultSat rfl
  · change epCfg d.epochData = d.config.key
    rw [← r.named.config, ← r.epochData]
    exact r.read.parent
  · change epSettled d.epochData = 1
    rw [← r.epochData]
    exact r.read.settled
  · change bidCfg (d.receiptData d.c) = d.config.key
    rw [← r.named.config, ← r.receiptData]
    exact r.read.reward
  · change bidEpochAcc (d.receiptData d.c) = d.epoch.key
    rw [← r.named.epoch, ← r.receiptData]
    exact r.read.epoch
  · change bidBidder (d.receiptData d.c) = d.bidder.key
    rw [← r.named.bidder, ← r.receiptData]
    exact r.read.bidder
  · change bidEpochId (d.receiptData d.c) = epEpochId d.epochData
    rw [← r.receiptData, ← r.epochData]
    exact r.read.number
  · change d.vault.key = rewQuoteVault (d.cfgData d.c)
    rw [← r.named.vault, ← r.configData]
    exact r.read.vault
  · change d.quoteMint.key = rewQuoteMint (d.cfgData d.c)
    rw [← r.named.quoteMint, ← r.configData]
    exact r.read.mint
  · change d.token.key = splTokenProgId
    rw [← r.named.token]
    exact r.read.token
  · change (d.c.acctOrEmpty d.vault.key).lamports ≠ 0
    exact r.named.vault ▸ funded _ _ r.vaultSat rfl
  · change (d.c.acctOrEmpty d.vault.key).owner = d.token.key
    rw [← r.named.vault, ← r.named.token, ← acct]
    exact r.vaultSat.owner
  · change 165 ≤ (d.c.acctOrEmpty d.vault.key).data.size
    have size := UInt64.le_iff_toNat_le.mp (r.vaultSat.minSize (by decide))
    rw [r.data, r.named.vault] at size
    exact Nat.le_trans size (by
      rw [UInt64.toNat_ofNat']
      exact Nat.mod_le _ _)
  · change (epTotalBids d.epochData).toNat + (epVirtBids d.epochData).toNat < 2 ^ 64
    rw [← total, ← virt]
    exact r.priced.virt
  · change d.pay ≤ (rewPending (d.cfgData d.c)).toNat
    rw [← r.pay, ← pending, ← r.priced.owed]
    exact Nat.le_add_left _ _
  · change (d.c.acctOrEmpty d.bidder.key).lamports.toNat + (d.c.acctOrEmpty d.receipt.key).lamports.toNat < 2 ^ 64
    rw [← gone]
    exact UInt64.toNat_lt _

/-- A call with another number of accounts than nine is refused. -/
private theorem nineOnly : Call.ExactlyThisManyAccounts := by
  intro d ok
  obtain ⟨st, post, same, stack, now, time, none, caller, privileges, lens, rent, policy, unlinked, run, after,
    recorded⟩ := d.ran ok
  rw [dispatch_eq d.fits same d.opcode.1 d.opcode.2] at run
  exact (RanCalling.exactly (entry := handleClaimQuote) d.fits
    ⟨st, post, same, stack, now, time, none, caller, privileges, lens, rent, policy, unlinked, run, after, recorded⟩
    (by decide)).1

theorem onlyIf : OnlyIf := ⟨allowed, nineOnly⟩

theorem owesLess : OwesLess := by
  intro d ok
  obtain ⟨less, kept, size, rest⟩ := owed d ok
  have A := allowed d ok
  have funded : (d.c.acctOrEmpty d.config.key).lamports ≠ 0 := A.config.1
  have now : d.after.acctOrEmpty d.config.key = d.committed.acctOrEmpty d.config.key :=
    d.after_acct ok (.inl (by
      rw [kept]
      exact funded))
  have new : d.config.new = d.committed.acctOrEmpty d.config.key := now
  have read : d.config.after = Rec.Reward.readBytes (d.cfgData d.committed) :=
    congrArg (fun a : ChainAcct => Rec.Reward.readBytes a.data) now
  have pay : d.pay < 2 ^ 64 := Nat.lt_of_le_of_lt A.owed.2 (UInt64.toNat_lt _)
  have outside : ∀ {o w : Nat}, o + w ≤ 376 ∨ 384 ≤ o → ∀ i < w,
      byteArrayRead (d.cfgData d.committed) (o + i) = byteArrayRead (d.cfgData d.c) (o + i) := fun {o w} out i lt =>
    rest _ (by
      have at_ : Rec.Reward.pendingClaimsOff.toNat = 376 := by decide
      omega)
  refine ⟨?_, ⟨funded, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩⟩
  · rw [read]
    unfold Rec.Reward.readBytes
    rw [Rec.Reward.mk.injEq]
    refine ⟨outside (o := 4) (w := 1) (by omega) 0 (by omega), outside (o := 5) (w := 1) (by omega) 0 (by omega),
      outside (o := 6) (w := 1) (by omega) 0 (by omega), outside (o := 7) (w := 1) (by omega) 0 (by omega),
      MemBytes.byteArrayReadPubkey_congr (outside (by decide)),
      MemBytes.byteArrayReadPubkey_congr (outside (by decide)),
      MemBytes.byteArrayReadPubkey_congr (outside (by decide)),
      MemBytes.byteArrayReadPubkey_congr (outside (by decide)),
      MemBytes.byteArrayReadPubkey_congr (outside (by decide)),
      MemBytes.byteArrayReadPubkey_congr (outside (by decide)),
      MemBytes.byteArrayReadPubkey_congr (outside (by decide)),
      MemBytes.byteArrayReadPubkey_congr (outside (by decide)),
      MemBytes.byteArrayReadPubkey_congr (outside (by decide)),
      MemBytes.byteArrayReadPubkey_congr (outside (by decide)),
      MemBytes.byteArrayReadU64_congr (outside (by decide)),
      MemBytes.byteArrayReadU64_congr (outside (by decide)),
      MemBytes.byteArrayReadU64_congr (outside (by decide)),
      MemBytes.byteArrayReadU64_congr (outside (by decide)),
      MemBytes.byteArrayReadU64_congr (outside (by decide)),
      MemBytes.byteArrayReadU64_congr (outside (by decide)),
      ?_, MemBytes.byteArrayReadU64_congr (outside (by decide)), MemBytes.byteArrayReadU64_congr (outside (by decide)),
      MemBytes.byteArrayReadU64_congr (outside (by decide))⟩
    change rewPending (d.cfgData d.committed) = rewPending (d.cfgData d.c) - UInt64.ofNat d.pay
    refine UInt64.toNat_inj.mp ?_
    have le : UInt64.ofNat d.pay ≤ rewPending (d.cfgData d.c) := UInt64.le_iff_toNat_le.mpr (by
      rw [UInt64.toNat_ofNat_of_lt' pay]
      omega)
    rw [UInt64.toNat_sub_of_le _ _ le, UInt64.toNat_ofNat_of_lt' pay]
    omega
  · rw [new, kept]
    rfl
  · rw [new]
    exact size
  · rw [new, kept]
    exact funded
  · rw [new, kept]
    exact A.config.2.1
  · rw [new]
    exact size.trans A.config.2.2.1
  · rw [new]
    exact (MemBytes.byteArrayReadU32_congr (outside (o := 0) (w := 4) (by omega))).trans A.config.2.2.2

theorem closesTheReceipt : ClosesTheReceipt := by
  intro d ok
  obtain ⟨zero, empty, system, lamports, bidder⟩ := shut d ok
  have funded : (d.c.acctOrEmpty d.receipt.key).lamports ≠ 0 := (allowed d ok).receipt.1.1
  have held : (d.committed.acctOrEmpty d.bidder.key).lamports ≠ 0 := by
    intro none
    rw [none] at lamports
    refine funded (UInt64.toNat_inj.mp ?_)
    change _ = 0
    have : (0 : UInt64).toNat = 0 := rfl
    omega
  have new : d.bidder.new = d.committed.acctOrEmpty d.bidder.key := d.after_acct ok (.inl held)
  refine ⟨⟨zero, empty, system⟩, ?_, ?_⟩
  · rw [new]
    exact lamports
  · rw [new]
    exact bidder

end Percolator.Reward.Proofs.ClaimQuote
