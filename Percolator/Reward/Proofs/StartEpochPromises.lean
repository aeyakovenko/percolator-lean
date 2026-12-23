import Percolator.Reward.Proofs.StartEpochRun
import Percolator.Reward.Proofs.SubmitBidWrites

/-!
# Percolator.Reward.Proofs.StartEpochPromises

Op 1 `StartEpoch`: proofs of the promises in `Audit/StartEpoch.lean`.
-/
set_option autoImplicit false

namespace Percolator.Reward.Proofs.StartEpoch

open Percolator.Reward.Proofs.Scalar (ofNat_eq_iff)

open LeanSVM LeanSVM.Verify LeanSVM.Verify.VerifiedHandler
open LeanSVM.Verify.HandlerContract LeanSVM.Verify.HandlerContract.Contract
open LeanSVM.Verify.ConstructiveChainAuto LeanSVM.Verify.HandlerCpiWriteback
open Percolator Percolator.RewardModule Percolator.Reward.Handlers Percolator.Reward.Records
open Percolator.Reward.Audit.StartEpoch
open Percolator.Reward.Proofs.SubmitBid (patched afterWrites_eq patched_size byte_patched_outside word_patched)

variable {d : Call} {x : Query.Inputs (Fin 10)} {a : StartRead} {b : StartPlan}

theorem Ran.data (r : Ran d x a b) (i : Fin 10) : (x.acct i).data = (d.c.acctOrEmpty (x.key i)).data :=
  congrArg ChainAcct.data (r.saw.acct i)

theorem Ran.configSat (r : Ran d x a b) : AccountSpec.Sat x Start.config ((startEpoch 0).specs[0]'(by decide)).2 :=
  r.sat ((startEpoch 0).specs[0]'(by decide)) (List.getElem_mem (by
    show _ < (startEpoch 0).specs.length
    decide))

theorem Ran.epochSat (r : Ran d x a b) : AccountSpec.Sat x Start.epoch ((startEpoch 0).specs[1]'(by decide)).2 :=
  r.sat ((startEpoch 0).specs[1]'(by decide)) (List.getElem_mem (by
    show _ < (startEpoch 0).specs.length
    decide))

theorem Ran.vaultSat (r : Ran d x a b) :
    AccountSpec.Sat x Start.quoteVault ((startEpoch 0).specs[2]'(by decide)).2 :=
  r.sat ((startEpoch 0).specs[2]'(by decide)) (List.getElem_mem (by
    show _ < (startEpoch 0).specs.length
    decide))

theorem Ran.marketData (r : Ran d x a b) : (x.acct Start.market).data = d.marketData := by
  rw [r.data, r.named.market]
  rfl

theorem Ran.configData (r : Ran d x a b) : (x.acct Start.config).data = d.cfgData d.c := by
  rw [r.data, r.named.config]
  rfl

theorem Ran.live (r : Ran d x a b) : Live x ↔ d.live := by
  have owner : (x.acct Start.market).owner = (d.c.acctOrEmpty d.market.key).owner := by
    rw [r.saw.acct, r.named.market]
  unfold Live Call.live
  rw [owner, r.named.core, r.marketData, r.named.dex, r.named.authority, r.configData]

theorem Ran.claim (r : Ran d x a b) : a.claim = d.claim := by
  unfold Call.claim
  rw [r.read.claim, r.marketData]
  by_cases live : d.live
  · rw [ite_eq_left (r.live.mpr live), ite_eq_left live]
  · rw [ite_eq_right (fun h => live (r.live.mp h)), ite_eq_right live]

theorem Ran.over (r : Ran d x a b) : a.over = true ↔ d.over := by
  unfold Call.over
  rw [r.read.over, r.marketData, r.live]

theorem Ran.total (r : Ran d x a b) : a.rollover.toNat + a.claim.toNat = d.total := by
  unfold Call.total
  rw [r.read.rollover, r.claim, r.configData]

theorem Ran.minBatch (r : Ran d x a b) : a.minBatch = rewMinBatch (d.cfgData d.c) := by
  rw [r.read.minBatch, r.configData]

theorem Ran.rate (r : Ran d x a b) : a.rate = rewRate (d.cfgData d.c) := by
  rw [r.read.rate, r.configData]

theorem Ran.dry (r : Ran d x a b) : (a.over = true ∧ (a.rollover.toNat + a.claim.toNat < a.minBatch.toNat ∨
    a.rollover.toNat + a.claim.toNat = 1)) ↔ d.dust := by
  unfold Call.dust
  rw [r.over, r.total, r.minBatch]

theorem Ran.pot (r : Ran d x a b) : b.pot.toNat = d.pot := by
  have dry := r.dry
  rw [r.total] at dry
  rw [r.priced.pot, r.total, r.rate]
  unfold Call.pot
  simp only [dry]

theorem Ran.virtBids (r : Ran d x a b) : b.virtBids.toNat = d.virtBids := by
  have dry := r.dry
  rw [r.total] at dry
  rw [r.priced.virt, r.total, r.pot, r.rate]
  unfold Call.virtBids
  simp only [dry]

theorem onlyTheRewardsAccounts : OnlyTheRewardsAccounts := by
  intro d ok
  obtain ⟨x, a, b, r⟩ := ran d ok
  obtain ⟨_, _, _, owner, _⟩ := r.saw.account r.configSat rfl
  obtain ⟨_, _, _, epochOwner, _⟩ := r.saw.account r.epochSat rfl
  have cfg : (x.acct Start.config).owner = d.pid := by simpa using (r.configSat.owner).trans r.saw.program
  have epoch : (x.acct Start.epoch).owner = d.pid := by simpa using (r.epochSat.owner).trans r.saw.program
  have vault : (x.acct Start.quoteVault).owner = x.key Start.token := r.vaultSat.owner
  have size := fun (i : Fin 10) (m : TxAccMeta) (named : x.key i = m.key) (listed : m ∈ d.metas) (n : UInt64)
      (exact_ : UInt64.ofNat (x.acct i).data.size = n) => show (d.c.acctOrEmpty m.key).data.size = n.toNat by
    rw [r.data, named] at exact_
    exact (ofNat_eq_iff (Nat.lt_of_le_of_lt (Nat.le_add_right _ _) (d.fits.2.1 m listed))).mp exact_
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← r.named.config, ← r.saw.acct]
    exact cfg
  · exact size _ d.config r.named.config (List.mem_cons_self ..) RewOff.size (r.configSat.exactSize _ rfl)
  · rw [← r.configData]
    exact r.configSat.tag _ _ rfl
  · rw [← r.configData]
    exact r.read.active
  · rw [← r.named.epoch, ← r.named.config]
    exact r.apart.symm
  · rw [← r.named.epoch, ← r.saw.acct]
    exact epoch
  · exact size _ d.epoch r.named.epoch (List.mem_cons_of_mem _ (List.mem_cons_self ..))
      EpochOff.size (r.epochSat.exactSize _ rfl)
  · unfold Call.epochData
    rw [← r.named.epoch, ← r.data]
    exact r.epochSat.tag _ _ rfl
  · rw [← r.named.core, ← r.configData]
    exact r.read.core
  · rw [← r.named.dex, ← r.configData]
    exact r.read.dex
  · rw [← r.named.market, ← r.configData]
    exact r.read.market
  · rw [← r.named.quoteMint, ← r.configData]
    exact r.read.quoteMint
  · rw [← r.named.quoteVault, ← r.configData]
    exact r.read.quoteVault
  · rw [← r.named.token]
    exact r.read.token
  · rw [← r.named.quoteVault, ← r.saw.acct, vault]
    exact r.read.token
  · rw [← r.named.quoteVault, ← r.named.authority]
    unfold ChainAcct.splOwner
    rw [← r.data]
    exact r.read.vaultOwner

theorem claimsWhatAccrued : ClaimsWhatAccrued := by
  intro d ok
  obtain ⟨x, a, b, r⟩ := ran d ok
  have called := r.called
  rw [r.claim] at called
  split
  · next none =>
    simp only [none, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, Handler.Called] at called
    exact called
  · next some_ =>
    have some' : (d.claim != 0) = true := bne_iff_ne.mpr some_
    simp only [some', ↓reduceIte, Handler.Called] at called
    obtain ⟨made, is, shape⟩ := called
    refine ⟨made, is, ?_⟩
    have program : x.key claimCall.progSlot = d.core.key := r.named.core
    have entries : Handler.calledWith x claimCall a d.c.slot b =
        [(d.dex.key, true, false), (d.market.key, true, false), (d.authority.key, false, true),
          (d.quoteMint.key, false, false), (d.dexVault.key, true, false), (d.quoteVault.key, true, false),
          (d.token.key, false, false)] := by
      rw [← r.named.dex, ← r.named.market, ← r.named.authority, ← r.named.quoteMint, ← r.named.dexVault,
        ← r.named.quoteVault, ← r.named.token]
      rfl
    have data : (claimCall.data a d.c.slot b).toBytes = IxOp.claimReward :: u64ToLeBytes d.claim := by
      rw [← r.claim]
      rfl
    rw [program, entries, data] at shape
    exact shape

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

def configWords (a : StartRead) (b : StartPlan) : Contract.Words :=
  [(296, a.epochKey.w0), (304, a.epochKey.w1), (312, a.epochKey.w2), (320, a.epochKey.w3), (352, b.epochId),
    (360, b.pot), (368, b.rest)]

def epochWords (a : StartRead) (slot : UInt64) (b : StartPlan) : Contract.Words :=
  [(0, MAGIC_EPOCH.toUInt64), (8, a.configKey.w0), (16, a.configKey.w1), (24, a.configKey.w2),
    (32, a.configKey.w3), (40, b.epochId), (48, b.pot), (56, b.virtBids), (64, 0), (72, 0), (80, slot),
    (88, b.endSlot), (96, 0), (104, 0)]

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

/-- The keys that the call may write. -/
theorem passed_eq (x : Query.Inputs (Fin 10)) (a : StartRead) (slot : UInt64) (b : StartPlan) :
    Handler.passedTo x (if a.claim != 0 then some claimCall else none) a slot b =
      if a.claim != 0 then [x.key Start.dex, x.key Start.market, x.key Start.dexVault, x.key Start.quoteVault]
      else [] := by
  split
  · rfl
  · rfl

/-- A written record of the program: the same account, with the words in its data. -/
theorem Ran.written (r : Ran d x a b) {i : Fin 10} {spec : AccountSpec (Fin 10)} (sat : spec.Sat x i)
    (program : spec.owner = .program) {words : Contract.Words}
    (listed : (x.key i, words) ∈ [(x.key Start.config, (startConfigWrites a b).words),
      (x.key Start.epoch, (startEpochWrites a d.c.slot b).words)])
    (notCalled : i ∉ [Start.dex, Start.market, Start.dexVault, Start.quoteVault]) :
    ∃ old, d.c.accts (x.key i) = some old ∧ d.c.acctOrEmpty (x.key i) = old ∧
      d.after.accts (x.key i) = some { old with data := patched old.data words } := by
  obtain ⟨old, found, same, _, _⟩ := r.saw.account sat program
  have free : x.key i ∉ Handler.passedTo x (if a.claim != 0 then some claimCall else none) a d.c.slot b := by
    rw [passed_eq]
    split
    · intro listed_
      apply notCalled
      simp only [List.mem_cons, List.not_mem_nil, or_false] at listed_ ⊢
      exact listed_.imp (fun h => r.injective h) (Or.imp (fun h => r.injective h)
        (Or.imp (fun h => r.injective h) (fun h => r.injective h)))
    · exact List.not_mem_nil
  have after := r.wrote.written _ listed free old found
  rw [afterWrites_eq] at after
  exact ⟨old, found, (r.saw.acct i).symm.trans same, after⟩

theorem Ran.configAfter (r : Ran d x a b) :
    d.cfgData d.after = patched (d.cfgData d.c) (configWords a b) ∧ (d.cfgData d.c).size = 408 := by
  have words : (startConfigWrites a b).words = configWords a b := rfl
  obtain ⟨old, _, before, after⟩ := r.written r.configSat rfl
    (by
      rw [words]
      exact List.mem_cons_self ..) (by decide)
  rw [r.named.config] at before after
  have now : d.cfgData d.after = patched old.data (configWords a b) := by
    unfold Call.cfgData Chain.acctOrEmpty
    rw [after]
  refine ⟨by rw [now, ← before]; rfl, ?_⟩
  have exact_ := r.configSat.exactSize RewOff.size rfl
  rw [r.configData] at exact_
  exact (ofNat_eq_iff (Nat.lt_of_le_of_lt (Nat.le_add_right _ _) (d.fits.2.1 d.config (by simp)))).mp exact_

theorem Ran.epochAfter (r : Ran d x a b) : ∃ old : ByteArray, old.size = 112 ∧
    d.epochData d.after = patched old (epochWords a d.c.slot b) := by
  have words : (startEpochWrites a d.c.slot b).words = epochWords a d.c.slot b := rfl
  obtain ⟨old, _, before, after⟩ := r.written r.epochSat rfl
    (by
      rw [words]
      exact List.mem_cons_of_mem _ (List.mem_cons_self ..)) (by decide)
  have exact_ := r.epochSat.exactSize EpochOff.size rfl
  rw [r.data] at exact_
  rw [r.named.epoch] at before after exact_
  refine ⟨old.data, ?_, ?_⟩
  · rw [← before]
    exact (ofNat_eq_iff (Nat.lt_of_le_of_lt (Nat.le_add_right _ _) (d.fits.2.1 d.epoch (by simp)))).mp
      exact_
  · unfold Call.epochData Chain.acctOrEmpty
    rw [after]

theorem config_word (data : ByteArray) (size : data.size = 408) (a : StartRead) (b : StartPlan) :
    ∀ word ∈ configWords a b, byteArrayReadU64 (patched data (configWords a b)) word.1.toNat = word.2 := by
  refine word_patched data _ ?_ fun word listed => ?_
  · simp only [configWords, List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq, UInt64.toNat_ofNat]
    exact ⟨by decide, by decide, by decide, by decide, by decide, by decide, fun _ h => h.elim, List.Pairwise.nil⟩
  · simp only [configWords, List.mem_cons, List.not_mem_nil, or_false] at listed
    rcases listed with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals
      rw [size]
      dsimp only
      decide

theorem epoch_word (data : ByteArray) (size : data.size = 112) (a : StartRead) (slot : UInt64) (b : StartPlan) :
    ∀ word ∈ epochWords a slot b,
      byteArrayReadU64 (patched data (epochWords a slot b)) word.1.toNat = word.2 := by
  refine word_patched data _ ?_ fun word listed => ?_
  · simp only [epochWords, List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq, UInt64.toNat_ofNat]
    exact ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
      by decide, by decide, by decide, by decide, fun _ h => h.elim, List.Pairwise.nil⟩
  · simp only [epochWords, List.mem_cons, List.not_mem_nil, or_false] at listed
    rcases listed with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals
      rw [size]
      dsimp only
      decide

theorem potIsConserved : PotIsConserved := by
  intro d ok
  obtain ⟨x, a, b, r⟩ := ran d ok
  obtain ⟨after, size⟩ := r.configAfter
  have word := config_word _ size a b
  have quote : rewActiveQuote (d.cfgData d.after) = b.pot := by
    rw [after]
    exact word (360, b.pot) (by simp [configWords])
  have roll : rewRollover (d.cfgData d.after) = b.rest := by
    rw [after]
    exact word (368, b.rest) (by simp [configWords])
  refine ⟨r.total ▸ r.priced.enough.1, ?_, r.pot ▸ r.priced.positive, ?_, ?_⟩
  · have enough := r.priced.enough.2
    rw [r.total, r.minBatch] at enough
    exact enough.imp id r.over.mp
  · rw [quote, r.pot]
  · rw [roll, ← r.pot, r.priced.rest, r.total]

theorem opensTheNextEpoch : OpensTheNextEpoch := by
  intro d ok
  obtain ⟨x, a, b, r⟩ := ran d ok
  obtain ⟨old, size, now⟩ := r.epochAfter
  have word := epoch_word old size a d.c.slot b
  obtain ⟨cfgAfter, cfgSize⟩ := r.configAfter
  have cfgWord := config_word _ cfgSize a b
  have at_ : ∀ (off v : UInt64), (off, v) ∈ epochWords a d.c.slot b →
      byteArrayReadU64 (d.epochData d.after) off.toNat = v := fun off v listed => by
    rw [now]
    exact word (off, v) listed
  have cfgAt : ∀ (off v : UInt64), (off, v) ∈ configWords a b →
      byteArrayReadU64 (d.cfgData d.after) off.toNat = v := fun off v listed => by
    rw [cfgAfter]
    exact cfgWord (off, v) listed
  have id : epEpochId (d.epochData d.after) = b.epochId := at_ 40 _ (by simp [epochWords])
  have pot : epQuotePot (d.epochData d.after) = b.pot := at_ 48 _ (by simp [epochWords])
  have virt : epVirtBids (d.epochData d.after) = b.virtBids := at_ 56 _ (by simp [epochWords])
  have cfgKey : a.configKey = d.config.key := r.read.configKey.trans r.named.config
  have epochKey : a.epochKey = d.epoch.key := r.read.epochKey.trans r.named.epoch
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, at_ 64 _ (by simp [epochWords]), at_ 72 _ (by simp [epochWords]),
    at_ 80 _ (by simp [epochWords]), ?_, at_ 96 _ (by simp [epochWords]), at_ 104 _ (by simp [epochWords]), ?_, ?_⟩
  · rw [now, patched_size]
    exact size
  · refine (byteArrayReadU32_eq_u64_toUInt32 _ _).trans ((congrArg UInt64.toUInt32
      (at_ 0 MAGIC_EPOCH.toUInt64 (List.mem_cons_self ..))).trans ?_)
    rfl
  · intro i low high
    have split : epochWords a d.c.slot b = (0, MAGIC_EPOCH.toUInt64) :: (epochWords a d.c.slot b).tail := rfl
    have zeroOff : (0 : UInt64).toNat = 0 := UInt64.toNat_zero
    have step : ∀ (data : ByteArray) (off v : UInt64) (rest : Contract.Words),
        patched data ((off, v) :: rest) = patched (patch data off.toNat (u64ToLeBytes v)) rest := fun _ _ _ _ => rfl
    rw [now, split, step, zeroOff, byte_patched_outside]
    · have zero : (u64ToLeBytes MAGIC_EPOCH.toUInt64)[i - 0]? = some 0 := by
        have : i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
        rcases this with rfl | rfl | rfl | rfl
        all_goals decide
      rw [patch_byte (by omega), ite_eq_left (Nat.zero_le _), zero]
      rfl
    · intro w listed
      simp only [epochWords, List.tail_cons, List.mem_cons, List.not_mem_nil, or_false] at listed
      rcases listed with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals
        left
        dsimp only
        exact Nat.lt_of_lt_of_le high (by decide)
  · have key : byteArrayReadPubkey (d.epochData d.after) 8 = a.configKey := by
      unfold byteArrayReadPubkey
      rw [show byteArrayReadU64 (d.epochData d.after) 8 = a.configKey.w0 from at_ 8 _ (by simp [epochWords]),
        show byteArrayReadU64 (d.epochData d.after) (8 + 8) = a.configKey.w1 from at_ 16 _ (by simp [epochWords]),
        show byteArrayReadU64 (d.epochData d.after) (8 + 16) = a.configKey.w2 from at_ 24 _ (by simp [epochWords]),
        show byteArrayReadU64 (d.epochData d.after) (8 + 24) = a.configKey.w3 from at_ 32 _ (by simp [epochWords])]
    exact key.trans cfgKey
  · rw [id, r.priced.epochId, r.read.previous, r.configData]
  · rw [pot, r.pot]
  · rw [virt, r.virtBids]
  · exact r.virtBids ▸ r.priced.virtSmall
  · rw [show epEndSlot (d.epochData d.after) = b.endSlot from at_ 88 _ (by simp [epochWords]), r.priced.endSlot,
      r.read.slots, r.configData]
  · have key : byteArrayReadPubkey (d.cfgData d.after) 296 = a.epochKey := by
      unfold byteArrayReadPubkey
      rw [show byteArrayReadU64 (d.cfgData d.after) 296 = a.epochKey.w0 from cfgAt 296 _ (by simp [configWords]),
        show byteArrayReadU64 (d.cfgData d.after) (296 + 8) = a.epochKey.w1 from
          cfgAt 304 _ (by simp [configWords]),
        show byteArrayReadU64 (d.cfgData d.after) (296 + 16) = a.epochKey.w2 from
          cfgAt 312 _ (by simp [configWords]),
        show byteArrayReadU64 (d.cfgData d.after) (296 + 24) = a.epochKey.w3 from
          cfgAt 320 _ (by simp [configWords])]
    exact key.trans epochKey
  · rw [id]
    exact cfgAt 352 _ (by simp [configWords])

/-- A written record keeps its lamports, owner and size. -/
theorem Ran.kept (r : Ran d x a b) {i : Fin 10} {spec : AccountSpec (Fin 10)} (sat : spec.Sat x i)
    (program : spec.owner = .program) {words : Contract.Words}
    (listed : (x.key i, words) ∈ [(x.key Start.config, (startConfigWrites a b).words),
      (x.key Start.epoch, (startEpochWrites a d.c.slot b).words)])
    (notCalled : i ∉ [Start.dex, Start.market, Start.dexVault, Start.quoteVault]) :
    d.after.acctOrEmpty (x.key i) = { d.c.acctOrEmpty (x.key i) with data := (d.after.acctOrEmpty (x.key i)).data } ∧
      (d.after.acctOrEmpty (x.key i)).data.size = (d.c.acctOrEmpty (x.key i)).data.size := by
  obtain ⟨old, _, before, after⟩ := r.written sat program listed notCalled
  have now : d.after.acctOrEmpty (x.key i) = { old with data := patched old.data words } := by
    unfold Chain.acctOrEmpty
    rw [after]
  rw [now, before]
  exact ⟨rfl, patched_size ..⟩

theorem nothingElseChanges : NothingElseChanges := by
  intro d ok
  obtain ⟨x, a, b, r⟩ := ran d ok
  obtain ⟨cfgAfter, _⟩ := r.configAfter
  have config := r.kept r.configSat rfl (List.mem_cons_self ..) (by decide)
  have epoch := r.kept r.epochSat rfl (List.mem_cons_of_mem _ (List.mem_cons_self ..)) (by decide)
  rw [r.named.config] at config
  rw [r.named.epoch] at epoch
  refine ⟨fun i out => ?_, config.1, epoch.1, config.2, epoch.2, fun k notConfig notEpoch notCalled => ?_⟩
  · rw [cfgAfter, byte_patched_outside]
    intro w listed
    have bounds : RewOff.activeEpochAcc.toNat = 296 ∧ RewOff.activeEpochId.toNat = 352 ∧
        RewOff.rolloverQuote.toNat = 368 ∧ RewOff.pendingClaims.toNat = 376 := by decide
    simp only [cfgBytes, bounds.1, bounds.2.1, bounds.2.2.1, bounds.2.2.2] at out
    simp only [configWords, List.mem_cons, List.not_mem_nil, or_false] at listed
    rcases listed with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals
      dsimp only [UInt64.toNat_ofNat]
      simp only [UInt64.toNat_ofNat, Nat.reducePow, Nat.reduceMod]
      omega
  · refine r.wrote.others k ?_ ?_
    · simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false, not_or, r.named.config,
        r.named.epoch]
      exact ⟨notConfig, notEpoch⟩
    · rw [passed_eq, r.claim]
      split
      · next yes =>
        rw [r.named.dex, r.named.market, r.named.dexVault, r.named.quoteVault]
        exact notCalled (bne_iff_ne.mp yes)
      · exact List.not_mem_nil

theorem promises : Promises :=
  ⟨onlyTheRewardsAccounts, claimsWhatAccrued, potIsConserved, opensTheNextEpoch, nothingElseChanges,
    refusalChangesNothing⟩

end Percolator.Reward.Proofs.StartEpoch
