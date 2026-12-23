import Percolator.Reward.Proofs.SettleEpochRun
import Percolator.Reward.Proofs.StartEpochPromises

/-!
# Percolator.Reward.Proofs.SettleEpochPromises

Op 3 `SettleEpoch`: proofs of the promises in `Audit/SettleEpoch.lean`.
-/
set_option autoImplicit false

namespace Percolator.Reward.Proofs.SettleEpoch

open LeanSVM LeanSVM.Verify LeanSVM.Verify.VerifiedHandler
open LeanSVM.Verify.HandlerContract LeanSVM.Verify.HandlerContract.Contract
open LeanSVM.Verify.ConstructiveChainAuto LeanSVM.Verify.HandlerCpiWriteback
open Percolator Percolator.RewardModule Percolator.Reward.Handlers Percolator.Reward.Records
open Percolator.Reward.Audit.SettleEpoch
open Percolator.Reward.Proofs.SubmitBid (patched afterWrites_eq patched_size byte_patched_outside word_patched)
open Percolator.Reward.Proofs.StartEpoch (ofNat_eq_iff)

variable {d : Call} {x : Query.Inputs (Fin 6)} {a : SettleRead} {b : SettlePlan}

theorem Ran.data (r : Ran d x a b) (i : Fin 6) : (x.acct i).data = (d.c.acctOrEmpty (x.key i)).data :=
  congrArg ChainAcct.data (r.saw.acct i)

theorem Ran.configSat (r : Ran d x a b) : AccountSpec.Sat x Settle.config ((settleEpoch 0).specs[0]'(by decide)).2 :=
  r.sat ((settleEpoch 0).specs[0]'(by decide)) (List.getElem_mem (by
    show _ < (settleEpoch 0).specs.length
    decide))

theorem Ran.epochSat (r : Ran d x a b) : AccountSpec.Sat x Settle.epoch ((settleEpoch 0).specs[1]'(by decide)).2 :=
  r.sat ((settleEpoch 0).specs[1]'(by decide)) (List.getElem_mem (by
    show _ < (settleEpoch 0).specs.length
    decide))

theorem Ran.escrowSat (r : Ran d x a b) : AccountSpec.Sat x Settle.escrow ((settleEpoch 0).specs[2]'(by decide)).2 :=
  r.sat ((settleEpoch 0).specs[2]'(by decide)) (List.getElem_mem (by
    show _ < (settleEpoch 0).specs.length
    decide))

theorem Ran.configData (r : Ran d x a b) : (x.acct Settle.config).data = d.cfgData d.c := by
  rw [r.data, r.named.config]
  rfl

theorem Ran.epochData (r : Ran d x a b) : (x.acct Settle.epoch).data = d.epochData d.c := by
  rw [r.data, r.named.epoch]
  rfl

theorem Ran.fields (r : Ran d x a b) : a.pot = d.pot ∧ a.total = d.bids ∧ a.virtBids = d.reserve ∧
    a.rate = rewRate (d.cfgData d.c) ∧ a.rollover = rewRollover (d.cfgData d.c) ∧
    a.pending = rewPending (d.cfgData d.c) ∧ a.endSlot = epEndSlot (d.epochData d.c) := by
  rw [r.read.read]
  dsimp only
  rw [r.configData, r.epochData]
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem Ran.paid (r : Ran d x a b) : b.paid.toNat = d.paid := by
  obtain ⟨pot, total, virt, _⟩ := r.fields
  rw [r.priced.paid, pot, total, virt]
  rfl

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
theorem passed_eq (x : Query.Inputs (Fin 6)) (a : SettleRead) (slot : UInt64) (b : SettlePlan) :
    Handler.passedTo x (if a.total != 0 then some burnCall else none) a slot b =
      if a.total != 0 then [x.key Settle.escrow, x.key Settle.mint] else [] := by
  split
  · rfl
  · rfl

/-- A written record of the program: the same account, with the words in its data. -/
theorem Ran.written (r : Ran d x a b) {i : Fin 6} {spec : AccountSpec (Fin 6)} (sat : spec.Sat x i)
    (program : spec.owner = .program) {words : Contract.Words}
    (listed : (x.key i, words) ∈ [(x.key Settle.config, (settleConfigWrites b).words),
      (x.key Settle.epoch, (settleEpochWrites b).words)])
    (notCalled : i ∉ [Settle.escrow, Settle.mint]) :
    ∃ old, d.c.accts (x.key i) = some old ∧ d.c.acctOrEmpty (x.key i) = old ∧
      d.after.accts (x.key i) = some { old with data := patched old.data words } := by
  obtain ⟨old, found, same, _, _⟩ := r.saw.account sat program
  have free : x.key i ∉ Handler.passedTo x (if a.total != 0 then some burnCall else none) a d.c.slot b := by
    rw [passed_eq]
    split
    · intro listed_
      apply notCalled
      simp only [List.mem_cons, List.not_mem_nil, or_false] at listed_ ⊢
      exact listed_.imp (fun h => r.injective h) (fun h => r.injective h)
    · exact List.not_mem_nil
  have after := r.wrote.written _ listed free old found
  rw [afterWrites_eq] at after
  exact ⟨old, found, (r.saw.acct i).symm.trans same, after⟩

def configWords (b : SettlePlan) : Contract.Words :=
  [(344, b.rate), (360, 0), (368, b.rollover), (376, b.pending)]

def epochWords (b : SettlePlan) : Contract.Words := [(0, MAGIC_EPOCH.toUInt64 + 0x100000000), (72, b.paid)]

theorem Ran.configAfter (r : Ran d x a b) :
    d.cfgData d.after = patched (d.cfgData d.c) (configWords b) ∧ (d.cfgData d.c).size = 408 := by
  have words : (settleConfigWrites b).words = configWords b := rfl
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

theorem Ran.epochAfter (r : Ran d x a b) :
    d.epochData d.after = patched (d.epochData d.c) (epochWords b) ∧ (d.epochData d.c).size = 112 := by
  have words : (settleEpochWrites b).words = epochWords b := rfl
  obtain ⟨old, _, before, after⟩ := r.written r.epochSat rfl
    (by
      rw [words]
      exact List.mem_cons_of_mem _ (List.mem_cons_self ..)) (by decide)
  rw [r.named.epoch] at before after
  have now : d.epochData d.after = patched old.data (epochWords b) := by
    unfold Call.epochData Chain.acctOrEmpty
    rw [after]
  refine ⟨by rw [now, ← before]; rfl, ?_⟩
  have exact_ := r.epochSat.exactSize EpochOff.size rfl
  rw [r.epochData] at exact_
  exact (ofNat_eq_iff (Nat.lt_of_le_of_lt (Nat.le_add_right _ _) (d.fits.2.1 d.epoch (by simp)))).mp exact_

theorem config_word (data : ByteArray) (size : data.size = 408) (b : SettlePlan) :
    ∀ word ∈ configWords b, byteArrayReadU64 (patched data (configWords b)) word.1.toNat = word.2 := by
  refine word_patched data _ ?_ fun word listed => ?_
  · simp only [configWords, List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq, UInt64.toNat_ofNat]
    exact ⟨by decide, by decide, by decide, fun _ h => h.elim, List.Pairwise.nil⟩
  · simp only [configWords, List.mem_cons, List.not_mem_nil, or_false] at listed
    rcases listed with rfl | rfl | rfl | rfl
    all_goals
      rw [size]
      dsimp only
      decide

theorem epoch_word (data : ByteArray) (size : data.size = 112) (b : SettlePlan) :
    ∀ word ∈ epochWords b, byteArrayReadU64 (patched data (epochWords b)) word.1.toNat = word.2 := by
  refine word_patched data _ ?_ fun word listed => ?_
  · simp only [epochWords, List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq,
      UInt64.toNat_ofNat]
    exact ⟨by decide, fun _ h => h.elim, List.Pairwise.nil⟩
  · simp only [epochWords, List.mem_cons, List.not_mem_nil, or_false] at listed
    rcases listed with rfl | rfl
    all_goals
      rw [size]
      dsimp only
      decide

theorem onlyAnEndedEpoch : OnlyAnEndedEpoch := by
  intro d ok
  obtain ⟨x, a, b, r⟩ := ran d ok
  have cfg : (x.acct Settle.config).owner = d.pid := by simpa using (r.configSat.owner).trans r.saw.program
  have epoch : (x.acct Settle.epoch).owner = d.pid := by simpa using (r.epochSat.owner).trans r.saw.program
  have vault : (x.acct Settle.escrow).owner = x.key Settle.token := r.escrowSat.owner
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← r.named.config, ← r.saw.acct]
    exact cfg
  · rw [← r.configData]
    exact r.configSat.tag _ _ rfl
  · rw [← r.configData]
    exact r.read.burnMode
  · rw [← r.configData]
    exact UInt64.lt_iff_toNat_lt.mp r.read.open_
  · rw [← r.named.epoch, ← r.configData]
    exact r.read.current.symm
  · rw [← r.named.epoch, ← r.saw.acct]
    exact epoch
  · rw [← r.epochData]
    exact r.epochSat.tag _ _ rfl
  · rw [← r.named.config, ← r.epochData]
    exact r.read.parent
  · rw [← r.epochData]
    exact r.read.unsettled
  · obtain ⟨_, _, _, _, _, _, stop⟩ := r.fields
    rw [← stop]
    exact r.priced.ended
  · rw [← r.named.escrow, ← r.configData]
    exact r.read.escrow
  · rw [← r.named.mint, ← r.configData]
    exact r.read.mint
  · rw [← r.named.token]
    exact r.read.token
  · rw [← r.named.escrow, ← r.saw.acct, vault]
    exact r.read.token

theorem potIsShared : PotIsShared := by
  intro d ok
  obtain ⟨x, a, b, r⟩ := ran d ok
  obtain ⟨pot, total, virt, _, roll, pend, _⟩ := r.fields
  obtain ⟨cfgAfter, cfgSize⟩ := r.configAfter
  obtain ⟨epAfter, epSize⟩ := r.epochAfter
  have cfg := config_word _ cfgSize b
  have quote : rewActiveQuote (d.cfgData d.after) = 0 := by
    rw [cfgAfter]
    exact cfg (360, 0) (by simp [configWords])
  have rolled : rewRollover (d.cfgData d.after) = b.rollover := by
    rw [cfgAfter]
    exact cfg (368, b.rollover) (by simp [configWords])
  have owed : rewPending (d.cfgData d.after) = b.pending := by
    rw [cfgAfter]
    exact cfg (376, b.pending) (by simp [configWords])
  have paid : epQuotePaid (d.epochData d.after) = b.paid := by
    rw [epAfter]
    exact epoch_word _ epSize b (72, b.paid) (by simp [epochWords])
  refine ⟨?_, ?_, quote, ?_, ?_⟩
  · rw [← r.paid, ← pot]
    exact r.priced.share
  · rw [paid, r.paid]
  · rw [owed, r.priced.pending, r.paid, pend]
  · rw [rolled, ← r.paid, r.priced.rollover, roll, pot]

theorem burnsTheBids : BurnsTheBids := by
  intro d ok
  obtain ⟨x, a, b, r⟩ := ran d ok
  obtain ⟨_, total, _⟩ := r.fields
  have called := r.called
  rw [total] at called
  split
  · next none =>
    simp only [none, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, Handler.Called] at called
    exact called
  · next some_ =>
    have some' : (d.bids != 0) = true := bne_iff_ne.mpr some_
    simp only [some', ↓reduceIte, Handler.Called] at called
    obtain ⟨made, is, shape⟩ := called
    refine ⟨made, is, ?_⟩
    have program : x.key burnCall.progSlot = d.token.key := r.named.token
    have entries : (burnCall.entries a d.c.slot b).list.map (fun e => (x.key e.1, e.2)) =
        [(d.escrow.key, true, false), (d.mint.key, true, false), (d.authority.key, false, true)] := by
      rw [← r.named.escrow, ← r.named.mint, ← r.named.authority]
      rfl
    have data : (burnCall.data a d.c.slot b).toBytes = 8 :: u64ToLeBytes d.bids := by
      rw [← total]
      rfl
    rw [program, entries, data] at shape
    exact shape

theorem recordsTheSettlement : RecordsTheSettlement := by
  intro d ok
  obtain ⟨x, a, b, r⟩ := ran d ok
  obtain ⟨epAfter, epSize⟩ := r.epochAfter
  have first : epochWords b = (0, MAGIC_EPOCH.toUInt64 + 0x100000000) :: [(72, b.paid)] := rfl
  have step : ∀ (data : ByteArray) (off v : UInt64) (rest : Contract.Words),
      patched data ((off, v) :: rest) = patched (patch data off.toNat (u64ToLeBytes v)) rest := fun _ _ _ _ => rfl
  have zeroOff : (0 : UInt64).toNat = 0 := UInt64.toNat_zero
  refine ⟨?_, ?_, fun i low quote => ?_⟩
  · have flag : (u64ToLeBytes (MAGIC_EPOCH.toUInt64 + 0x100000000))[4]? = some 1 := by decide
    have four : EpochOff.settled.toNat = 4 := rfl
    unfold epSettled
    rw [epAfter, first, step, zeroOff, four, byte_patched_outside]
    · have inside : 4 < (d.epochData d.c).size := by omega
      rw [patch_byte inside, ite_eq_left (Nat.zero_le 4), Nat.sub_zero, flag]
      rfl
    · intro w listed
      simp only [List.mem_cons, List.not_mem_nil, or_false] at listed
      subst listed
      left
      change 4 < 72
      decide
  · have word := epoch_word _ epSize b (0, MAGIC_EPOCH.toUInt64 + 0x100000000) (List.mem_cons_self ..)
    have old : epMagic (d.epochData d.c) = MAGIC_EPOCH := by
      rw [← r.epochData]
      exact r.epochSat.tag _ _ rfl
    have word' : byteArrayReadU64 (patched (d.epochData d.c) (epochWords b)) 0 =
        MAGIC_EPOCH.toUInt64 + 0x100000000 := by
      simpa only [zeroOff] using word
    rw [old]
    change byteArrayReadU32 (d.epochData d.after) 0 = MAGIC_EPOCH
    rw [epAfter, byteArrayReadU32_eq_u64_toUInt32, word']
    decide
  · rw [epAfter, byte_patched_outside]
    intro w listed
    have at_ : EpochOff.quotePaid.toNat = 72 := rfl
    rw [at_] at quote
    simp only [epochWords, List.mem_cons, List.not_mem_nil, or_false] at listed
    rcases listed with rfl | rfl
    · right
      exact low
    · exact quote

theorem setsTheNextRate : SetsTheNextRate := by
  intro d ok
  obtain ⟨x, a, b, r⟩ := ran d ok
  obtain ⟨pot, total, virt, rate, _⟩ := r.fields
  obtain ⟨cfgAfter, cfgSize⟩ := r.configAfter
  have stored : rewRate (d.cfgData d.after) = b.rate := by
    rw [cfgAfter]
    exact config_word _ cfgSize b (344, b.rate) (by simp [configWords])
  have value : b.rate.toNat = d.newRate := by
    rw [rate_ok r.priced.rate, pot, total, virt, rate]
    rfl
  refine ⟨stored ▸ value, fun low high => ?_⟩
  have most : MAX_RATE_E6.toNat = 1000000000000 := by decide
  have least : MIN_RATE_E6.toNat = 1000 := by decide
  unfold Call.newRate
  simp only [Nat.min_def, Nat.max_def]
  simp only [most, least] at low high ⊢
  repeat' split
  all_goals omega

theorem Ran.keptAll (r : Ran d x a b) {i : Fin 6} {spec : AccountSpec (Fin 6)} (sat : spec.Sat x i)
    (program : spec.owner = .program) {words : Contract.Words}
    (listed : (x.key i, words) ∈ [(x.key Settle.config, (settleConfigWrites b).words),
      (x.key Settle.epoch, (settleEpochWrites b).words)])
    (notCalled : i ∉ [Settle.escrow, Settle.mint]) :
    d.after.acctOrEmpty (x.key i) =
      { d.c.acctOrEmpty (x.key i) with data := (d.after.acctOrEmpty (x.key i)).data } := by
  obtain ⟨old, _, before, after⟩ := r.written sat program listed notCalled
  rw [before]
  unfold Chain.acctOrEmpty
  rw [after]

theorem nothingElseChanges : NothingElseChanges := by
  intro d ok
  obtain ⟨x, a, b, r⟩ := ran d ok
  obtain ⟨_, total, _⟩ := r.fields
  obtain ⟨cfgAfter, _⟩ := r.configAfter
  obtain ⟨epAfter, _⟩ := r.epochAfter
  have cfgKept := r.keptAll r.configSat rfl (List.mem_cons_self ..) (by decide)
  have epKept := r.keptAll r.epochSat rfl (List.mem_cons_of_mem _ (List.mem_cons_self ..)) (by decide)
  rw [r.named.config] at cfgKept
  rw [r.named.epoch] at epKept
  refine ⟨fun i out => ?_, cfgKept, epKept, ?_, ?_, fun k notConfig notEpoch notCalled => ?_⟩
  · rw [cfgAfter, byte_patched_outside]
    intro w listed
    have bounds : RewOff.reserveRateE6.toNat = 344 ∧ RewOff.activeQuote.toNat = 360 ∧
        RewOff.pendingClaims.toNat = 376 := by decide
    simp only [cfgBytes, bounds.1, bounds.2.1, bounds.2.2] at out
    simp only [configWords, List.mem_cons, List.not_mem_nil, or_false] at listed
    rcases listed with rfl | rfl | rfl | rfl
    all_goals
      simp only [UInt64.toNat_ofNat, Nat.reducePow, Nat.reduceMod]
      omega
  · rw [cfgAfter, patched_size]
  · rw [epAfter, patched_size]
  · refine r.wrote.others k ?_ ?_
    · simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false, not_or, r.named.config,
        r.named.epoch]
      exact ⟨notConfig, notEpoch⟩
    · rw [passed_eq, total]
      split
      · next yes =>
        rw [r.named.escrow, r.named.mint]
        simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
        exact notCalled (bne_iff_ne.mp yes)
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
  ⟨onlyAnEndedEpoch, potIsShared, burnsTheBids, recordsTheSettlement, setsTheNextRate, nothingElseChanges,
    refusalChangesNothing⟩

end Percolator.Reward.Proofs.SettleEpoch
