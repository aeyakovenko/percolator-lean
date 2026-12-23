import LeanSVM.Verify.DslAuto
import LeanSVM.Verify.MemBytesCore
import LeanSVM.Verify.TransactionHandlerSignedWorks
import Percolator.Reward.Proofs.StartEpochPromises

/-!
# Percolator.Reward.Proofs.StartEpochWorks

Op 1 `StartEpoch`: it succeeds exactly when it is allowed, given what the runtime grants and the core program accepts.
-/
set_option autoImplicit false

namespace Percolator.Reward.Proofs.StartEpoch

open LeanSVM LeanSVM.Verify LeanSVM.Verify.VerifiedHandler LeanSVM.Verify.VerifiedCpiHandler
open LeanSVM.Verify.HandlerContract LeanSVM.Verify.ConstructiveChainAuto
open scoped LeanSVM.Verify LeanSVM.Verify.Query
open LeanSVM.Verify.DslPdaExt LeanSVM.Verify.DslBoundCpiExt
open Percolator Percolator.RewardModule Percolator.Reward.Handlers Percolator.Reward.Records
open Percolator.Reward.Audit.StartEpoch
open Percolator.Reward.Proofs.Scalar (ofNat_eq_iff)

private theorem allowed (d : Call) (ok : d.ok) : d.Allowed := by
  obtain ⟨own, cfgSize, magic, idle, _, epochOwner, epochSize, blank, core, dex, market, mint, vault, token,
    vaultProgram, vaultOwner, notEscrow⟩ := accountsChecked d ok
  have pot := potChecked d ok
  obtain ⟨x, a, b, r⟩ := ran d ok
  have keys : (d.metas.take 10).map TxAccMeta.key = List.ofFn x.key := r.saw.keys
  have writable : ∀ i : Fin 10, ∀ spec : AccountSpec (Fin 10), spec.Sat x i → spec.writable = true →
      metaIsWritable d.metas (x.key i) = true := fun i spec sat yes => (r.saw.writable i).symm.trans (sat.writable yes)
  have funded : ∀ i : Fin 10, ∀ spec : AccountSpec (Fin 10), spec.Sat x i → spec.owner.needsLamports = true →
      (d.c.acctOrEmpty (x.key i)).lamports ≠ 0 := fun i spec sat yes => by
    rw [← r.saw.acct]
    exact sat.lamports yes
  have record : ∀ i : Fin 10, ∀ spec : AccountSpec (Fin 10), spec.Sat x i → spec.owner.needsLamports = true →
      ∀ key, x.key i = key → ∀ (size : UInt64) (tag : UInt32), (d.c.acctOrEmpty key).owner = d.pid →
      (d.c.acctOrEmpty key).data.size = size.toNat → byteArrayReadU32 (d.c.acctOrEmpty key).data 0 = tag →
      IsRecord (d.c.acctOrEmpty key) d.pid size tag := fun i spec sat yes key named size tag own sized tagged =>
    ⟨named ▸ funded i spec sat yes, own, sized, tagged⟩
  have fits : d.total < 2 ^ 64 := by
    rw [← r.total]
    exact r.priced.fits
  have slot : d.c.slot.toNat + d.config.before.epochSlots.toNat < 2 ^ 64 := by
    change d.c.slot.toNat + (rewEpochSlots (d.cfgData d.c)).toNat < 2 ^ 64
    rw [← r.configData, ← r.read.slots, ← r.priced.endSlot]
    exact b.endSlot.toNat_lt
  have number : d.config.before.activeEpochId.toNat + 1 < 2 ^ 64 := by
    change (rewActiveEpochId (d.cfgData d.c)).toNat + 1 < 2 ^ 64
    rw [← r.configData, ← r.read.previous, ← r.priced.epochId]
    exact b.epochId.toNat_lt
  have floor : d.pot * d.config.before.rate.toNat / 1000000 < 2 ^ 64 := by
    change d.pot * (rewRate (d.cfgData d.c)).toNat / 1000000 < 2 ^ 64
    have held := pot.2.2.2.1
    have now : (rewActiveQuote (d.cfgData d.committed)).toNat = b.pot.toNat := by
      obtain ⟨after, size⟩ := r.configAfter
      have word := config_word (d.cfgData d.c) size a b (360, b.pot) (by simp [configWords])
      change (byteArrayReadU64 (d.cfgData d.committed) 360).toNat = _
      rw [after]
      exact congrArg UInt64.toNat word
    rw [← held, now, ← r.configData, ← r.read.rate]
    exact r.priced.floor
  refine
    { count := r.ten
      distinct := ?_
      writable := ⟨?_, ?_, ?_⟩
      config := ⟨record _ _ r.configSat rfl _ r.named.config _ _ own cfgSize magic, idle⟩
      blank := record _ _ r.epochSat rfl _ r.named.epoch _ _ epochOwner epochSize blank
      accounts := ⟨core, dex, market, mint, vault, token⟩
      notEscrow := notEscrow
      vault := ⟨?_, vaultProgram, ?_, vaultOwner⟩
      authority := ?_
      pot := ⟨fits, pot.1, pot.2.1, pot.2.2.1, floor⟩
      room := ⟨slot, number⟩ }
  · have all : d.metas.take 10 = d.metas := List.take_of_length_le (Nat.le_of_eq r.ten)
    unfold Attempt.Distinct
    rw [← all, keys]
    exact r.distinct
  · change metaIsWritable d.metas d.config.key = true
    exact r.named.config ▸ writable _ _ r.configSat rfl
  · change metaIsWritable d.metas d.epoch.key = true
    exact r.named.epoch ▸ writable _ _ r.epochSat rfl
  · change metaIsWritable d.metas d.quoteVault.key = true
    exact r.named.quoteVault ▸ writable _ _ r.vaultSat rfl
  · change (d.c.acctOrEmpty d.quoteVault.key).lamports ≠ 0
    exact r.named.quoteVault ▸ funded _ _ r.vaultSat rfl
  · have size := UInt64.le_iff_toNat_le.mp (r.vaultSat.minSize (by decide))
    rw [r.data, r.named.quoteVault] at size
    exact Nat.le_trans size (by
      rw [UInt64.toNat_ofNat']
      exact Nat.mod_le _ _)
  · have valid := (Bool.and_eq_true_iff.mp r.address).2
    rw [← r.named.config, ← r.named.authority, ← r.saw.program]
    change _ = true
    have data : (x.acct Start.config).data = d.cfgData d.c := r.configData
    rw [show d.config.before.pdaBump = byteArrayRead (x.acct Start.config).data Rec.Reward.pdaBumpOff.toNat by
      rw [data]
      rfl]
    exact valid

/-- A call with another number of accounts than ten is refused. -/
private theorem tenOnly : Call.ExactlyThisManyAccounts := by
  intro d ok
  obtain ⟨st, post, same, stack, now, time, none, caller, privileges, lens, rent, policy, unlinked, run, after,
    recorded⟩ := d.ran ok
  rw [dispatch_eq d.fits same d.opcode.1 d.opcode.2] at run
  exact (RanCalling.exactly (entry := handleStartEpoch) d.fits
    ⟨st, post, same, stack, now, time, none, caller, privileges, lens, rent, policy, unlinked, run, after, recorded⟩
    (by decide)).1

theorem onlyIf : OnlyIf := ⟨allowed, tenOnly⟩

/-- What the checks read from an allowed call. -/
def readOf (d : Call) : StartRead :=
  { claim := d.claim, over := decide d.over, rollover := rewRollover (d.cfgData d.c)
    minBatch := rewMinBatch (d.cfgData d.c), rate := rewRate (d.cfgData d.c)
    slots := rewEpochSlots (d.cfgData d.c), previous := rewActiveEpochId (d.cfgData d.c)
    configKey := d.config.key, epochKey := d.epoch.key }

private theorem branch_ok {ι α : Type} {l : Nat} {q : Bool} {yes no : Query ι l α} {x : Query.Inputs ι}
    (first : ∃ a, yes.eval x = .ok a) (second : ∃ a, no.eval x = .ok a) :
    ∃ a, (Query.branch q yes no).eval x = .ok a := by
  rw [branch_eval]
  cases q
  · exact second
  · exact first

private theorem bind_ok {ι α β : Type} {l : Nat} {q : Query ι l α} {f : α → Query ι l β} {x : Query.Inputs ι}
    (first : ∃ a, q.eval x = .ok a) (rest : ∀ a, ∃ b, (f a).eval x = .ok b) : ∃ b, (q >>= f).eval x = .ok b := by
  obtain ⟨a, ha⟩ := first
  obtain ⟨b, hb⟩ := rest a
  exact ⟨b, Query.query_bind.mpr ⟨a, ha, hb⟩⟩

theorem market_exists (x : Query.Inputs (Fin 10)) : ∃ m, marketRead.eval x = .ok m := by
  unfold marketRead
  refine bind_ok ⟨_, rfl⟩ fun ours => bind_ok ⟨_, rfl⟩ fun size => bind_ok (branch_ok ?_ ?_) fun live =>
    bind_ok (branch_ok ?_ ?_) fun accrued => bind_ok (branch_ok ?_ ?_) fun over => ⟨_, rfl⟩
  all_goals exact ⟨_, rfl⟩

theorem read_ok {d : Call} (A : d.Allowed) {x : Query.Inputs (Fin 10)} (saw : Saw x d.c d.metas d.sg d.ix d.pid)
    (named : Keys d x) : startRead.eval x = .ok (readOf d) := by
  have cfg : (x.acct Start.config).data = d.cfgData d.c := by
    rw [saw.acct, named.config]
    rfl
  have market : (x.acct Start.market).data = d.marketData := by
    rw [saw.acct, named.market]
    rfl
  have live : Live x ↔ d.live := by
    have owner : (x.acct Start.market).owner = (d.c.acctOrEmpty d.market.key).owner := by
      rw [saw.acct, named.market]
    unfold Live Call.live
    rw [owner, named.core, market, named.dex, named.authority, cfg]
    exact Iff.rfl
  have size : (x.acct Start.market).data.size < 2 ^ 64 := by
    rw [saw.acct, named.market]
    exact d.small Start.market
  obtain ⟨m, hm⟩ := market_exists x
  obtain ⟨accrued, over⟩ := market_ok hm size
  have value : m = { accrued := d.claim, over := decide d.over } := by
    obtain ⟨a, o⟩ := m
    have claim : a = d.claim := by
      unfold Call.claim
      rw [show a = _ from accrued, market]
      by_cases yes : d.live
      · rw [ite_eq_left (live.mpr yes), ite_eq_left yes]
        rfl
      · rw [ite_eq_right (fun h => yes (live.mp h)), ite_eq_right yes]
    have ended : o = decide d.over := by
      rw [Bool.eq_iff_iff, decide_eq_true_eq]
      refine over.trans ?_
      unfold Call.over
      rw [market, live]
      exact Iff.rfl
    rw [claim, ended]
  rw [value] at hm
  have idle : rewActiveQuote (d.cfgData d.c) = 0 := A.config.2
  obtain ⟨core, dex, mkt, mint, vault, token⟩ := A.accounts
  have vaultOwner : (d.c.acctOrEmpty d.quoteVault.key).splOwner = d.authority.key := A.vault.2.2.2
  have held : byteArrayReadPubkey (x.acct Start.quoteVault).data 32 = x.key Start.authority := by
    rw [saw.acct, named.quoteVault, named.authority]
    exact vaultOwner
  have apart : x.key Start.dexVault ≠
      byteArrayReadPubkey (d.cfgData d.c) Rec.Reward.targetEscrowOff.toNat := by
    rw [named.dexVault]
    exact A.notEscrow
  unfold startRead
  svm_query_ok [LeanSVM.Verify.DslPubkeyQuery.readKey, LeanSVM.Verify.DslPubkeyQuery.pubkeyField, hm]
  simp only [cfg, named.core, named.dex, named.market, named.quoteMint, named.token, named.config, named.epoch]
  refine ⟨idle, decide_eq_true core, decide_eq_true dex, decide_eq_true mkt, decide_eq_true mint,
    decide_eq_true (named.quoteVault.trans vault), ?_, decide_eq_true held, by simpa using apart, rfl⟩
  rw [token]
  exact (DslArith.pubkeyEq4_eq_true_iff _ _).mpr rfl

private theorem then_ok {α β : Type} {v : Query.Scalar α} {f : α → Query.Scalar β} {a : α} (first : v.eval = .ok a)
    (rest : ∃ b, (f a).eval = .ok b) : ∃ b, (v >>= f).eval = .ok b := by
  obtain ⟨b, hb⟩ := rest
  exact ⟨b, Query.Scalar.eval_ok_bind.mpr ⟨a, first, hb⟩⟩

theorem plan_ok {d : Call} (A : d.Allowed) : ∃ b, (startPlan (readOf d) d.c.slot).eval = .ok b := by
  obtain ⟨fits, some_, batch, positive, floor⟩ := A.pot
  obtain ⟨slot, number⟩ := A.room
  have potEq : d.pot = if d.dust ∨ (rewRate (d.cfgData d.c)).toNat < 250000 then d.total
      else min d.total (MAX_VIRT_BIDS.toNat * 1000000 / (rewRate (d.cfgData d.c)).toNat) := rfl
  have sum : (readOf d).rollover.toNat + (readOf d).claim.toNat = d.total := rfl
  have added : (Query.Scalar.add (readOf d).rollover (readOf d).claim).eval =
      .ok ((readOf d).rollover + (readOf d).claim) := by
    change (if (readOf d).rollover.toNat + (readOf d).claim.toNat < 2 ^ 64 then _ else _) = _
    exact ite_eq_left (sum ▸ fits)
  generalize hTotal : (readOf d).rollover + (readOf d).claim = total at added
  have value : total.toNat = d.total := by
    rw [← hTotal, UInt64.toNat_add, sum, Nat.mod_eq_of_lt fits]
  have enough : (decide (total > 0) && (decide (total ≥ (readOf d).minBatch) || (readOf d).over)) = true := by
    rw [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, decide_eq_true_eq]
    refine ⟨UInt64.lt_iff_toNat_lt.mpr (value.symm ▸ some_), batch.imp (fun h => ?_) decide_eq_true⟩
    exact UInt64.le_iff_toNat_le.mpr (value.symm ▸ h)
  have dusty : ((readOf d).over && (decide (total < (readOf d).minBatch) || total == 1)) = true ↔ d.dust := by
    unfold Call.dust
    rw [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq, ← value, ← UInt64.toNat_inj,
      UInt64.lt_iff_toNat_lt]
    exact and_congr decide_eq_true_iff Iff.rfl
  generalize hDust : ((readOf d).over && (decide (total < (readOf d).minBatch) || total == 1)) = dust at dusty
  have low : ((readOf d).rate < 250000) ↔ (rewRate (d.cfgData d.c)).toNat < 250000 := UInt64.lt_iff_toNat_lt
  have capped : ∃ cap : UInt64, (Query.Scalar.ite (dust || decide ((readOf d).rate < 250000)) (Query.Scalar.pure total)
        (Query.Scalar.mulDiv MAX_VIRT_BIDS 1000000 (readOf d).rate)).eval = .ok cap ∧
      (Nat.min total.toNat cap.toNat = d.pot) := by
    by_cases whole : d.dust ∨ (rewRate (d.cfgData d.c)).toNat < 250000
    · have yes : (dust || decide ((readOf d).rate < 250000)) = true := by
        rw [Bool.or_eq_true, decide_eq_true_eq]
        exact whole.imp dusty.mpr low.mpr
      refine ⟨total, ?_, ?_⟩
      · rw [yes]
        rfl
      · rw [potEq]
        rw [ite_eq_left whole, value]
        exact Nat.min_self _
    · have no : (dust || decide ((readOf d).rate < 250000)) = false := by
        rw [Bool.or_eq_false_iff, decide_eq_false_iff_not]
        exact ⟨Bool.eq_false_iff.mpr fun h => whole (Or.inl (dusty.mp h)), fun h => whole (Or.inr (low.mp h))⟩
      have big : 250000 ≤ (rewRate (d.cfgData d.c)).toNat := Nat.le_of_not_lt fun h => whole (Or.inr h)
      have quotient : MAX_VIRT_BIDS.toNat * (1000000 : UInt64).toNat / (readOf d).rate.toNat < 2 ^ 64 :=
        Nat.lt_of_le_of_lt (Nat.div_le_div_left big (by decide)) (by decide)
      have nonzero : (readOf d).rate ≠ 0 := fun h => by
        have zero : (rewRate (d.cfgData d.c)).toNat = 0 := congrArg UInt64.toNat h
        omega
      refine ⟨UInt64.ofNat (MAX_VIRT_BIDS.toNat * (1000000 : UInt64).toNat / (readOf d).rate.toNat), ?_, ?_⟩
      · rw [no]
        change (if (readOf d).rate ≠ 0 ∧ _ then _ else _) = _
        exact ite_eq_left ⟨nonzero, quotient⟩
      · rw [potEq]
        rw [ite_eq_right whole, value, UInt64.toNat_ofNat', Nat.mod_eq_of_lt quotient]
        rfl
  obtain ⟨cap, hCap, least⟩ := capped
  have picked : (if total ≤ cap then total else cap).toNat = d.pot := by
    rw [← least]
    by_cases le : total ≤ cap
    · rw [ite_eq_left le]
      exact (Nat.min_eq_left (UInt64.le_iff_toNat_le.mp le)).symm
    · rw [ite_eq_right le]
      exact (Nat.min_eq_right (Nat.le_of_lt (Nat.lt_of_not_le fun h => le (UInt64.le_iff_toNat_le.mpr h)))).symm
  have smallest : (Query.Scalar.min total cap).eval = .ok (if total ≤ cap then total else cap) := rfl
  generalize (if total ≤ cap then total else cap) = won at picked smallest
  have nonempty : decide (won > 0) = true :=
    decide_eq_true (UInt64.lt_iff_toNat_lt.mpr (picked.symm ▸ positive))
  have divided : (Query.Scalar.mulDiv won (readOf d).rate 1000000).eval =
      .ok (UInt64.ofNat (won.toNat * (readOf d).rate.toNat / (1000000 : UInt64).toNat)) := by
    change (if (1000000 : UInt64) ≠ 0 ∧ _ then _ else _) = _
    exact ite_eq_left ⟨by decide, picked.symm ▸ floor⟩
  have ends : (Query.Scalar.add d.c.slot (readOf d).slots).eval = .ok (d.c.slot + (readOf d).slots) := by
    change (if d.c.slot.toNat + (readOf d).slots.toNat < 2 ^ 64 then _ else _) = _
    exact ite_eq_left slot
  have next : (Query.Scalar.add (readOf d).previous 1).eval = .ok ((readOf d).previous + 1) := by
    change (if (readOf d).previous.toNat + (1 : UInt64).toNat < 2 ^ 64 then _ else _) = _
    exact ite_eq_left number
  unfold startPlan
  refine then_ok added (then_ok (a := ()) (Query.Scalar.eval_ok_require.mpr enough) ?_)
  dsimp only
  rw [hDust]
  exact then_ok hCap (then_ok smallest (then_ok (a := ()) (Query.Scalar.eval_ok_require.mpr nonempty)
    (then_ok divided (then_ok ends (then_ok next ⟨_, rfl⟩)))))

theorem works : Works := by
  intro d A grants core
  have count : 10 ≤ d.metas.length := d.enough
  let x := Query.trailingInputs d.c d.metas d.sg d.ix d.pid (prefixIndex 10 count) 10
  have saw : Saw x d.c d.metas d.sg d.ix d.pid := by
    have s := Saw.of_inputs (c := d.c) (ms := d.metas) (sg := d.sg) (ix := d.ix) (pid := d.pid) count
    exact ⟨s.keys, s.acct, s.writable, s.signer, s.data, s.program⟩
  have keys : (d.metas.take 10).map TxAccMeta.key = List.ofFn x.key := saw.keys
  have named : Keys d x :=
    ⟨(d.key_eq saw Start.config).symm, (d.key_eq saw Start.epoch).symm, (d.key_eq saw Start.dex).symm,
      (d.key_eq saw Start.market).symm, (d.key_eq saw Start.authority).symm, (d.key_eq saw Start.quoteMint).symm,
      (d.key_eq saw Start.dexVault).symm, (d.key_eq saw Start.quoteVault).symm, (d.key_eq saw Start.token).symm,
      (d.key_eq saw Start.core).symm⟩
  have unique : ((d.metas.take 10).map TxAccMeta.key).Nodup := by
    rw [List.take_of_length_le (Nat.le_of_eq A.count)]
    exact A.distinct
  have injective : Function.Injective x.key := by
    have nodup : (List.ofFn x.key).Nodup := keys ▸ unique
    have apart := List.pairwise_iff_getElem.mp nodup
    intro i j same
    rcases Nat.lt_trichotomy i.val j.val with less | equal | more
    · exact (apart i.val j.val (by simp) (by simp) less (by
        rw [List.getElem_ofFn, List.getElem_ofFn]
        exact same)).elim
    · exact Fin.ext equal
    · exact (apart j.val i.val (by simp) (by simp) more (by
        rw [List.getElem_ofFn, List.getElem_ofFn]
        exact same.symm)).elim
  have aConfig : x.acct Start.config = d.c.acctOrEmpty d.config.key := by rw [saw.acct, named.config]
  have aEpoch : x.acct Start.epoch = d.c.acctOrEmpty d.epoch.key := by rw [saw.acct, named.epoch]
  have aVault : x.acct Start.quoteVault = d.c.acctOrEmpty d.quoteVault.key := by rw [saw.acct, named.quoteVault]
  have exactly : ∀ (i : Fin 10) (w : UInt64), (x.acct i).data.size = w.toNat → UInt64.ofNat (x.acct i).data.size = w :=
    fun i w h => by rw [h, UInt64.ofNat_toNat]
  have configSize : UInt64.ofNat (x.acct Start.config).data.size = Rec.Reward.size :=
    exactly _ _ (by rw [aConfig]; exact A.config.1.2.2.1)
  have epochSize : UInt64.ofNat (x.acct Start.epoch).data.size = Rec.Epoch.size :=
    exactly _ _ (by rw [aEpoch]; exact A.blank.2.2.1)
  have writable : ∀ i : Fin 10, x.key i ∈ [d.config.key, d.epoch.key, d.quoteVault.key] → x.writable i = true :=
    fun i listed => (saw.writable i).trans (by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at listed
      rcases listed with h | h | h
      · rw [h]
        exact A.writable.1
      · rw [h]
        exact A.writable.2.1
      · rw [h]
        exact A.writable.2.2)
  have sat : ∀ q ∈ (startEpoch d.c.slot).specs, q.2.Sat x q.1 := by
    refine List.forall_mem_cons.2 ⟨
      { signer := fun h => (nomatch h), magic := fun _ _ h => (nomatch h)
        writable := fun _ => writable _ (named.config ▸ List.mem_cons_self ..)
        owner := by
          change (x.acct Start.config).owner = x.pid
          rw [aConfig, saw.program]
          exact A.config.1.2.1
        minSize := fun _ => by
          change Rec.Reward.size ≤ UInt64.ofNat (x.acct Start.config).data.size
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
        writable := fun _ => writable _ (named.epoch ▸ List.mem_cons_of_mem _ (List.mem_cons_self ..))
        owner := by
          change (x.acct Start.epoch).owner = x.pid
          rw [aEpoch, saw.program]
          exact A.blank.2.1
        minSize := fun _ => by
          change Rec.Epoch.size ≤ UInt64.ofNat (x.acct Start.epoch).data.size
          rw [epochSize]
          exact UInt64.le_refl _
        tag := fun _ _ h => by
          cases h
          rw [aEpoch]
          exact A.blank.2.2.2
        lamports := fun _ => by
          rw [aEpoch]
          exact A.blank.1
        exactSize := fun _ h => by
          cases h
          exact epochSize },
      List.forall_mem_cons.2 ⟨
      { signer := fun h => (nomatch h), magic := fun _ _ h => (nomatch h), tag := fun _ _ h => (nomatch h)
        writable := fun _ => writable _ (named.quoteVault ▸
          List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
        owner := by
          change (x.acct Start.quoteVault).owner = x.key Start.token
          rw [aVault, named.token, A.accounts.2.2.2.2.2]
          exact A.vault.2.1
        minSize := fun _ => by
          change 165 ≤ UInt64.ofNat (x.acct Start.quoteVault).data.size
          have small : (x.acct Start.quoteVault).data.size < 2 ^ 64 := by
            rw [aVault, ← named.quoteVault]
            exact d.key_eq saw Start.quoteVault ▸ d.small Start.quoteVault
          rw [UInt64.le_iff_toNat_le, UInt64.toNat_ofNat_of_lt' small, aVault]
          exact A.vault.2.2.1
        lamports := fun _ => by
          rw [aVault]
          exact A.vault.1
        exactSize := fun _ h => (nomatch h) },
      fun _ none => (nomatch none)⟩⟩⟩
  have hRead : startRead.eval x = .ok (readOf d) := read_ok A saw named
  obtain ⟨b, hComp⟩ := plan_ok A
  have address : (startAuthority.storedBump Start.config Rec.Reward.pdaBumpOff).matchesPda x = true := by
    refine Bool.and_eq_true_iff.mpr ⟨decide_eq_true ?_, ?_⟩
    · rw [aConfig, saw.program]
      exact A.config.1.2.1
    · have held := A.authority
      rw [← named.config, ← named.authority, ← saw.program] at held
      have data : d.config.before.pdaBump =
          byteArrayRead (x.acct Start.config).data Rec.Reward.pdaBumpOff.toNat := by
        rw [aConfig]
        rfl
      rw [data] at held
      exact held
  have bounded : (startAuthority.storedBump Start.config Rec.Reward.pdaBumpOff).bounded x := by
    have size : Rec.Reward.pdaBumpOff.toNat + 1 ≤ (UInt64.ofNat (x.acct Start.config).data.size).toNat := by
      rw [configSize]
      decide
    change (startAuthority.withBump (.field Start.config Rec.Reward.pdaBumpOff)).bounded x
    exact ⟨⟨trivial, trivial, trivial, trivial, size⟩, trivial⟩
  have inside : claimCall.target.fits x := by
    change Rec.Reward.percProgOff.toNat + 32 ≤ (UInt64.ofNat (x.acct Start.config).data.size).toNat
    rw [configSize]
    decide
  let dep : Deployment :=
    { progId := d.pid, entrypoint := Handlers.dispatch, isOffCurve := fun _ => False, isProgPda := fun _ => False
      userSigns := fun _ => True, pdaSigns := fun _ => False }
  have routed : dep.entrypoint ACC_MEM_LO
        (Handler.start d.c d.metas d.sg d.ix d.pid d.cpi d.linked d.returns) =
      startEntry ACC_MEM_LO (Handler.start d.c d.metas d.sg d.ix d.pid d.cpi d.linked d.returns) := by
    have same : (Handler.start d.c d.metas d.sg d.ix d.pid d.cpi d.linked d.returns).mem =
      (serializeTx d.c d.metas d.sg d.ix d.pid).mem := rfl
    change Handlers.dispatch ACC_MEM_LO _ = _
    rw [dispatch_eq d.fits same d.opcode.1 d.opcode.2]
    change CheckedDispatch.exactly Start.count handleStartEpoch Err.invalidArgument ACC_MEM_LO _ = _
    rw [CheckedDispatch.exactly_run (pid := d.pid) d.fits same, ite_eq_right (by simp [A.count, Start.count]),
      ite_eq_right (by simp [A.count, Start.count]), handle_eq]
  have paid : (readOf d).claim = d.claim := rfl
  have program : x.key claimCall.progSlot = d.core.key := named.core
  have target : claimCall.target.eval x = d.core.key := by
    change byteArrayReadPubkey (x.acct Start.config).data Rec.Reward.percProgOff.toNat = d.core.key
    rw [aConfig]
    exact A.accounts.1.symm
  have when_ : ((readOf d).claim != 0) = true → d.claim ≠ 0 := fun h => bne_iff_ne.mp h
  obtain ⟨_, _, _, _, _, post, success, _⟩ :=
    Handler.works_signed (c := d.c) (ms := d.metas) (sg := d.sg) (ix := d.ix) startEpoch (call := claimCall)
      (when_ := fun a _ _ => a.claim != 0) (dupErr := PErr.aliasedAccounts) (start_safe _) (start_bounded _)
      claim_sized dep (cpi := d.cpi) (linked := d.linked) (returns := d.returns) d.policy d.unlinked routed
      (fun _ _ => Or.inl ⟨trivial, id⟩) d.fits count unique
      (by
        change 1 ≤ d.ix.size
        exact d.opcode.1)
      (v := readOf d) (new := b) bounded address sat
      (fun q hq => by
        obtain rfl := List.mem_singleton.mp hq
        exact fun same => absurd (injective same) (by decide)) hRead hComp
      (fun yes => by
        refine
          { program := program.trans target.symm
            different := ?_
            writable := fun e listed flag => ?_
            signed := fun e listed flag => ?_ }
        · change ([Start.dex, Start.market, Start.authority, Start.quoteMint, Start.dexVault, Start.quoteVault,
            Start.token].map x.key).Nodup
          refine List.pairwise_map.mpr (List.Pairwise.imp
            (fun {a b : Fin 10} (ne : a ≠ b) same => ne (injective same)) ?_)
          decide
        · have granted : ∀ i : Fin 10, x.key i ∈ [d.dex.key, d.market.key, d.dexVault.key, d.quoteVault.key] →
              x.writable i = true ∧ (x.acct i).executable = false := fun i listed => by
            obtain ⟨dw, mw, vw, qw, de, me, ve, qe⟩ := grants (when_ yes)
            have both : metaIsWritable d.metas (x.key i) = true ∧ (d.c.acctOrEmpty (x.key i)).executable = false := by
              simp only [List.mem_cons, List.not_mem_nil, or_false] at listed
              rcases listed with h | h | h | h
              · rw [h]
                exact ⟨dw, de⟩
              · rw [h]
                exact ⟨mw, me⟩
              · rw [h]
                exact ⟨vw, ve⟩
              · rw [h]
                exact ⟨qw, qe⟩
            obtain ⟨w, ex⟩ := both
            exact ⟨(saw.writable i).trans w, by rw [saw.acct]; exact ex⟩
          change e ∈ [(Start.dex, true, false), (Start.market, true, false), (Start.authority, false, true),
            (Start.quoteMint, false, false), (Start.dexVault, true, false), (Start.quoteVault, true, false),
            (Start.token, false, false)] at listed
          simp only [List.mem_cons, List.not_mem_nil, or_false] at listed
          rcases listed with rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · exact granted _ (named.dex ▸ by simp)
          · exact granted _ (named.market ▸ by simp)
          · cases flag
          · cases flag
          · exact granted _ (named.dexVault ▸ by simp)
          · exact granted _ (named.quoteVault ▸ by simp)
          · cases flag
        · change e ∈ [(Start.dex, true, false), (Start.market, true, false), (Start.authority, false, true),
            (Start.quoteMint, false, false), (Start.dexVault, true, false), (Start.quoteVault, true, false),
            (Start.token, false, false)] at listed
          simp only [List.mem_cons, List.not_mem_nil, or_false] at listed
          rcases listed with rfl | rfl | rfl | rfl | rfl | rfl | rfl
          all_goals first
            | (cases flag; done)
            | exact List.mem_cons_self ..)
      (fun yes c₁ wrote => by
        have held := core (when_ yes) c₁ (fun k notConfig notEpoch => wrote.others k (by
          change k ∉ [x.key Start.config, x.key Start.epoch]
          rw [named.config, named.epoch]
          simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
          exact ⟨notConfig, notEpoch⟩))
        have data : (claimCall.data (readOf d) d.c.slot b).toBytes = IxOp.claimReward :: u64ToLeBytes d.claim := rfl
        have accounts : Handler.calledWith x claimCall (readOf d) d.c.slot b =
            [(d.dex.key, true, false), (d.market.key, true, false), (d.authority.key, false, true),
              (d.quoteMint.key, false, false), (d.dexVault.key, true, false), (d.quoteVault.key, true, false),
              (d.token.key, false, false)] := by
          rw [← named.dex, ← named.market, ← named.authority, ← named.quoteMint, ← named.dexVault,
            ← named.quoteVault, ← named.token]
          rfl
        rw [target, data, accounts]
        exact held)
      (inside := inside)
  have run := routed.trans success
  exact ⟨post, run⟩

/-- The config and the new epoch keep their lamports, so the end of the transaction leaves them as the instruction
    did. -/
private theorem survive (d : Call) (ok : d.ok) :
    d.after.acctOrEmpty d.config.key = d.committed.acctOrEmpty d.config.key ∧
    d.after.acctOrEmpty d.epoch.key = d.committed.acctOrEmpty d.epoch.key := by
  have A := allowed d ok
  obtain ⟨_, config, epoch, _⟩ := framed d ok
  refine ⟨d.after_acct ok (.inl ?_), d.after_acct ok (.inl ?_)⟩
  · rw [config]
    exact A.config.1.1
  · rw [epoch]
    exact A.blank.1

theorem potIsConserved : PotIsConserved := by
  intro d ok
  have held : d.config.after = Rec.Reward.readBytes (d.cfgData d.committed) :=
    congrArg (fun a : ChainAcct => Rec.Reward.readBytes a.data) (survive d ok).1
  have pot := potChecked d ok
  rw [held]
  exact ⟨pot.2.2.2.1, pot.2.2.2.2⟩

private theorem only_config (d : Call) (ok : d.ok) :
    Rec.Reward.readBytes (d.cfgData d.committed) = { d.config.before with
      activeEpochAcc := d.epoch.key, activeEpochId := d.config.before.activeEpochId + 1,
      activeQuote := (Rec.Reward.readBytes (d.cfgData d.committed)).activeQuote,
      rollover := (Rec.Reward.readBytes (d.cfgData d.committed)).rollover } := by
  have written := epochWritten d ok
  obtain ⟨_, _, _, _, number, _, _, _, _, _, _, _, _, _, named, current⟩ := written
  have h := (framed d ok).1
  have outside : ∀ {j : Nat}, j < 296 ∨ (328 ≤ j ∧ j < 352) ∨ 376 ≤ j → ¬ cfgBytes j := fun {j} out => by
    have bounds : Rec.Reward.activeEpochAccOff.toNat = 296 ∧ Rec.Reward.activeEpochIdOff.toNat = 352 ∧
        Rec.Reward.rolloverOff.toNat = 368 ∧ Rec.Reward.pendingClaimsOff.toNat = 376 := by decide
    simp only [cfgBytes, bounds.1, bounds.2.1, bounds.2.2.1, bounds.2.2.2]
    omega
  have next : byteArrayReadU64 (d.cfgData d.committed) 352 = d.config.before.activeEpochId + 1 := by
    have small := (allowed d ok).room.2
    refine UInt64.toNat_inj.mp ?_
    rw [UInt64.toNat_add]
    change (rewActiveEpochId (d.cfgData d.committed)).toNat =
      (d.config.before.activeEpochId.toNat + 1) % 2 ^ 64
    rw [current, number, Nat.mod_eq_of_lt small]
    rfl
  unfold Rec.Reward.readBytes
  rw [Rec.Reward.mk.injEq]
  refine ⟨h 4 (by unfold cfgBytes; decide),
    h 5 (by unfold cfgBytes; decide),
    h 6 (by unfold cfgBytes; decide),
    h 7 (by unfold cfgBytes; decide),
    MemBytes.byteArrayReadPubkey_congr fun i hi => h (8 + i) (outside (by omega)),
    MemBytes.byteArrayReadPubkey_congr fun i hi => h (40 + i) (outside (by omega)),
    MemBytes.byteArrayReadPubkey_congr fun i hi => h (72 + i) (outside (by omega)),
    MemBytes.byteArrayReadPubkey_congr fun i hi => h (104 + i) (outside (by omega)),
    MemBytes.byteArrayReadPubkey_congr fun i hi => h (136 + i) (outside (by omega)),
    MemBytes.byteArrayReadPubkey_congr fun i hi => h (168 + i) (outside (by omega)),
    MemBytes.byteArrayReadPubkey_congr fun i hi => h (200 + i) (outside (by omega)),
    MemBytes.byteArrayReadPubkey_congr fun i hi => h (232 + i) (outside (by omega)),
    MemBytes.byteArrayReadPubkey_congr fun i hi => h (264 + i) (outside (by omega)),
    ?_,
    MemBytes.byteArrayReadU64_congr fun i hi => h (328 + i) (outside (by omega)),
    MemBytes.byteArrayReadU64_congr fun i hi => h (336 + i) (outside (by omega)),
    MemBytes.byteArrayReadU64_congr fun i hi => h (344 + i) (outside (by omega)),
    ?_,
    rfl,
    rfl,
    MemBytes.byteArrayReadU64_congr fun i hi => h (376 + i) (outside (by omega)),
    MemBytes.byteArrayReadU64_congr fun i hi => h (384 + i) (outside (by omega)),
    MemBytes.byteArrayReadU64_congr fun i hi => h (392 + i) (outside (by omega)),
    MemBytes.byteArrayReadU64_congr fun i hi => h (400 + i) (outside (by omega))⟩
  · exact named
  · exact next

theorem opensTheNextEpoch : OpensTheNextEpoch := by
  intro d ok
  have A := allowed d ok
  obtain ⟨size, magic, zero, cfg, number, pot, virt, _, total, paid, start, ends, quote, bids, _⟩ := epochWritten d ok
  obtain ⟨_, _, held, _, keep, _⟩ := framed d ok
  have now : d.after.acctOrEmpty d.epoch.key = d.committed.acctOrEmpty d.epoch.key := (survive d ok).2
  have read : d.epoch.after = Rec.Epoch.readBytes (d.epochData d.committed) :=
    congrArg (fun a : ChainAcct => Rec.Epoch.readBytes a.data) now
  have potSmall : d.pot < 2 ^ 64 := by
    have := (potChecked d ok).2.2.2.1
    exact this ▸ UInt64.toNat_lt _
  have virtSmall : d.virtBids < 2 ^ 64 := virt ▸ UInt64.toNat_lt _
  have slot := A.room.1
  have number' := A.room.2
  refine ⟨?_, ?_⟩
  · rw [read]
    unfold Rec.Epoch.readBytes
    rw [Rec.Epoch.mk.injEq]
    refine ⟨zero 4 (by omega) (by omega), ?_, ?_, cfg, ?_, ?_, ?_, total, paid, start, ?_, quote, bids⟩
    · exact zero 5 (by omega) (by omega)
    · change (byteArrayRead (d.epochData d.committed) 6).toUInt16 |||
        ((byteArrayRead (d.epochData d.committed) 7).toUInt16 <<< 8) = 0
      rw [zero 6 (by omega) (by omega), zero 7 (by omega) (by omega)]
      rfl
    · refine UInt64.toNat_inj.mp ?_
      rw [UInt64.toNat_add]
      change (epEpochId (d.epochData d.committed)).toNat =
        (d.config.before.activeEpochId.toNat + 1) % 2 ^ 64
      rw [number, Nat.mod_eq_of_lt number']
      rfl
    · refine UInt64.toNat_inj.mp ?_
      rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt potSmall]
      exact pot
    · refine UInt64.toNat_inj.mp ?_
      rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt virtSmall]
      exact virt
    · refine UInt64.toNat_inj.mp ?_
      rw [UInt64.toNat_add]
      change (epEndSlot (d.epochData d.committed)).toNat =
        (d.c.slot.toNat + d.config.before.epochSlots.toNat) % 2 ^ 64
      rw [ends, Nat.mod_eq_of_lt slot]
      rfl
  · have new : d.epoch.new = d.committed.acctOrEmpty d.epoch.key := now
    rw [new]
    refine ⟨?_, ?_, size, magic⟩
    · rw [held]
      exact A.blank.1
    · rw [held]
      exact A.blank.2.1

theorem nothingElseChanges : NothingElseChanges := by
  intro d ok
  have A := allowed d ok
  obtain ⟨_, config, epoch, configSize, epochSize, rest⟩ := framed d ok
  obtain ⟨nowConfig, nowEpoch⟩ := survive d ok
  have new : d.config.new = d.committed.acctOrEmpty d.config.key := nowConfig
  have newEpoch : d.epoch.new = d.committed.acctOrEmpty d.epoch.key := nowEpoch
  have read : d.config.after = Rec.Reward.readBytes (d.cfgData d.committed) :=
    congrArg (fun a : ChainAcct => Rec.Reward.readBytes a.data) nowConfig
  refine ⟨?_, ⟨A.config.1.1, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ⟨A.blank.1, ?_, ?_⟩, ?_⟩
  · rw [read]
    exact only_config d ok
  · rw [new]
    exact config
  · rw [new]
    exact configSize
  · rw [new, config]
    exact A.config.1.1
  · rw [new, config]
    exact A.config.1.2.1
  · rw [new]
    exact configSize.trans A.config.1.2.2.1
  · rw [new]
    refine (MemBytes.byteArrayReadU32_congr fun i hi => ?_).trans A.config.1.2.2.2
    rw [Nat.zero_add]
    exact (framed d ok).1 i (by
      have bounds : Rec.Reward.activeEpochAccOff.toNat = 296 ∧ Rec.Reward.activeEpochIdOff.toNat = 352 := by decide
      simp only [cfgBytes, bounds.1, bounds.2]
      omega)
  · rw [newEpoch]
    exact epoch
  · rw [newEpoch]
    exact epochSize
  · intro k outside
    simp only [List.cons_append, List.nil_append, List.mem_cons, not_or] at outside
    refine rest k outside.1 outside.2.1 fun claim listed => outside.2.2 ?_
    rw [ite_eq_right claim]
    exact listed

theorem nothingFromAnotherMarket : NothingFromAnotherMarket := by
  intro d ok another
  have none : d.claim = 0 := by
    unfold Call.claim
    exact ite_eq_right fun live => another live.2.2.2.2.1
  have calls := claimsWhatAccrued d ok
  rwa [ite_eq_left none] at calls

theorem all : Promises :=
  ⟨onlyIf, works, claimsWhatAccrued, potIsConserved, opensTheNextEpoch, nothingElseChanges, nothingFromAnotherMarket⟩

end Percolator.Reward.Proofs.StartEpoch
