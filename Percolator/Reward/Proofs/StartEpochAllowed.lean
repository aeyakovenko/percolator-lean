import LeanSVM.Verify.DslAuto
import LeanSVM.Verify.MemBytesCore
import LeanSVM.Verify.TransactionHandlerSignedWorks
import Percolator.Reward.Proofs.StartEpochPromises

/-!
# Percolator.Reward.Proofs.StartEpochAllowed

Only an allowed `StartEpoch` succeeds, and an allowed one passes the reads and the plan.
-/
set_option autoImplicit false

namespace Percolator.Reward.Proofs.StartEpoch

open LeanSVM LeanSVM.Verify LeanSVM.Verify.VerifiedHandler LeanSVM.Verify.VerifiedCpiHandler
open LeanSVM.Verify.HandlerContract LeanSVM.Verify.ConstructiveChainAuto
open scoped LeanSVM.Verify LeanSVM.Verify.Query
open LeanSVM.Verify.DslPdaExt LeanSVM.Verify.DslBoundCpiExt
open Percolator Percolator.Reward Percolator.Reward.Handlers Percolator.Reward.Records
open Percolator.Reward.Audit.StartEpoch
open Percolator.Reward.Proofs.Scalar (ofNat_eq_iff)

theorem allowed (d : Call) (ok : d.ok) : d.Allowed := by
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
      have word := config_word (d.cfgData d.c) size a b (296, b.pot) (by simp [configWords])
      change (byteArrayReadU64 (d.cfgData d.committed) 296).toNat = _
      rw [after]
      exact congrArg UInt64.toNat word
    rw [← held, now, ← r.configData, ← r.read.rate]
    exact r.priced.floor
  refine
    { count := r.ten
      distinct := ?_
      writable := ⟨?_, ?_, ?_⟩
      signed := ?_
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
  · change d.epoch.key ∈ d.sg
    exact r.named.epoch ▸ r.saw.signed r.epochSat rfl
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

theorem branch_ok {ι α : Type} {l : Nat} {q : Bool} {yes no : Query ι l α} {x : Query.Inputs ι}
    (first : ∃ a, yes.eval x = .ok a) (second : ∃ a, no.eval x = .ok a) :
    ∃ a, (Query.branch q yes no).eval x = .ok a := by
  rw [branch_eval]
  cases q
  · exact second
  · exact first

theorem bind_ok {ι α β : Type} {l : Nat} {q : Query ι l α} {f : α → Query ι l β} {x : Query.Inputs ι}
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

theorem then_ok {α β : Type} {v : Query.Scalar α} {f : α → Query.Scalar β} {a : α} (first : v.eval = .ok a)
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

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Reward.Proofs.StartEpoch."

end Percolator.Reward.Proofs.StartEpoch
