import Percolator.Vault.Audit.Reopen
import Percolator.Vault.Proofs.PausePromises
import Percolator.Vault.Proofs.VaultQueueRecord
import Percolator.Vault.Proofs.QueueFresh
import LeanSVM.Verify.TransactionHandler

/-!
# Percolator.Vault.Proofs.ReopenPromises

Proofs of the sentences of `Percolator.Vault.Audit.Reopen`.
-/
namespace Percolator.Vault.Audit.Reopen

open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.VerifiedHandler LeanSVM.Verify.HandlerContract
open LeanSVM.Verify.ConstructiveChainAuto LeanSVM.Verify.DslBoundCpiExt LeanSVM.Verify.DslMultiWrite
open Percolator Percolator.PercolatorVault Percolator.OracleAmmMatcher
open Percolator.PercolatorVault.Queue LeanSVM.Verify.DslLoop
open Percolator.Vault.Audit.Queue
open Percolator.Vault.Audit.Pause (Short stopCall_sized)

theorem reopenEntry_eq : reopenEntry = Handler.entry Queue.reopen getClockSlot PErr.aliasedAccounts :=
  funext fun _ => DslEvent.verifiedBody_eq ..

theorem reopen_safe (now : UInt64) : (Queue.reopen now).toUpdateN.Safe := by
  refine (Queue.reopen now).toVerifiedHandlerN.safe (tSpecs := fun _ => vaultSpec)
    (fun i j ne => absurd (Subsingleton.elim (α := Fin 1) i j) ne) (fun _ => List.Mem.head _) (fun _ => rfl)
    (fun _ => rfl) (fun _ _ _ _ _ _ _ _ _ _ => ?_)
  simp only [Queue.reopen, vaultSpec, Writes.put, Writes.nil, Contract.Fits, List.mem_singleton]
  intro f hf
  subst hf
  exact Nat.le_of_ble_eq_true rfl

attribute [local irreducible] DslLoop.SlotTable.allSlots in
theorem reopen_bounded (now : UInt64) : (Queue.reopen now).toUpdateN.Bounded := by
  refine (Queue.reopen now).toVerifiedHandlerN.bounded (by dsl_each decide) (fun x long sat _ => ?_)
  svm_query_bounds [Queue.reopen, reopenRead, ownAmm, Queue.exactSize]
  have vault : UInt64.ofNat (x.acct 0).data.size = PvOff.fullSize := by assumption
  refine (legs 1).allSlots_bounded _ x (fun i => freshLeg_bounded _ 1 positionMarketSpec _ now i x (by assumption)
    (fun _ => AccountSpec.check_bounded none positionMarketSpec (by decide) _) (fun e => ?_))
  have vaultFits : Query.Fits (x.extend e) (some 0) PvOff.percProg 32 := by
    unfold Query.Fits AccountRegion.fits
    change _ ≤ (UInt64.ofNat (x.acct 0).data.size).toNat
    rw [vault]
    decide
  exact ⟨⟨⟨trivial, vaultFits⟩, fun _ _ => trivial⟩, fun _ _ => ⟨trivial, fun _ _ => trivial⟩⟩

theorem resumeCall_sized : Handler.WellSized resumeCall := by
  refine ⟨by decide, fun a slot b => ?_, by decide, fun a slot b => ?_, fun a slot b => ?_, fun _ h => by cases h⟩
  all_goals
    simp only [resumeCall, BoundCpiSpecExt.signed, PdaSpecN.optReserve, PdaSpecN.reserve]
    decide

theorem done (r : Reopen) : ∃ count : 5 ≤ r.metas.length,
    let x := Query.trailingInputs r.c r.metas r.sg r.ix r.pid (prefixIndex 5 count) 5
    ∃ (v : Queue.Reopen) (new : Unit), Saw x r.c r.metas r.sg r.ix r.pid ∧
      (∀ q ∈ (Queue.reopen r.c.slot).specs, q.2.Sat x q.1) ∧
      (Queue.reopen r.c.slot).read.eval x = .ok v ∧ ((Queue.reopen r.c.slot).compute v r.c.slot).eval = .ok new ∧
      Handler.Called x (if v.stopping then some resumeCall else none) v r.c.slot new r.calls ∧
      WroteBut r.c r.after r.pid [(x.key 0, [(PvOff.ammExitEpoch, 0)])]
        (Handler.passedTo x (if v.stopping then some resumeCall else none) v r.c.slot new) := by
  have success := r.ran
  rw [reopenEntry_eq] at success
  obtain ⟨count, v, new, saw, sat, read, compute, _, called, wrote, _⟩ := Handler.ran_call Queue.reopen
    (reopen_safe _) (reopen_bounded _) (when_ := fun a _ _ => a.stopping) resumeCall_sized (fun _ _ _ _ => rfl)
    r.bounds success
  exact ⟨count, v, new, saw, sat, read, compute, called, wrote⟩

private theorem except_bind {α β : Type} {m : Except UInt64 α} {f : α → Except UInt64 β} {b : β}
    (ok : (m >>= f) = .ok b) : ∃ a, m = .ok a ∧ f a = .ok b := by
  cases m with
  | error e => cases ok
  | ok a => exact ⟨a, rfl, ok⟩

/-- What a reopen asks of a market is what the promises call a record of the vault's Core. -/
private theorem market {r : Reopen} (count : 5 ≤ r.metas.length)
    (at0 : (Query.trailingInputs r.c r.metas r.sg r.ix r.pid (prefixIndex 5 count) 5).acct 0 =
      r.c.acctOrEmpty r.vault) (e : TrailEntry)
    (sat : AccountSpec.Sat ((Query.trailingInputs r.c r.metas r.sg r.ix r.pid (prefixIndex 5 count) 5).extend e) none
      positionMarketSpec)
    (asked : (do
        ownedByCore
        requireLamports none : Query (Option (Fin 5)) 1 Unit).eval
      ((Query.trailingInputs r.c r.metas r.sg r.ix r.pid (prefixIndex 5 count) 5).extend e) = .ok ()) :
    e.acct.owner = keyAt r.c r.vault PvOff.percProg ∧
      byteArrayReadU32 e.acct.data MktOff.magic.toNat = MAGIC_MARKET ∧ e.acct.lamports ≠ 0 := by
  obtain ⟨_, owned, lamports⟩ := except_bind asked
  have owner := ownedByCore_ok owned
  change e.acct.owner = byteArrayReadPubkey
    ((Query.trailingInputs r.c r.metas r.sg r.ix r.pid (prefixIndex 5 count) 5).acct 0).data
      PvOff.percProg.toNat at owner
  rw [at0] at owner
  refine ⟨owner, sat.tag _ _ rfl, ?_⟩
  change (if (e.acct.lamports != 0) = true then _ else _) = _ at lamports
  split at lamports
  next holds => simpa using holds
  next => cases lamports

private def stops (r : Reopen) : Bool :=
  byteArrayReadU64 (r.c.acctOrEmpty r.ammContext).data AmmOff.exitRequestSlot.toNat != 0

/-- Everything a successful reopen tells about the chain it ran on and the one it left, in the words of the
    promises. -/
private structure Facts (r : Reopen) : Prop where
  isVault : IsVault r.c r.pid r.vault
  isPortfolio : IsVaultPortfolio r.c r.vault (keyAt r.c r.vault PvOff.percProg) r.portfolio
  ownMatcher : r.amm = keyAt r.c r.vault PvOff.allowedMatcherProg
  ownContext : r.ammContext = keyAt r.c r.portfolio PflOff.matcherCtx
  contextOwner : (r.c.acctOrEmpty r.ammContext).owner = r.amm
  contextSize : (r.c.acctOrEmpty r.ammContext).data.size = AmmOff.size.toNat
  ownAuthority : keyAt r.c r.portfolio PflOff.owner = r.authority
  paused : word r.c r.vault PvOff.ammExitEpoch ≠ 0
  when_ : NobodyWaits r.c r.vault ∨
    (Waited r.c r.vault 750 ∧ ¬ Short r.c r.vault r.portfolio ∧
      UpToDate r.c (keyAt r.c r.vault PvOff.percProg) r.portfolio r.passed) ∨
    Waited r.c r.vault 216000
  live : (r.c.acctOrEmpty r.vault).lamports ≠ 0
  called : if stops r then ∃ made, r.calls = [made] ∧
      made.Is r.amm [(r.ammContext, true, false), (r.portfolio, false, false), (r.authority, false, true)] [4]
    else r.calls = []
  wrote : WroteBut r.c r.after r.pid [(r.vault, [(PvOff.ammExitEpoch, 0)])]
    (if stops r then [r.ammContext] else [])

private theorem facts (r : Reopen) : Facts r := by
  obtain ⟨count, v, new, saw, sat, read, compute, called, wrote⟩ := done r
  have key (i : Fin 5) :
      (Query.trailingInputs r.c r.metas r.sg r.ix r.pid (prefixIndex 5 count) 5).key i = r.key i.val := by
    have le : i.val < r.metas.length := Nat.lt_of_lt_of_le i.isLt count
    have h := List.getElem_of_eq saw.keys (i := i.val) (by have := i.isLt; simp; omega)
    simp only [List.getElem_map, List.getElem_take, List.getElem_ofFn, Fin.eta] at h
    simp [Reopen.key, List.getD_eq_getElem?_getD, le, h]
  have acct (i : Fin 5) : (Query.trailingInputs r.c r.metas r.sg r.ix r.pid (prefixIndex 5 count) 5).acct i =
      r.c.acctOrEmpty (r.key i.val) := by rw [saw.acct, key]
  have small (i : Fin 5) : (r.c.acctOrEmpty (r.key i.val)).data.size < 2 ^ 64 := by
    have le : i.val < r.metas.length := Nat.lt_of_lt_of_le i.isLt count
    have := r.bounds.2.1 _ (List.getElem_mem le)
    have same : r.key i.val = (r.metas[i.val]).key := by simp [Reopen.key, List.getD_eq_getElem?_getD, le]
    rw [same]
    omega
  have sized (i : Fin 5) (n : UInt64)
      (ok : (Queue.exactSize (l := 1) i n).eval (Query.trailingInputs r.c r.metas r.sg r.ix r.pid
        (prefixIndex 5 count) 5) = .ok ()) : (r.c.acctOrEmpty (r.key i.val)).data.size = n.toNat := by
    have h := exactSize_ok ok
    rw [acct] at h
    rw [← h, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (small i)]
  have vaultSat := sat (0, vaultSpec) (by simp [Queue.reopen, pauseSpecs])
  have pflSat := sat (pauseSpecs[1]) (List.getElem_mem (l := pauseSpecs) (by decide))
  have ctxSat := sat (pauseSpecs[2]) (List.getElem_mem (l := pauseSpecs) (by decide))
  dsl_unpack Queue.reopen at read compute
  dsl_unpack reopenRead at read
  obtain ⟨own, since, timing, losses, rfl⟩ := read
  dsl_unpack ownAmm at own
  obtain ⟨size0, pflOwner, portfolio, size1, authority, matcher, context, size4⟩ := own
  have key0 : (Query.trailingInputs r.c r.metas r.sg r.ix r.pid (prefixIndex 5 count) 5).key 0 = r.vault := key 0
  have key1 : (Query.trailingInputs r.c r.metas r.sg r.ix r.pid (prefixIndex 5 count) 5).key 1 = r.portfolio :=
    key 1
  have key2 : (Query.trailingInputs r.c r.metas r.sg r.ix r.pid (prefixIndex 5 count) 5).key 2 = r.authority :=
    key 2
  have key3 : (Query.trailingInputs r.c r.metas r.sg r.ix r.pid (prefixIndex 5 count) 5).key 3 = r.amm := key 3
  have key4 : (Query.trailingInputs r.c r.metas r.sg r.ix r.pid (prefixIndex 5 count) 5).key 4 = r.ammContext :=
    key 4
  have at0 : (Query.trailingInputs r.c r.metas r.sg r.ix r.pid (prefixIndex 5 count) 5).acct 0 =
      r.c.acctOrEmpty r.vault := acct 0
  have at1 : (Query.trailingInputs r.c r.metas r.sg r.ix r.pid (prefixIndex 5 count) 5).acct 1 =
      r.c.acctOrEmpty r.portfolio := acct 1
  have at4 : (Query.trailingInputs r.c r.metas r.sg r.ix r.pid (prefixIndex 5 count) 5).acct 4 =
      r.c.acctOrEmpty r.ammContext := acct 4
  have vaultOwner := vaultSat.owner
  have vaultTag := vaultSat.tag _ _ rfl
  have vaultLive := vaultSat.lamports rfl
  have pflTag := pflSat.tag PflOff.magic MAGIC_PORTFOLIO rfl
  change byteArrayReadU32 ((Query.trailingInputs r.c r.metas r.sg r.ix r.pid (prefixIndex 5 count) 5).acct 1).data
    PflOff.magic.toNat = MAGIC_PORTFOLIO at pflTag
  have ctxOwner := ctxSat.owner
  change ((Query.trailingInputs r.c r.metas r.sg r.ix r.pid (prefixIndex 5 count) 5).acct 0).owner =
    (Query.trailingInputs r.c r.metas r.sg r.ix r.pid (prefixIndex 5 count) 5).pid at vaultOwner
  change ((Query.trailingInputs r.c r.metas r.sg r.ix r.pid (prefixIndex 5 count) 5).acct 4).owner =
    (Query.trailingInputs r.c r.metas r.sg r.ix r.pid (prefixIndex 5 count) 5).key 3 at ctxOwner
  rw [at0, saw.program] at vaultOwner
  rw [at4, key3] at ctxOwner
  rw [at0] at vaultTag since timing
  rw [at1] at pflTag
  rw [at0, at1] at pflOwner
  rw [key1, at0] at portfolio
  rw [at1, key2] at authority
  rw [key3, at0] at matcher
  rw [key4, at1] at context
  rw [at0] at vaultLive
  have vaultSize := sized 0 _ size0
  have pflSize := sized 1 _ size1
  have ctxSize := sized 4 _ size4
  have stopped : stops r = (byteArrayReadU64 ((Query.trailingInputs r.c r.metas r.sg r.ix r.pid
      (prefixIndex 5 count) 5).acct 4).data AmmOff.exitRequestSlot.toNat != 0) := by rw [at4]; rfl
  simp only [← stopped] at called wrote
  rw [key0] at wrote
  have passed (a : Queue.Reopen) : Handler.passedTo (Query.trailingInputs r.c r.metas r.sg r.ix r.pid
      (prefixIndex 5 count) 5) (if stops r = true then some resumeCall else none) a r.c.slot new =
      if stops r then [r.ammContext] else [] := by
    split
    · rw [← key4]
      rfl
    · rfl
  rw [passed] at wrote
  rw [at0] at losses compute
  have isWait : waitOf r.c r.vault = (if byteArrayReadU64 (r.c.acctOrEmpty r.vault).data
      PvOff.withdrawDelaySlots.toNat < byteArrayReadU64 (r.c.acctOrEmpty r.vault).data PvOff.lockupSlots.toNat then
        byteArrayReadU64 (r.c.acctOrEmpty r.vault).data PvOff.lockupSlots.toNat
      else byteArrayReadU64 (r.c.acctOrEmpty r.vault).data PvOff.withdrawDelaySlots.toNat).toNat := by
    unfold waitOf Audit.Queue.word
    split
    next lt => exact Nat.max_eq_right (Nat.le_of_lt (UInt64.lt_iff_toNat_lt.mp lt))
    next ge => exact Nat.max_eq_left (Nat.not_lt.mp fun lt => ge (UInt64.lt_iff_toNat_lt.mpr lt))
  generalize (if byteArrayReadU64 (r.c.acctOrEmpty r.vault).data PvOff.withdrawDelaySlots.toNat <
      byteArrayReadU64 (r.c.acctOrEmpty r.vault).data PvOff.lockupSlots.toNat then
        byteArrayReadU64 (r.c.acctOrEmpty r.vault).data PvOff.lockupSlots.toNat
      else byteArrayReadU64 (r.c.acctOrEmpty r.vault).data PvOff.withdrawDelaySlots.toNat) = wait
    at isWait timing losses compute
  simp only [Bool.and_eq_true, decide_eq_true_eq] at since
  have waited (extra : UInt64)
      (due : wait ≤ r.c.slot - byteArrayReadU64 (r.c.acctOrEmpty r.vault).data PvOff.ammExitEpoch.toNat)
      (more : extra ≤ r.c.slot - byteArrayReadU64 (r.c.acctOrEmpty r.vault).data PvOff.ammExitEpoch.toNat - wait) :
      Waited r.c r.vault extra.toNat := by
    have a := UInt64.le_iff_toNat_le.mp since.2
    have b := UInt64.le_iff_toNat_le.mp due
    have c := UInt64.le_iff_toNat_le.mp more
    rw [UInt64.toNat_sub_of_le _ _ since.2] at b
    rw [UInt64.toNat_sub_of_le _ _ due, UInt64.toNat_sub_of_le _ _ since.2] at c
    unfold Waited
    rw [isWait]
    unfold Audit.Queue.word
    omega
  have when_ : NobodyWaits r.c r.vault ∨
      (Waited r.c r.vault 750 ∧ ¬ Short r.c r.vault r.portfolio ∧
        UpToDate r.c (keyAt r.c r.vault PvOff.percProg) r.portfolio r.passed) ∨
      Waited r.c r.vault 216000 := by
    by_cases nobody : byteArrayReadU64 (r.c.acctOrEmpty r.vault).data PvOff.totalPendingShares.toNat = 0
    · exact .inl nobody
    by_cases over :
        wait ≤ r.c.slot - byteArrayReadU64 (r.c.acctOrEmpty r.vault).data PvOff.ammExitEpoch.toNat ∧
        PAUSE_MAX ≤ r.c.slot - byteArrayReadU64 (r.c.acctOrEmpty r.vault).data PvOff.ammExitEpoch.toNat - wait
    · exact .inr (.inr (waited PAUSE_MAX over.1 over.2))
    have must : (byteArrayReadU64 (r.c.acctOrEmpty r.vault).data PvOff.totalPendingShares.toNat != 0 &&
        !(decide (wait ≤ r.c.slot - byteArrayReadU64 (r.c.acctOrEmpty r.vault).data PvOff.ammExitEpoch.toNat) &&
          decide (PAUSE_MAX ≤
            r.c.slot - byteArrayReadU64 (r.c.acctOrEmpty r.vault).data PvOff.ammExitEpoch.toNat - wait))) = true := by
      rw [Bool.and_eq_true, bne_iff_ne, Bool.not_eq_true', Bool.and_eq_false_iff, decide_eq_false_iff_not,
        decide_eq_false_iff_not]
      exact ⟨nobody, Decidable.not_and_iff_not_or_not.mp over⟩
    rw [must] at timing losses
    simp only [Bool.not_true, Bool.false_or, Bool.and_eq_true, decide_eq_true_eq] at timing
    refine .inr (.inl ⟨waited REOPEN_AFTER timing.1 timing.2, ?_, fun i below =>
      ready_of_passes r.bounds below ((SlotTable.allSlots_eval_ok_iff (legs 1) _ _).mp losses ⟨i, below⟩) at1
        fun e sat asked => market count at0 e sat asked⟩)
    change (reopenCompute _ _).eval = _ at compute
    unfold reopenCompute at compute
    rw [ite_eq_left must] at compute
    dsl_unpack canPay at compute
    obtain ⟨value, values, queued, queues, rest, ⟨enough, rfl⟩, affords⟩ := compute
    obtain ⟨valueFits, rfl⟩ := add_ok values
    obtain ⟨queuedFits, rfl⟩ := mulDiv_ok queues
    simp only [at1] at affords enough valueFits queuedFits
    unfold Short Audit.Queue.word
    dsimp only
    have value : (byteArrayReadU64 (r.c.acctOrEmpty r.portfolio).data PflOff.capital.toNat +
        byteArrayReadU64 (r.c.acctOrEmpty r.portfolio).data PflOff.totalLockedMm.toNat).toNat =
        (byteArrayReadU64 (r.c.acctOrEmpty r.portfolio).data PflOff.capital.toNat).toNat +
        (byteArrayReadU64 (r.c.acctOrEmpty r.portfolio).data PflOff.totalLockedMm.toNat).toNat := by
      rw [UInt64.toNat_add, Nat.mod_eq_of_lt valueFits]
    have le := UInt64.le_iff_toNat_le.mp enough
    simp only [Bool.and_eq_true, decide_eq_true_eq, UInt64.le_iff_toNat_le, UInt64.toNat_div,
      UInt64.toNat_sub_of_le _ _ enough] at affords
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt queuedFits, value] at affords
    intro short
    rcases short with over | under
    · exact absurd affords.1 (Nat.not_le.mpr over)
    · exact absurd affords.2 (Nat.not_le.mpr under)
  have paused : Audit.Queue.word r.c r.vault PvOff.ammExitEpoch ≠ 0 := by
    have := since.1
    simpa [Audit.Queue.word] using this
  refine {
    isVault := ⟨vaultOwner, vaultSize, vaultTag⟩
    isPortfolio := ⟨rfl, portfolio, pflOwner, pflSize, pflTag⟩
    ownMatcher := matcher
    ownContext := context
    contextOwner := ctxOwner
    contextSize := ctxSize
    ownAuthority := authority
    paused := paused
    when_ := when_
    live := vaultLive
    called := ?_
    wrote := wrote }
  rw [← key3, ← key4, ← key1, ← key2]
  split
  next stop =>
    rw [ite_eq_left stop] at called
    exact called
  next no =>
    rw [ite_eq_right no] at called
    exact called

private theorem word_vault (r : Reopen) (off : UInt64) : Audit.Queue.word r.after r.vault off = byteArrayReadU64
    (afterWrites (r.c.acctOrEmpty r.vault) [(PvOff.ammExitEpoch, 0)]) off.toNat ∧
    (r.after.acctOrEmpty r.vault).lamports = (r.c.acctOrEmpty r.vault).lamports ∧
    (r.after.acctOrEmpty r.vault).owner = (r.c.acctOrEmpty r.vault).owner := by
  have f := facts r
  have apart : r.vault ∉ (if stops r then [r.ammContext] else []) := by
    split
    · intro same
      rw [List.mem_singleton] at same
      have size := f.contextSize
      rw [← same, f.isVault.2.1] at size
      exact absurd size (by decide)
    · exact List.not_mem_nil
  have found : r.c.accts r.vault = some (r.c.acctOrEmpty r.vault) := by
    have live := f.live
    unfold Chain.acctOrEmpty at live ⊢
    cases h : r.c.accts r.vault with
    | some a => rfl
    | none => rw [h] at live; exact absurd rfl live
  have now := f.wrote.written _ List.mem_cons_self apart _ found
  simp only [Audit.Queue.word, Chain.acctOrEmpty, now, and_self]

theorem onlyYourOwnAmm : OnlyYourOwnAmm := fun r =>
  let f := facts r
  ⟨f.ownMatcher, f.ownContext, f.contextOwner, f.ownAuthority⟩

theorem reopenOnlyThen : ReopenOnlyThen := fun r =>
  let f := facts r
  ⟨f.isVault, f.isPortfolio, f.paused, f.when_⟩

theorem notPausedAfterwards : NotPausedAfterwards := fun r => by
  unfold Audit.Queue.word
  refine (word_vault r _).1.trans (read_written [] [] _ _ _ ?_ (by simp))
  rw [(facts r).isVault.2.1]
  decide

private theorem stops_eq (r : Reopen) : Stopping r.c r.ammContext ↔ stops r = true := by
  simp [Stopping, Audit.Queue.word, stops]

theorem resumesTheAmm : ResumesTheAmm := fun r => by
  have called := (facts r).called
  refine ⟨fun quiet => ?_, fun stopping => ?_⟩
  · rw [stops_eq, Bool.not_eq_true] at quiet
    rw [ite_eq_right (by rw [quiet]; decide)] at called
    exact called
  · rw [ite_eq_left ((stops_eq r).mp stopping)] at called
    exact called

theorem nothingElseChanges : NothingElseChanges := fun r => by
  have f := facts r
  have others (k : Pubkey) (ne : k ≠ r.vault) (free : k ∉ (if stops r then [r.ammContext] else [])) :
      r.after.acctOrEmpty k = r.c.acctOrEmpty k := f.wrote.others k (by simpa using ne) free
  refine ⟨fun k ne notContext => others k ne ?_, fun quiet k ne => others k ne ?_, fun off fit apart => ?_,
    (word_vault r 0).2.1, (word_vault r 0).2.2⟩
  · split
    · simpa using notContext
    · exact List.not_mem_nil
  · rw [stops_eq, Bool.not_eq_true] at quiet
    rw [quiet]
    exact List.not_mem_nil
  · refine (word_vault r off).1.trans (read_outside _ _ _ (by rw [f.isVault.2.1]; exact fit) fun w hw => ?_)
    rw [List.mem_singleton] at hw
    subst hw
    exact apart

end Percolator.Vault.Audit.Reopen
