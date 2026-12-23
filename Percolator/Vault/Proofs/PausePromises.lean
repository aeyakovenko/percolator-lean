import Percolator.Vault.Audit.Pause
import Percolator.Vault.Proofs.QueueWords
import Percolator.Vault.Proofs.BookedFacts
import Percolator.Matchers.Proofs.OracleAmmMatcher
import LeanSVM.Verify.TransactionHandler

/-!
# Percolator.Vault.Proofs.PausePromises

The promises of `Percolator.Vault.Audit.Pause`, from what one successful pause did (`Handler.ran_call`).
-/
namespace Percolator.Vault.Audit.Pause

open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.VerifiedHandler LeanSVM.Verify.HandlerContract
open LeanSVM.Verify.ConstructiveChainAuto LeanSVM.Verify.DslBoundCpiExt LeanSVM.Verify.DslMultiWrite
open Percolator Percolator.PercolatorVault Percolator.OracleAmmMatcher
open Percolator.PercolatorVault.Queue LeanSVM.Verify.DslLoop
open Percolator.Vault.Audit.Queue
open Percolator.Matchers.Impl (readQuoteQty runOracleAmm)

theorem pauseEntry_eq : pauseEntry = Handler.entry Queue.pause getClockSlot PErr.aliasedAccounts :=
  funext fun _ => DslEvent.verifiedBody_eq ..

theorem pause_safe (now : UInt64) : (Queue.pause now).toUpdateN.Safe := by
  refine (Queue.pause now).toVerifiedHandlerN.safe (tSpecs := fun _ => vaultSpec)
    (fun i j ne => absurd (Subsingleton.elim (α := Fin 1) i j) ne) (fun _ => List.Mem.head _) (fun _ => rfl)
    (fun _ => rfl) (fun _ _ _ _ _ _ _ _ _ _ => ?_)
  simp only [Queue.pause, vaultSpec, Writes.put, Writes.nil, Contract.Fits, List.mem_singleton]
  intro f hf
  subst hf
  exact Nat.le_of_ble_eq_true rfl

attribute [local irreducible] DslLoop.SlotTable.allSlots in
theorem pause_bounded (now : UInt64) : (Queue.pause now).toUpdateN.Bounded := by
  refine (Queue.pause now).toVerifiedHandlerN.bounded (by dsl_each decide) (fun x long sat _ => ?_)
  svm_query_bounds [Queue.pause, pauseRead, ownAmm, Queue.exactSize]
  exact (legs 1).allSlots_bounded _ x (fun i => booked_bounded i x (by assumption) (by assumption))

theorem stopCall_sized : Handler.WellSized stopCall := by
  refine ⟨by decide, fun a slot b => ?_, by decide, fun a slot b => ?_, fun a slot b => ?_, fun _ h => by cases h⟩
  all_goals
    simp only [stopCall, BoundCpiSpecExt.signed, PdaSpecN.optReserve, PdaSpecN.reserve]
    decide

theorem done (p : Pause) : ∃ count : 5 ≤ p.metas.length,
    let x := Query.trailingInputs p.c p.metas p.sg p.ix p.pid (prefixIndex 5 count) 5
    ∃ (v : Queue.Pause) (new : Unit), Saw x p.c p.metas p.sg p.ix p.pid ∧
      (∀ q ∈ (Queue.pause p.c.slot).specs, q.2.Sat x q.1) ∧
      (Queue.pause p.c.slot).read.eval x = .ok v ∧ ((Queue.pause p.c.slot).compute v p.c.slot).eval = .ok new ∧
      Handler.Called x (if !v.liquidation then some stopCall else none) v p.c.slot new p.calls ∧
      WroteBut p.c p.after p.pid [(x.key 0, [(PvOff.ammExitEpoch, p.c.slot)])]
        (Handler.passedTo x (if !v.liquidation then some stopCall else none) v p.c.slot new) := by
  have success := p.ran
  rw [pauseEntry_eq] at success
  obtain ⟨count, v, new, saw, sat, read, compute, _, called, wrote, _⟩ := Handler.ran_call Queue.pause
    (pause_safe _) (pause_bounded _) (when_ := fun a _ _ => !a.liquidation) stopCall_sized (fun _ _ _ _ => rfl)
    p.bounds success
  exact ⟨count, v, new, saw, sat, read, compute, called, wrote⟩

private def stops (p : Pause) : Bool := byteArrayRead (p.c.acctOrEmpty p.ammContext).data AmmOff.paused.toNat != 1

/-- Open positions that all passed `booked` hold nothing unbooked of the sign asked about. -/
theorem everyBooked {c : Chain} {metas : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {pid : Pubkey}
    {vault portfolio : Pubkey} (bounds : AgaveTxBounds c metas sg ix) (count : 5 ≤ metas.length)
    (passes : ((legs (1 : Fin 5)).allSlots (booked (l := 1))).eval
      (Query.trailingInputs c metas sg ix pid (prefixIndex 5 count) 5) = .ok ())
    (at0 : (Query.trailingInputs c metas sg ix pid (prefixIndex 5 count) 5).acct 0 = c.acctOrEmpty vault)
    (at1 : (Query.trailingInputs c metas sg ix pid (prefixIndex 5 count) 5).acct 1 = c.acctOrEmpty portfolio) :
    EveryPosition c (keyAt c vault PvOff.percProg) portfolio ((metas.drop 5).map (·.key))
      (fun status now booked => status = STATUS_RESOLVED ∨ now ≤ booked) := by
  intro i below live open_ market long
  have offset (off : UInt64) (small : off.toNat < 104) : legOff ⟨i, below⟩ off = (positionAt i off).toNat :=
    legOff_eq ⟨i, below⟩ off small
  have active := offset LegOff.active (by decide +kernel)
  have side := offset LegOff.side (by decide +kernel)
  have marketAt := offset LegOff.market (by decide +kernel)
  have entryAt := offset LegOff.entryK (by decide +kernel)
  obtain ⟨e, member, marketKey, owner, lamports, size, magic, order⟩ :=
    booked_open ((SlotTable.allSlots_eval_ok_iff (legs 1) _ _).mp passes ⟨i, below⟩) (by
      have isLive := fun zero =>
        live ((congrArg (byteArrayRead (c.acctOrEmpty portfolio).data) active).symm.trans zero)
      have isOpen := fun flat =>
        open_ ((congrArg (byteArrayRead (c.acctOrEmpty portfolio).data) side).symm.trans flat)
      rw [at1]
      exact Bool.and_eq_true_iff.mpr ⟨bne_iff_ne.mpr isLive, bne_iff_ne.mpr isOpen⟩)
  replace marketKey : e.key = market := marketKey.trans (by
    rw [at1]
    exact congrArg (byteArrayReadPubkey (c.acctOrEmpty portfolio).data) marketAt)
  replace owner : e.acct.owner = keyAt c vault PvOff.percProg := owner.trans (by rw [at0]; rfl)
  rw [at1] at order
  let inOrder := fun sideAt entryOff : Nat =>
    byteArrayRead e.acct.data MktOff.status.toNat = STATUS_RESOLVED ∨
      byteArrayReadU64 e.acct.data (if byteArrayRead (c.acctOrEmpty portfolio).data sideAt = SIDE_LONG
        then MktOff.kLong else MktOff.kShort).toNat ≤
      byteArrayReadU64 (c.acctOrEmpty portfolio).data entryOff
  replace order : inOrder (positionAt i LegOff.side).toNat (positionAt i LegOff.entryK).toNat :=
    Eq.mp (congr (congrArg inOrder side) entryAt) order
  dsimp only [inOrder] at order
  obtain ⟨j, inRest, rfl⟩ := mem_trailingEntries member
  have is : metas[j].key = market := marketKey
  have small : (c.acctOrEmpty metas[j].key).data.size < 2 ^ 64 := by
    have := bounds.2.1 _ (List.getElem_mem j.isLt)
    have : (c.acctOrEmpty metas[j].key).data.size = (c.acctOrEmpty (metas[j.val]).key).data.size := rfl
    omega
  change (c.acctOrEmpty metas[j].key).owner = _ at owner
  change (c.acctOrEmpty metas[j].key).lamports ≠ 0 at lamports
  change UInt64.ofNat (c.acctOrEmpty metas[j].key).data.size = _ at size
  change byteArrayReadU32 (c.acctOrEmpty metas[j].key).data _ = _ at magic
  rw [show (trailingEntry c metas sg j).acct = c.acctOrEmpty metas[j].key from rfl] at order
  rw [is] at owner lamports size magic order small
  refine ⟨?_, ⟨owner, ?_, magic⟩, lamports, order⟩
  · have passed : metas[j] ∈ metas.drop 5 :=
      List.mem_iff_getElem.mpr ⟨j.val - 5, by rw [List.length_drop]; omega, by
        simp [Nat.add_sub_cancel' inRest]⟩
    exact List.mem_map.mpr ⟨_, passed, is⟩
  · rw [← size, UInt64.toNat_ofNat', Nat.mod_eq_of_lt small]

/-- Everything a successful pause tells about the chain it ran on and the one it left, in the words of the promises. -/
private structure Facts (p : Pause) : Prop where
  isVault : IsVault p.c p.pid p.vault
  isPortfolio : IsVaultPortfolio p.c p.vault (keyAt p.c p.vault PvOff.percProg) p.portfolio
  ownMatcher : p.amm = keyAt p.c p.vault PvOff.allowedMatcherProg
  ownContext : p.ammContext = keyAt p.c p.portfolio PflOff.matcherCtx
  contextOwner : (p.c.acctOrEmpty p.ammContext).owner = p.amm
  contextSize : (p.c.acctOrEmpty p.ammContext).data.size = AmmOff.size.toNat
  ownAuthority : keyAt p.c p.portfolio PflOff.owner = p.authority
  notPaused : Audit.Queue.word p.c p.vault PvOff.ammExitEpoch = 0
  waiting : Audit.Queue.word p.c p.vault PvOff.totalPendingShares ≠ 0
  short : Short p.c p.vault p.portfolio
  booked : NoUnbookedGain p.c (keyAt p.c p.vault PvOff.percProg) p.portfolio p.passed
  slot : p.c.slot ≠ 0
  live : (p.c.acctOrEmpty p.vault).lamports ≠ 0
  called : if stops p then ∃ made, p.calls = [made] ∧
      made.Is p.amm [(p.ammContext, true, false), (p.portfolio, false, false), (p.authority, false, true)] [3]
    else p.calls = []
  wrote : WroteBut p.c p.after p.pid [(p.vault, [(PvOff.ammExitEpoch, p.c.slot)])]
    (if stops p then [p.ammContext] else [])

private theorem facts (p : Pause) : Facts p := by
  obtain ⟨count, v, new, saw, sat, read, compute, called, wrote⟩ := done p
  have key (i : Fin 5) :
      (Query.trailingInputs p.c p.metas p.sg p.ix p.pid (prefixIndex 5 count) 5).key i = p.key i.val := by
    have le : i.val < p.metas.length := Nat.lt_of_lt_of_le i.isLt count
    have h := List.getElem_of_eq saw.keys (i := i.val) (by have := i.isLt; simp; omega)
    simp only [List.getElem_map, List.getElem_take, List.getElem_ofFn, Fin.eta] at h
    simp [Pause.key, List.getD_eq_getElem?_getD, le, h]
  have acct (i : Fin 5) : (Query.trailingInputs p.c p.metas p.sg p.ix p.pid (prefixIndex 5 count) 5).acct i =
      p.c.acctOrEmpty (p.key i.val) := by rw [saw.acct, key]
  have small (i : Fin 5) : (p.c.acctOrEmpty (p.key i.val)).data.size < 2 ^ 64 := by
    have le : i.val < p.metas.length := Nat.lt_of_lt_of_le i.isLt count
    have := p.bounds.2.1 _ (List.getElem_mem le)
    have same : p.key i.val = (p.metas[i.val]).key := by simp [Pause.key, List.getD_eq_getElem?_getD, le]
    rw [same]
    omega
  have sized (i : Fin 5) (n : UInt64)
      (ok : (Queue.exactSize (l := 1) i n).eval (Query.trailingInputs p.c p.metas p.sg p.ix p.pid
        (prefixIndex 5 count) 5) = .ok ()) : (p.c.acctOrEmpty (p.key i.val)).data.size = n.toNat := by
    have h := exactSize_ok ok
    rw [acct] at h
    rw [← h, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (small i)]
  have vaultSat := sat (0, vaultSpec) (by simp [Queue.pause, pauseSpecs])
  have pflSat := sat (pauseSpecs[1]) (List.getElem_mem (l := pauseSpecs) (by decide))
  have ctxSat := sat (pauseSpecs[2]) (List.getElem_mem (l := pauseSpecs) (by decide))
  dsl_unpack Queue.pause at read compute
  dsl_unpack pauseRead at read
  obtain ⟨own, pending, fresh, gains, rfl⟩ := read
  dsl_unpack ownAmm at own
  obtain ⟨size0, pflOwner, portfolio, size1, authority, matcher, context, size4⟩ := own
  dsl_unpack pauseCompute at compute
  obtain ⟨slotSet, value, values, queued, queues, rest, ⟨enough, rfl⟩, over⟩ := compute
  obtain ⟨valueFits, rfl⟩ := add_ok values
  obtain ⟨queuedFits, rfl⟩ := mulDiv_ok queues
  have key0 : (Query.trailingInputs p.c p.metas p.sg p.ix p.pid (prefixIndex 5 count) 5).key 0 = p.vault := key 0
  have key1 : (Query.trailingInputs p.c p.metas p.sg p.ix p.pid (prefixIndex 5 count) 5).key 1 = p.portfolio :=
    key 1
  have key2 : (Query.trailingInputs p.c p.metas p.sg p.ix p.pid (prefixIndex 5 count) 5).key 2 = p.authority :=
    key 2
  have key3 : (Query.trailingInputs p.c p.metas p.sg p.ix p.pid (prefixIndex 5 count) 5).key 3 = p.amm := key 3
  have key4 : (Query.trailingInputs p.c p.metas p.sg p.ix p.pid (prefixIndex 5 count) 5).key 4 = p.ammContext :=
    key 4
  have at0 : (Query.trailingInputs p.c p.metas p.sg p.ix p.pid (prefixIndex 5 count) 5).acct 0 =
      p.c.acctOrEmpty p.vault := acct 0
  have at1 : (Query.trailingInputs p.c p.metas p.sg p.ix p.pid (prefixIndex 5 count) 5).acct 1 =
      p.c.acctOrEmpty p.portfolio := acct 1
  have at4 : (Query.trailingInputs p.c p.metas p.sg p.ix p.pid (prefixIndex 5 count) 5).acct 4 =
      p.c.acctOrEmpty p.ammContext := acct 4
  have vaultOwner := vaultSat.owner
  have vaultTag := vaultSat.tag _ _ rfl
  have vaultLive := vaultSat.lamports rfl
  have pflTag := pflSat.tag PflOff.magic MAGIC_PORTFOLIO rfl
  change byteArrayReadU32 ((Query.trailingInputs p.c p.metas p.sg p.ix p.pid (prefixIndex 5 count) 5).acct 1).data
    PflOff.magic.toNat = MAGIC_PORTFOLIO at pflTag
  have ctxOwner := ctxSat.owner
  change ((Query.trailingInputs p.c p.metas p.sg p.ix p.pid (prefixIndex 5 count) 5).acct 0).owner =
    (Query.trailingInputs p.c p.metas p.sg p.ix p.pid (prefixIndex 5 count) 5).pid at vaultOwner
  change ((Query.trailingInputs p.c p.metas p.sg p.ix p.pid (prefixIndex 5 count) 5).acct 4).owner =
    (Query.trailingInputs p.c p.metas p.sg p.ix p.pid (prefixIndex 5 count) 5).key 3 at ctxOwner
  rw [at0, saw.program] at vaultOwner
  rw [at4, key3] at ctxOwner
  rw [at0] at vaultTag pending fresh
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
  have stopped : stops p = !(byteArrayRead ((Query.trailingInputs p.c p.metas p.sg p.ix p.pid
      (prefixIndex 5 count) 5).acct 4).data AmmOff.paused.toNat == 1) := by rw [at4]; rfl
  simp only [← stopped] at called wrote
  rw [key0] at wrote
  have passed (a : Queue.Pause) : Handler.passedTo (Query.trailingInputs p.c p.metas p.sg p.ix p.pid
      (prefixIndex 5 count) 5) (if stops p = true then some stopCall else none) a p.c.slot new =
      if stops p then [p.ammContext] else [] := by
    split
    · rw [← key4]
      rfl
    · rfl
  rw [passed] at wrote
  refine {
    isVault := ⟨vaultOwner, vaultSize, vaultTag⟩
    isPortfolio := ⟨rfl, portfolio, pflOwner, pflSize, pflTag⟩
    ownMatcher := matcher
    ownContext := context
    contextOwner := ctxOwner
    contextSize := ctxSize
    ownAuthority := authority
    notPaused := fresh
    waiting := pending
    short := ?_
    booked := ?_
    slot := slotSet
    live := vaultLive
    called := ?_
    wrote := wrote }
  · simp only [at0, at1] at over enough valueFits queuedFits
    unfold Short Audit.Queue.word
    dsimp only
    have value : (byteArrayReadU64 (p.c.acctOrEmpty p.portfolio).data PflOff.capital.toNat +
        byteArrayReadU64 (p.c.acctOrEmpty p.portfolio).data PflOff.totalLockedMm.toNat).toNat =
        (byteArrayReadU64 (p.c.acctOrEmpty p.portfolio).data PflOff.capital.toNat).toNat +
        (byteArrayReadU64 (p.c.acctOrEmpty p.portfolio).data PflOff.totalLockedMm.toNat).toNat := by
      rw [UInt64.toNat_add, Nat.mod_eq_of_lt valueFits]
    have le := UInt64.le_iff_toNat_le.mp enough
    simp only [Bool.or_eq_true, decide_eq_true_eq, UInt64.lt_iff_toNat_lt, UInt64.toNat_div,
      UInt64.toNat_sub_of_le _ _ enough] at over
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt queuedFits, value] at over
    exact over
  · exact everyBooked p.bounds count gains at0 at1
  · rw [← key3, ← key4, ← key1, ← key2]
    split
    next stop =>
      rw [ite_eq_left stop] at called
      exact called
    next no =>
      rw [ite_eq_right no] at called
      exact called

private theorem word_vault (p : Pause) (off : UInt64) : Audit.Queue.word p.after p.vault off = byteArrayReadU64
    (afterWrites (p.c.acctOrEmpty p.vault) [(PvOff.ammExitEpoch, p.c.slot)]) off.toNat ∧
    (p.after.acctOrEmpty p.vault).lamports = (p.c.acctOrEmpty p.vault).lamports ∧
    (p.after.acctOrEmpty p.vault).owner = (p.c.acctOrEmpty p.vault).owner := by
  have f := facts p
  have apart : p.vault ∉ (if stops p then [p.ammContext] else []) := by
    split
    · intro same
      rw [List.mem_singleton] at same
      have size := f.contextSize
      rw [← same, f.isVault.2.1] at size
      exact absurd size (by decide)
    · exact List.not_mem_nil
  have found : p.c.accts p.vault = some (p.c.acctOrEmpty p.vault) := by
    have live := f.live
    unfold Chain.acctOrEmpty at live ⊢
    cases h : p.c.accts p.vault with
    | some a => rfl
    | none => rw [h] at live; exact absurd rfl live
  have now := f.wrote.written _ List.mem_cons_self apart _ found
  simp only [Audit.Queue.word, Chain.acctOrEmpty, now, and_self]

theorem onlyYourOwnAmm : OnlyYourOwnAmm := fun p =>
  let f := facts p
  ⟨f.ownMatcher, f.ownContext, f.contextOwner, f.ownAuthority⟩

theorem onlyWhenShort : OnlyWhenShort := fun p =>
  let f := facts p
  ⟨f.isVault, f.isPortfolio, f.notPaused, f.waiting, f.short, f.booked⟩

theorem recordsTheSlot : RecordsTheSlot := fun p => by
  refine ⟨(facts p).slot, ?_⟩
  rw [(word_vault p _).1]
  refine read_written [] [] _ _ _ ?_ (by simp)
  rw [(facts p).isVault.2.1]
  decide

private theorem stops_eq (p : Pause) : NeverQuotes p.c p.ammContext ↔ stops p = false := by
  simp [NeverQuotes, stops]

theorem stopsTheAmm : StopsTheAmm := fun p => by
  have called := (facts p).called
  refine ⟨fun never => ?_, fun quotes => ?_⟩
  · rw [(stops_eq p).mp never] at called
    exact called
  · rw [stops_eq, Bool.not_eq_false] at quotes
    rw [ite_eq_left quotes] at called
    exact called

theorem shutsAtOnce : ShutsAtOnce := fun p _ noCooldown c pid ms sg ix bounds live some_ op context_ slot same ok => by
  obtain ⟨ctx, lpPfl, lpOwner, rest, context, shape, facts⟩ :=
    Percolator.Matchers.Proofs.oracleAmmExitControlAuthCooldownAndFrame_proved c pid ms sg ix bounds live some_
      (.inl op) ok
  have first : ctx.key = p.ammContext := by
    rw [shape] at context_
    exact context_
  obtain ⟨-, -, -, -, -, -, -, -, -, written, -, facts⟩ := facts
  obtain ⟨-, -, -, -, -, -, -, requested, -⟩ := facts
  rw [first] at written requested
  refine ⟨context, written, fun later after => ?_⟩
  obtain ⟨-, -, -, asked, unlocks, -⟩ := requested op
  rw [same, noCooldown, UInt64.add_zero] at unlocks
  refine ⟨?_, ?_⟩
  · rw [asked, slot]
    exact (recordsTheSlot p).1
  · rw [unlocks, slot]
    exact after

theorem shutOnlyReduces : ShutOnlyReduces := fun c pid ms sg ix bounds live some_ op ok => by
  obtain ⟨ctx, feed, lpPfl, rest, context, slot, shape, facts⟩ :=
    Percolator.Matchers.Proofs.oracleAmmQuoteAuthRiskReturnAndFrame_proved c pid ms sg ix bounds live some_ op ok
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, written, -, -, -, -, -, -, content, -⟩ := facts
  subst shape
  intro key portfolio shut
  have key_ : key = ctx.key := rfl
  have replied : (runOracleAmm c pid (ctx :: feed :: lpPfl :: rest) sg ix).acctOrEmpty key = context := by
    rw [key_]
    unfold Chain.acctOrEmpty
    rw [written]
  rw [replied]
  unfold Percolator.Matchers.Audit.OracleAmmQuoteContent at content
  dsimp only at content
  obtain ⟨-, feedP, feedC, -, -, -, -, -, -, -, gate⟩ := content
  unfold NeverQuotes at shut
  rw [key_] at shut
  simp only [portfolio, List.getD_cons_zero, List.getD_cons_succ] at shut ⊢
  have reducing : Reduces (c.acctOrEmpty lpPfl.key).data (byteArrayReadU64 ix 40) (byteArrayRead ix 32)
      (byteArrayRead ix 33) := by
    unfold Reduces
    dsimp only
    refine Classical.byContradiction fun no => ?_
    rw [ite_eq_right no] at gate
    rcases shut with shut | never
    · exact absurd (gate.1 shut.1) (UInt64.not_lt.mpr shut.2)
    · exact absurd (never.symm.trans gate.2.1) (by decide)
  have yes := reducing
  unfold Reduces at yes
  dsimp only at yes
  rw [ite_eq_left yes] at gate
  obtain ⟨mode, uncut, -, -, atMost⟩ := gate
  refine ⟨reducing, atMost, fun cut => ?_⟩
  rcases uncut with close | uncut
  · exact close
  · exact absurd uncut cut

theorem nothingElseChanges : NothingElseChanges := fun p => by
  have f := facts p
  have others (k : Pubkey) (ne : k ≠ p.vault) (free : k ∉ (if stops p then [p.ammContext] else [])) :
      p.after.acctOrEmpty k = p.c.acctOrEmpty k := f.wrote.others k (by simpa using ne) free
  refine ⟨fun k ne notContext => others k ne ?_, fun never k ne => others k ne ?_, fun off fit apart => ?_,
    (word_vault p 0).2.1, (word_vault p 0).2.2⟩
  · split
    · simpa using notContext
    · exact List.not_mem_nil
  · rw [(stops_eq p).mp never]
    exact List.not_mem_nil
  · rw [(word_vault p off).1]
    refine read_outside _ _ _ (by rw [f.isVault.2.1]; exact fit) fun w hw => ?_
    rw [List.mem_singleton] at hw
    subst hw
    exact apart

end Percolator.Vault.Audit.Pause
