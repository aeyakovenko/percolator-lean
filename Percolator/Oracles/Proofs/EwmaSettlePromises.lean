import Percolator.Oracles.Proofs.EwmaSettleHandler

/-!
# Percolator.Oracles.Proofs.EwmaSettlePromises

Op 2 of the EWMA oracle: what a successful settlement did, and when it succeeds, on the deployed dispatcher. The four
entries, one for each format of feed, are one handler with a parameter, so there is one proof.
-/
set_option autoImplicit false

namespace Percolator.Oracles.Proofs.EwmaSettlePromises
open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.VerifiedHandler LeanSVM.Verify.HandlerContract
open LeanSVM.Verify.ConstructiveChainAuto
open Percolator Percolator.Oracle Percolator.OracleAdapter Percolator.EwmaOracle
open Percolator.Oracles.Audit.EwmaSettle Percolator.Oracles.Proofs.EwmaHandler
open Percolator.Oracles.Proofs.EwmaSettleHandler

theorem settle_run {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {pid : Pubkey}
    {st : SvmState} (bounds : AgaveTxBounds c ms sg ix) (same : st.mem = (serializeTx c ms sg ix pid).mem) :
    handleTriggerSettle ACC_MEM_LO st =
      if 2 ≤ ix.size then CheckedDispatch.selectOp kinds OErr.badFeedFormat (byteArrayRead ix 1) ACC_MEM_LO st
      else .err Err.invalidInstructionData st :=
  second_byte kinds rfl bounds same

/-- A successful settlement ran the handler of its format. -/
theorem ran_kind {n : Nat} (d : Attempt EwmaOracle.dispatch 2 n) (ok : d.ok) :
    2 ≤ d.ix.size ∧ byteArrayRead d.ix 1 < 4 ∧ RanCalling (Handler.entry
      (handler (byteArrayRead d.ix 1) d.c.unixTimestamp) getClockSlot PErr.aliasedAccounts)
      d.c d.metas d.sg d.ix d.pid d.committed d.calls := by
  obtain ⟨long, entry, member, ran⟩ := kind_ran (by decide) (settle_run d.fits) (d.ran_routed routedSettle ok)
  obtain ⟨less, runs⟩ := kinds_are _ member
  exact ⟨long, less, runs.ran d.fits (by decide) ran⟩

section
variable (d : Settle)

theorem four_keys : (d.metas.take 4).map TxAccMeta.key = [d.oracle.key, d.market.key, d.feed.key, d.core.key] := by
  refine List.ext_getElem (by simp [Nat.min_eq_left d.enough]) fun i hi hj => ?_
  simp only [List.getElem_map, List.getElem_take]
  match i, hj with
  | 0, _ => rfl
  | 1, _ => rfl
  | 2, _ => rfl
  | 3, _ => rfl

def marketSpec : AccountSpec (Fin 4) :=
  { owner := .account 3, minSize := Percolator.Rec.Market.size, exactSize := some Percolator.Rec.Market.size,
    tag := some ((0 : UInt64), MAGIC_MARKET) }

theorem specs_iff (time slot : UInt64) : (∀ p ∈ (handler d.format time slot).specs, p.2.Sat d.inputs p.1) ↔
    (d.oracle.writable ∧ IsRecord d.oracle.old d.pid Rec.Oracle.size Rec.Oracle.marker) ∧
    IsRecord d.market.old d.core.key Percolator.Rec.Market.size Percolator.Rec.Market.marker := by
  have oracle : cfgSpec.Sat d.inputs 0 ↔ _ := d.sat_record 0 cfgSpec (size := Rec.Oracle.size)
    (marker := MAGIC_EWMA_ORACLE) rfl rfl rfl rfl (UInt64.le_refl _)
  have market : marketSpec.Sat d.inputs 1 ↔ _ := AdapterCrankPromises.sat_owned d 1 3 marketSpec
    (size := Percolator.Rec.Market.size) (marker := MAGIC_MARKET) rfl rfl rfl rfl (UInt64.le_refl _)
  constructor
  · intro sat
    have o := oracle.mp (sat (0, cfgSpec) (.head _))
    exact ⟨⟨o.1 rfl, o.2.2⟩, (market.mp (sat (1, marketSpec) (.tail _ (.head _)))).2.2⟩
  · rintro ⟨⟨writes, record⟩, other⟩ p member
    change p ∈ [((0 : Fin 4), cfgSpec), (1, marketSpec)] at member
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl
    · exact oracle.mpr ⟨fun _ => writes, nofun, record⟩
    · exact market.mpr ⟨nofun, nofun, other⟩

/-- The two words that a settlement stores. -/
def words (price : UInt64) : HandlerContract.Contract.Words :=
  (0, patchStateWord0 (byteArrayReadU64 d.oracle.old.data 0)
    (if price = d.market.before.markPrice then STATE_TERMINATED else STATE_SETTLING)) ::
    (Rec.Oracle.set [.settledPrice price]).words
end

/-- All that a successful settlement says of itself. -/
theorem did (d : Settle) (ok : d.ok) : ∃ s, d.Allowed s ∧ d.calls = [] ∧
    WroteBut d.c d.committed d.pid [(d.oracle.key, words d s.price)] [] := by
  obtain ⟨long, less, ran⟩ := ran_kind d ok
  obtain ⟨_, _, _, b, _, _, _, _, _, _, _, slots, _⟩ :=
    Handler.ran (handler d.format d.c.unixTimestamp) (safe _) (bounded _ _ _) d.fits ran
  obtain ⟨_, v, done, _, sat, read, computed, _, noCalls, wrote⟩ :=
    Handler.ran_quiet (handler d.format d.c.unixTimestamp) (safe _) (bounded _ _ _) (fun _ _ _ _ => rfl) d.fits ran
  obtain ⟨⟨writable, record⟩, market⟩ := (specs_iff d _ _).mp sat
  obtain ⟨⟨same, mode, state, expired, active⟩, s, reads, formed, dated, young, after, fits, rfl⟩ :=
    (read_iff d less).mp read
  obtain ⟨narrow, inRange, low, high, rfl⟩ := plan_iff.mp computed
  refine ⟨s, ⟨long, less, ?_, record, writable, market, same, mode, state, expired, active, reads,
    formed, dated, young, after, fits, narrow, inRange, low, high⟩, noCalls, ?_⟩
  · have ne := apart d b slots
    change [d.key 0, d.key 1, d.key 2, d.key 3].Nodup
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, not_false_eq_true, List.nodup_nil,
      and_true]
    exact ⟨⟨ne _ _ (by decide), ne _ _ (by decide), ne _ _ (by decide)⟩,
      ⟨ne _ _ (by decide), ne _ _ (by decide)⟩, ne _ _ (by decide)⟩
  · have is : ((handler d.format d.c.unixTimestamp d.c.slot).fields 0 (viewOf d ⟨true, s.price, s.conf⟩) d.c.slot
        (s.price == d.market.before.markPrice)).words = words d s.price := by
      unfold words
      by_cases at_ : s.price = d.market.before.markPrice
      · rw [beq_iff_eq.mpr at_, ite_eq_left at_]
        rfl
      · rw [beq_eq_false_iff_ne.mpr at_, ite_eq_right at_]
        rfl
    rw [← is]
    exact wrote

theorem works (d : Settle) {s : Seen} (may : d.Allowed s) : d.ok := by
  obtain ⟨long, less, unique, record, writable, market, same, mode, state, expired, active, reads,
    formed, dated, young, after, fits, narrow, inRange, low, high⟩ := may
  have distinct : ((d.metas.take 4).map TxAccMeta.key).Nodup := by
    rw [four_keys]
    exact unique
  have read := (read_iff d less).mpr ⟨⟨same, mode, state, expired, active⟩, s, reads, formed, dated, young, after, fits,
    rfl⟩
  obtain ⟨_, _, _, post, ran, _, _⟩ := Handler.works_no_call (handler d.format d.c.unixTimestamp) (safe _)
    (bounded _ _ _)
    { progId := d.pid, isOffCurve := fun _ => False, isProgPda := fun _ => False, userSigns := fun _ => True,
      pdaSigns := fun _ => True, entrypoint := Handler.entry (handler d.format d.c.unixTimestamp)
        getClockSlot PErr.aliasedAccounts }
    (dupErr := PErr.aliasedAccounts) (ms := d.metas) (sg := d.sg) (ix := d.ix) (c := d.c) (cpi := d.cpi)
    (linked := d.linked) (returns := d.returns) d.policy d.unlinked rfl
    (fun _ _ => Or.inl ⟨trivial, fun f => f⟩) d.fits d.enough distinct long
    ((specs_iff d _ _).mpr ⟨⟨writable, record⟩, market⟩) (fun _ no => nomatch no) read
    (plan_iff.mpr ⟨narrow, inRange, low, high, rfl⟩) (fun _ => rfl)
  obtain ⟨entry, member⟩ := listed less
  refine ⟨post, ?_⟩
  rw [d.at_start routedSettle, settle_run (pid := d.pid) (st := d.start) d.fits rfl, ite_eq_left long]
  refine (CheckedDispatch.selectOp_iff (by decide)).mpr ⟨entry, member, ?_⟩
  exact ((kinds_are _ member).2.start d.cpi d.linked d.returns d.fits d.enough distinct).trans ran

theorem whoCan : WhoCan :=
  ⟨fun d ok => (Handler.ran _ (safe _) (bounded _ _ _) d.fits (ran_kind d ok).2.2).1,
    fun d => ⟨fun ok => (did d ok).imp fun _ all => all.1, fun ⟨_, may⟩ => works d may⟩⟩

/-- The oracle after a settlement. -/
theorem oracle_new (d : Settle) (ok : d.ok) {price : UInt64} (live : d.oracle.old.lamports ≠ 0)
    (wrote : WroteBut d.c d.committed d.pid [(d.oracle.key, words d price)] []) :
    d.oracle.new = { d.oracle.old with data := DslLifecycle.applyWordsBytes d.oracle.old.data (words d price) } := by
  have new := d.newData ok wrote (i := SettleAccounts.oracle) (.head _) List.not_mem_nil live Rec.Oracle.readBytes
  rwa [show afterWrites _ _ = _ from DslLifecycle.contract_words_apply_data ..] at new

theorem storesThePrice : StoresThePrice := fun d ok => by
  obtain ⟨s, may, _, wrote⟩ := did d ok
  have record := may.2.2.2.1
  refine ⟨s, may, ?_⟩
  change Rec.Oracle.readBytes d.oracle.new.data = _
  rw [oracle_new d ok record.1 wrote]
  exact (state_then_set _ _ _ record.2.2.1 record.2.2.2).1

theorem nothingElse : NothingElse := fun d ok => by
  obtain ⟨s, may, noCalls, wrote⟩ := did d ok
  have record := may.2.2.2.1
  have only := d.onlyData ok wrote (i := SettleAccounts.oracle) (.head _) List.not_mem_nil record.1 Rec.Oracle.readBytes
  have new := oracle_new d ok record.1 wrote
  refine ⟨d.onlyChanges wrote (fun _ listed => ?_) (fun _ no => nomatch no), only,
    ⟨?_, ?_, only.2.2.trans record.2.2.1, ?_⟩, noCalls⟩
  · exact List.mem_singleton.mpr (congrArg Prod.fst (List.mem_singleton.mp listed))
  · rw [new]
    exact record.1
  · rw [new]
    exact record.2.1
  · rw [new]
    exact (state_then_set _ _ _ record.2.2.1 record.2.2.2).2

end Percolator.Oracles.Proofs.EwmaSettlePromises
