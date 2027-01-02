import Percolator.Core.Proofs.PriceAnswers
import Percolator.Oracles.Proofs.EwmaCrankHandler

/-!
# Percolator.Oracles.Proofs.EwmaCrankPromises

Op 1 of the EWMA oracle: what a successful crank did, and when it succeeds, on the deployed dispatcher. The four
entries, one for each kind, are one handler with a parameter, so there is one proof.
-/
set_option autoImplicit false

namespace Percolator.Oracles.Proofs.EwmaCrankPromises
open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.VerifiedHandler LeanSVM.Verify.HandlerContract
open LeanSVM.Verify.DslBoundCpiExt LeanSVM.Verify.DslPdaQuery LeanSVM.Verify.DslPdaExt LeanSVM.Verify.CallRecord
open LeanSVM.Verify.ConstructiveChainAuto
open Percolator Percolator.Oracle Percolator.OracleAdapter Percolator.EwmaOracle
open Percolator.Oracles.Audit Percolator.Oracles.Audit.EwmaCrank
open Percolator.Oracles.Proofs.EwmaHandler Percolator.Oracles.Proofs.EwmaCrankHandler

theorem crank_run {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {pid : Pubkey}
    {st : SvmState} (bounds : AgaveTxBounds c ms sg ix) (same : st.mem = (serializeTx c ms sg ix pid).mem) :
    handleCrank ACC_MEM_LO st =
      if 2 ≤ ix.size then CheckedDispatch.selectOp kinds OErr.badFeedFormat (byteArrayRead ix 1) ACC_MEM_LO st
      else .err Err.invalidInstructionData st :=
  second_byte kinds rfl bounds same

/-- A successful crank ran the handler of its kind. -/
theorem ran_kind {n : Nat} (d : Attempt EwmaOracle.dispatch 1 n) (ok : d.ok) :
    2 ≤ d.ix.size ∧ byteArrayRead d.ix 1 ≤ FEED_SWITCHBOARD ∧ RanCalling (Handler.entry
      (handler (byteArrayRead d.ix 1) d.c.unixTimestamp) getClockSlot PErr.aliasedAccounts)
      d.c d.metas d.sg d.ix d.pid d.committed d.calls := by
  obtain ⟨long, entry, member, ran⟩ := kind_ran (by decide) (crank_run d.fits) (d.ran_routed routedCrank ok)
  obtain ⟨less, runs⟩ := kinds_are _ member
  exact ⟨long, less, runs.ran d.fits (by decide) ran⟩

/-- The seeds that the program signs with are those of `EwmaInit.seeds`. -/
theorem address_iff (oracle : Pubkey) (bump : UInt8) (pid key : Pubkey) :
    pdaMatchesBytes (keySeeds TAG_EWMA_AUTH oracle bump) pid key = true ↔
      IsProgramAddress (EwmaInit.seeds oracle) bump pid key := by
  rw [pdaMatchesBytes_eq_true_iff]
  unfold IsProgramAddress EwmaInit.seeds
  simp [keySeeds, flattenSeedBytes]

section
variable (d : Crank)

theorem five_keys : (d.metas.take 5).map TxAccMeta.key =
    [d.oracle.key, d.market.key, d.feed.key, d.authority.key, d.core.key] := by
  refine List.ext_getElem (by simp [Nat.min_eq_left d.enough]) fun i hi hj => ?_
  simp only [List.getElem_map, List.getElem_take]
  match i, hj with
  | 0, _ => rfl
  | 1, _ => rfl
  | 2, _ => rfl
  | 3, _ => rfl
  | 4, _ => rfl

def marketSpec : AccountSpec (Fin 5) :=
  { owner := .account 4, minSize := Percolator.Rec.Market.size, exactSize := some Percolator.Rec.Market.size,
    tag := some ((0 : UInt64), MAGIC_MARKET) }

theorem specs_iff (time slot : UInt64) : (∀ p ∈ (handler d.kind time slot).specs, p.2.Sat d.inputs p.1) ↔
    (d.oracle.writable ∧ IsRecord d.oracle.old d.pid Rec.Oracle.size Rec.Oracle.marker) ∧
    IsRecord d.market.old d.core.key Percolator.Rec.Market.size Percolator.Rec.Market.marker := by
  have oracle : cfgSpec.Sat d.inputs 0 ↔ _ := d.sat_record 0 cfgSpec (size := Rec.Oracle.size)
    (marker := MAGIC_EWMA_ORACLE) rfl rfl rfl rfl (UInt64.le_refl _)
  have market : marketSpec.Sat d.inputs 1 ↔ _ := AdapterCrankPromises.sat_owned d 1 4 marketSpec
    (size := Percolator.Rec.Market.size) (marker := MAGIC_MARKET) rfl rfl rfl rfl (UInt64.le_refl _)
  constructor
  · intro sat
    have o := oracle.mp (sat (0, cfgSpec) (.head _))
    exact ⟨⟨o.1 rfl, o.2.2⟩, (market.mp (sat (1, marketSpec) (.tail _ (.head _)))).2.2⟩
  · rintro ⟨⟨writes, record⟩, other⟩ p member
    change p ∈ [((0 : Fin 5), cfgSpec), (1, marketSpec)] at member
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl
    · exact oracle.mpr ⟨fun _ => writes, nofun, record⟩
    · exact market.mpr ⟨nofun, nofun, other⟩

/-- The three words that a crank stores. -/
def words (o : CrankOut) : HandlerContract.Contract.Words :=
  (Rec.Oracle.set [.driftRemainder o.rem, .lastLivePrice o.lastLive, .lastLiveSlot o.liveSlot]).words
end

/-- All that a successful crank says of itself. -/
theorem did (d : Crank) (ok : d.ok) : ∃ o made, d.Decides o ∧ d.Allowed ∧
    (d.SignsAsItself ∨ d.authority.signed) ∧ d.calls = [made] ∧ made.Is d.core.key d.asked (request o) ∧
    WroteBut d.c d.committed d.pid [(d.oracle.key, words o)] [d.market.key] := by
  obtain ⟨long, less, ran⟩ := ran_kind d ok
  obtain ⟨_, _, _, b, _, _, _, _, _, _, _, slots, _⟩ :=
    Handler.ran (handler d.kind d.c.unixTimestamp) (safe _ _) (bounded _ _ _) d.fits ran
  obtain ⟨_, v, o, _, sat, read, computed, _, called, wrote, _⟩ :=
    Handler.ran_call (handler d.kind d.c.unixTimestamp) (safe _ _) (bounded _ _ _) (spec := updateOracleCall)
      (when_ := fun _ _ _ => true) sized (fun _ _ _ _ => rfl) d.fits ran
  obtain ⟨_, v', _, read', _, signs⟩ :=
    Handler.ran_call_signers (handler d.kind d.c.unixTimestamp) (safe _ _) (bounded _ _ _) (spec := updateOracleCall)
      (when_ := fun _ _ _ => true) sized (fun _ _ _ _ => rfl) rfl (j := 0) (tag := TAG_EWMA_AUTH)
      (bump := fun a _ _ => a.cfg.bump) (fun _ _ _ => rfl) d.fits ran
  obtain rfl : v = v' := Except.ok.inj (read.symm.trans read')
  obtain ⟨made, one, is⟩ := called
  obtain ⟨⟨writable, record⟩, market⟩ := (specs_iff d _ _).mp sat
  obtain ⟨same, room, q, reads, rfl⟩ := (read_iff d less).mp read
  have decides : d.Decides o := ⟨q, reads, computed⟩
  have is : made.Is d.core.key d.asked (request o) := is
  refine ⟨o, made, decides, ⟨long, less, ?_, record, writable, market, same, room, o, decides⟩, ?_, one, is, wrote⟩
  · have ne := apart d b slots
    change [d.key 0, d.key 1, d.key 2, d.key 3, d.key 4].Nodup
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, not_false_eq_true, List.nodup_nil,
      and_true]
    exact ⟨⟨ne _ _ (by decide), ne _ _ (by decide), ne _ _ (by decide), ne _ _ (by decide)⟩,
      ⟨ne _ _ (by decide), ne _ _ (by decide), ne _ _ (by decide)⟩, ⟨ne _ _ (by decide), ne _ _ (by decide)⟩,
      ne _ _ (by decide)⟩
  · rcases signs made (one ▸ List.mem_singleton_self made) d.authority.key false (by
      unfold CpiCall.hasAccount
      rw [is.2.1]
      exact .tail _ (.head _)) with signed | address
    · exact .inr signed
    · exact .inl ((address_iff _ _ _ _).mp address)

/-- The accounts that Core is given are not the oracle. -/
theorem core_apart {d : Crank} (unique : [d.oracle.key, d.market.key, d.feed.key, d.authority.key, d.core.key].Nodup) :
    d.market.key ≠ d.oracle.key ∧ d.authority.key ≠ d.oracle.key ∧ d.market.key ≠ d.authority.key := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at unique
  exact ⟨fun h => unique.1.1 h.symm, fun h => unique.1.2.2.1 h.symm, unique.2.1.2.1⟩

theorem works (d : Crank) (may : d.Allowed) (address : d.SignsAsItself) (accepts : d.CoreAccepts) : d.ok := by
  obtain ⟨long, less, unique, record, writable, market, same, room, o, q, reads, decided⟩ := may
  obtain ⟨market_, authority_, different⟩ := core_apart unique
  have distinct : ((d.metas.take 5).map TxAccMeta.key).Nodup := by
    rw [five_keys]
    exact unique
  have read := (read_iff d less).mpr ⟨same, room, q, reads, rfl⟩
  have entries : (updateOracleCall.entries (viewOf d q) d.c.slot o).list = [(1, true, false), (3, false, true)] := rfl
  have target : updateOracleCall.target.eval (trailingInputs d.c d.metas d.sg d.ix d.pid (prefixIndex 5 d.enough) 5) =
      d.core.key := congrArg (·.1) same
  obtain ⟨_, _, _, _, _, post, ran, -, -, accepted⟩ := Handler.works_call_seeds
    (handler d.kind d.c.unixTimestamp) (safe _ _) (bounded _ _ _) (spec := updateOracleCall)
    (when_ := fun _ _ _ => true) sized (fun _ _ _ _ => rfl) (signs := [d.authority.key])
    { progId := d.pid, isOffCurve := fun _ => False, isProgPda := fun _ => False, userSigns := fun _ => True,
      pdaSigns := fun _ => True, entrypoint := Handler.entry (handler d.kind d.c.unixTimestamp)
        getClockSlot PErr.aliasedAccounts }
    (dupErr := PErr.aliasedAccounts) (ms := d.metas) (sg := d.sg) (ix := d.ix) (c := d.c) (cpi := d.cpi)
    (linked := d.linked) (returns := d.returns) d.policy d.unlinked rfl
    (fun _ _ => Or.inl ⟨trivial, fun f => f⟩) d.fits d.enough distinct long
    ((specs_iff d _ _).mpr ⟨⟨writable, record⟩, market⟩) (fun _ hp => (nomatch hp)) read decided
    (fun _ => ⟨0, d.authority.key, rfl, rfl, rfl, (address_iff _ _ _ _).mpr address⟩)
    (fun _ =>
      { program := target.symm
        different := by
          rw [entries]
          exact List.nodup_cons.mpr ⟨fun h => different (List.mem_singleton.mp h),
            List.nodup_cons.mpr ⟨List.not_mem_nil, List.nodup_nil⟩⟩
        writable := fun e member writes => by
          rw [entries] at member
          rcases List.mem_cons.mp member with rfl | member
          · exact ⟨accepts.1, accepts.2.1⟩
          rw [List.mem_singleton.mp member] at writes
          exact nomatch writes
        signed := fun e member signs => by
          rw [entries] at member
          rcases List.mem_cons.mp member with rfl | member
          · exact nomatch signs
          rw [List.mem_singleton.mp member]
          exact List.mem_append_left _ (List.mem_singleton.mpr rfl) })
    (fun _ c₁ wrote => by
      rw [target]
      refine AdapterCrankPromises.accepts_kept wrote (fun a inside => ?_) (accepts.2.2 o ⟨q, reads, decided⟩)
      change a.1 ∉ [d.oracle.key]
      rcases List.mem_cons.mp inside with rfl | inside
      · exact fun h => market_ (List.mem_singleton.mp h)
      · rw [List.mem_singleton.mp inside]
        exact fun h => authority_ (List.mem_singleton.mp h))
    (by
      change Query.Fits d.inputs 0 Rec.Oracle.percProgOff 32
      unfold Query.Fits
      rw [show (d.inputs.acct 0).data.size = _ from record.2.2.1]
      decide)
  obtain ⟨entry, member⟩ := listed less
  refine ⟨post, ?_, accepted⟩
  rw [d.at_start routedCrank, crank_run (pid := d.pid) (st := d.start) d.fits rfl, ite_eq_left long]
  refine (CheckedDispatch.selectOp_iff (by decide)).mpr ⟨entry, member, ?_⟩
  exact ((kinds_are _ member).2.start d.cpi d.linked d.returns d.fits d.enough distinct).trans ran

theorem whoCan : WhoCan :=
  ⟨fun d ok => (Handler.ran _ (safe _ _) (bounded _ _ _) d.fits (ran_kind d ok).2.2).1, fun d => ⟨fun ok => by
    obtain ⟨_, _, _, may, signs, _⟩ := did d ok
    exact ⟨may, signs⟩, works d⟩⟩

theorem succeedsWithTheRealCore : SucceedsWithTheRealCore := fun d may address real =>
  works d may address ⟨real.1, real.2.1, fun o decided => by
    obtain ⟨takes, answers⟩ := real.2.2 o decided
    have none_ : Wrote d.c d.c d.pid [] := ⟨nofun, nofun, fun _ _ get _ => get, fun _ _ => rfl, rfl, rfl⟩
    exact answers d.c none_ takes.1
      (Core.Proofs.PriceAnswers.core_runs takes none_ ⟨List.not_mem_nil, List.not_mem_nil⟩)⟩

section
variable (d : Crank) (ok : d.ok) {o : CrankOut} (may : d.Allowed)
  (wrote : WroteBut d.c d.committed d.pid [(d.oracle.key, words o)] [d.market.key])
include ok may wrote

/-- The oracle after a crank. -/
theorem oracle_new : d.oracle.new =
    { d.oracle.old with data := DslLifecycle.applyWordsBytes d.oracle.old.data (words o) } := by
  have out : d.oracle.key ∉ [d.market.key] := fun h => (core_apart may.2.2.1).1 (List.mem_singleton.mp h).symm
  have new := d.newData ok wrote (i := CrankAccounts.oracle) (.head _) out may.2.2.2.1.1 Rec.Oracle.readBytes
  rwa [show afterWrites _ _ = _ from DslLifecycle.contract_words_apply_data ..] at new

theorem oracle_read : Rec.Oracle.readBytes d.oracle.new.data = { d.oracle.before with
      lastLiveSlot := o.liveSlot, lastLivePrice := o.lastLive, driftRemainder := o.rem } ∧
    byteArrayReadU32 d.oracle.new.data 0 = Rec.Oracle.marker := by
  have fits : 264 ≤ d.oracle.old.data.size := Nat.le_of_eq may.2.2.2.1.2.2.1.symm
  rw [oracle_new d ok may wrote]
  change Rec.Oracle.readBytes (DslLifecycle.applyWordsBytes d.oracle.old.data (words o)) = _ ∧
    byteArrayReadU32 (DslLifecycle.applyWordsBytes d.oracle.old.data (words o)) 0 = _
  refine ⟨?_, Rec.Oracle.set_marker _ _ fits may.2.2.2.1.2.2.2⟩
  unfold words
  rw [Rec.Oracle.readBytes_set _ _ fits]
  rfl

theorem oracle_only : d.oracle.OnlyDataChanges :=
  d.onlyData ok wrote (i := CrankAccounts.oracle) (.head _)
    (fun h => (core_apart may.2.2.1).1 (List.mem_singleton.mp h).symm) may.2.2.2.1.1 Rec.Oracle.readBytes
end

theorem asksCoreForThePrice : AsksCoreForThePrice := fun d ok => by
  obtain ⟨o, made, decided, may, _, one, is, wrote⟩ := did d ok
  exact ⟨o, made, decided, one, is, (oracle_read d ok may wrote).1⟩

theorem nothingElse : NothingElse := fun d ok => by
  obtain ⟨o, _, _, may, _, _, _, wrote⟩ := did d ok
  have record := may.2.2.2.1
  have only := oracle_only d ok may wrote
  have new := oracle_new d ok may wrote
  refine ⟨d.onlyChanges wrote (fun _ listed => ?_) (fun _ passed => .tail _ passed), only,
    ⟨?_, ?_, only.2.2.trans record.2.2.1, ?_⟩⟩
  · exact List.mem_cons.mpr (.inl (congrArg Prod.fst (List.mem_singleton.mp listed)))
  · rw [new]
    exact record.1
  · rw [new]
    exact record.2.1
  · exact (oracle_read d ok may wrote).2

end Percolator.Oracles.Proofs.EwmaCrankPromises
