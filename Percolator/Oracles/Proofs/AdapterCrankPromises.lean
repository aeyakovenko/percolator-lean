import LeanSVM.Verify.DslAuto
import LeanSVM.Verify.HandlerMeets
import LeanSVM.Verify.LinkedCpiAuto
import LeanSVM.Verify.TransactionHandlerCall
import Percolator.Oracles.Proofs.AdapterCrank

/-!
# Percolator.Oracles.Proofs.AdapterCrankPromises

Op 1 of the adapter: what a successful crank did, and when it succeeds, on the deployed dispatcher.
-/
set_option autoImplicit false

namespace Percolator.Oracles.Proofs.AdapterCrankPromises
open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.VerifiedHandler LeanSVM.Verify.HandlerContract
open LeanSVM.Verify.DslBoundCpiExt LeanSVM.Verify.DslPdaQuery LeanSVM.Verify.DslPdaExt LeanSVM.Verify.CallRecord
open LeanSVM.Verify.ConstructiveChainAuto LeanSVM.Verify.TxForward LeanSVM.Verify.FrameAuto
open Percolator Percolator.Oracle Percolator.OracleAdapter Percolator.Oracles.Audit
open Percolator.Oracles.Audit.AdapterCrank

/-! ### The handler -/

/-- The call of `callAdapterUpdate`, as a declaration. -/
def updateCall : BoundCpiSpecExt (Fin 4) CrankState Update :=
  .signed (.field 0 Rec.Adapter.percProgOff) 3 184 24
    (fun _ _ u => IxBytes.u8 IxOp.updateOracle
      (IxBytes.u64 u.mark (IxBytes.u8 u.fundSign (IxBytes.u64 u.fund IxBytes.nil))))
    (fun _ _ _ => BoundEntries.cons 1 true false (BoundEntries.cons 2 false true BoundEntries.nil))
    (fun s _ _ => { tag := TAG_ORAC_AUTH, seed1 := some (.account 0), bump := s.bump })

theorem after_eq (time _now : UInt64) (s : CrankState) (slot : UInt64) (u : Update) (p : Query.Cursor (Fin 4)) :
    (adapterCrankHandler time).after s slot u p = updateCall.toAfter s slot u p := rfl

theorem safe (time : UInt64) : (adapterCrankHandler time).toUpdateN.Safe := by
  refine (adapterCrankHandler time).toVerifiedHandlerN.safe (tSpecs := fun i => i.elim0)
    (fun i => i.elim0) (fun i => i.elim0) (fun i => i.elim0) (fun i => i.elim0)
    (fun _ _ _ _ _ _ _ _ _ i => i.elim0)

theorem bounded (time : UInt64) : (adapterCrankHandler time).toUpdateN.Bounded := by
  refine (adapterCrankHandler time).toVerifiedHandlerN.bounded (fun p hp => ?_) (fun x _ sat _ => ?_)
  · simp only [adapterCrankHandler, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    all_goals exact ⟨trivial, by decide⟩
  have adapter := sat _ (List.Mem.head _)
  have mkt := sat _ (List.Mem.tail _ (List.Mem.head _))
  change crankStateRead.bounded x
  unfold crankStateRead sideQ
  svm_query_bounds [Nat.add_zero]
  all_goals first
    | exact adapter.fits (by decide) (by decide)
    | exact mkt.fits (by decide) (by decide)

theorem sized : Handler.WellSized updateCall := by
  refine ⟨by decide, fun a slot b => ?_, by decide, fun a slot b => ?_, fun a slot b => ?_,
    fun _ h => by cases h⟩
  · change 18 ≤ 24
    decide
  · change 40 + 72 * 2 ≤ 184
    decide
  · change STACK_MEM_LO.toNat + 24 + 72 + 184 ≤ (STACK_MEM_HI - 40).toNat
    decide

theorem routedCrank : Attempt.Routes Adapter.dispatch 1 crankAdapter := by
  intro c ms sg ix pid st bounds same nonEmpty op
  let b := CommitCoverage.fullBundle (progId := pid) bounds
  have valid : ValidSerializedInput st ACC_MEM_LO (txAccSpecs c ms sg) (UInt64.ofNat ix.size) :=
    LinkedCpiAuto.validSerializedInput_of_mem_eq (s0 := serializeTx c ms sg ix pid) same (bounds.valid_input pid)
  have long : UInt64.ofNat ix.size ≥ 1 := UInt64.le_iff_toNat_le.mpr (by
    rw [show (UInt64.ofNat ix.size).toNat = ix.size from b.ixSlice_len_toNat]
    exact nonEmpty)
  have byte : st.readU8 (afterAccsPtr ACC_MEM_LO (txAccSpecs c ms sg) + 8 + 0) = 1 := by
    have h : b.sPre.readU8 ((TxBuilderAuto.ixSlice b).ptr + 0) = byteArrayRead ix 0 :=
      TxBuilderAuto.readIxByte b 0 nonEmpty
    rw [op] at h
    exact (congrFun same _).trans h
  unfold Adapter.dispatch
  rw [CheckedDispatch.bind_ok valid.parseIxOnly_valid]
  dsimp only
  simp only [SolanaM.require, decide_eq_true long, ↓reduceIte, Bind.bind, SolanaM.bind, SolanaM.pure, loadU8,
    rawLoadU8]
  rw [byte]
  rfl

/-- The seeds that the program signs with are those of `AdapterInit.seeds`. -/
theorem address_iff (adapter : Pubkey) (bump : UInt8) (pid key : Pubkey) :
    pdaMatchesBytes (keySeeds TAG_ORAC_AUTH adapter bump) pid key = true ↔
      IsProgramAddress (AdapterInit.seeds adapter) bump pid key := by
  rw [pdaMatchesBytes_eq_true_iff]
  unfold IsProgramAddress AdapterInit.seeds
  simp [keySeeds, flattenSeedBytes]

/-- The address that Init asks for is one that the crank can sign with. -/
theorem of_canonical {seeds : List UInt8} {pid key : Pubkey} {bump : UInt8}
    (is : CanonicalBump seeds pid key bump) : IsProgramAddress seeds bump pid key := by
  obtain ⟨-, -, digest, -, offCurve, -⟩ := tryFindPda_some_spec _ _ is
  exact ⟨digest.symm, offCurve⟩

/-- What a spec says of a record that the program in account `j` owns, as `sat_record` says it for a record of the
program itself. -/
theorem sat_owned {entry : Ptr → SolanaM Unit} {op : UInt8} {n : Nat} (d : Attempt entry op n) (i j : Fin n)
    (spec : AccountSpec (Fin n)) {size : UInt64} {marker : UInt32} (owner : spec.owner = .account j)
    (magic : spec.magic = none) (tag : spec.tag = some (0, marker)) (exact_ : spec.exactSize = some size)
    (least : spec.minSize ≤ size) :
    spec.Sat d.inputs i ↔ (spec.writable = true → metaIsWritable d.metas (d.key i) = true) ∧
      (spec.signer = true → d.key i ∈ d.sg) ∧ IsRecord (d.c.acctOrEmpty (d.key i)) (d.key j) size marker := by
  have small : (d.c.acctOrEmpty (d.key i)).data.size < 2 ^ 64 := by
    have := d.fits.2.1 (d.metas[i.val]'(Nat.lt_of_lt_of_le i.isLt d.enough)) (List.getElem_mem _)
    exact Nat.lt_of_le_of_lt (Nat.le_add_right _ _) this
  have sized : UInt64.ofNat (d.c.acctOrEmpty (d.key i)).data.size = size ↔
      (d.c.acctOrEmpty (d.key i)).data.size = size.toNat := by
    constructor
    · intro e
      rw [← e, UInt64.toNat_ofNat', Nat.mod_eq_of_lt small]
    · intro e
      rw [e, UInt64.ofNat_toNat]
  constructor
  · intro s
    have live := s.lamports (by
      rw [owner]
      rfl)
    have owned := s.owner
    rw [owner] at owned
    exact ⟨s.writable, fun f => of_decide_eq_true (s.signer f), live, owned, sized.mp (s.exactSize size exact_),
      s.tag 0 marker tag⟩
  · rintro ⟨writes, signs, live, owned, len, tagged⟩
    refine ⟨writes, fun f => decide_eq_true (signs f), ?_, fun _ => ?_, fun off v e => ?_, fun off v e => ?_,
      fun _ => live, fun m e => ?_⟩
    · rw [owner]
      exact owned
    · change spec.minSize ≤ UInt64.ofNat (d.c.acctOrEmpty (d.key i)).data.size
      rw [sized.mpr len]
      exact least
    · rw [magic] at e
      cases e
    · rw [tag] at e
      cases e
      exact tagged
    · rw [exact_] at e
      cases e
      exact sized.mpr len

section
variable (d : Crank)

def adapterSpec : AccountSpec (Fin 4) :=
  { owner := .program, minSize := Rec.Adapter.size, exactSize := some Rec.Adapter.size, tag := some (0, MAGIC_ADAPTER) }

def marketSpec : AccountSpec (Fin 4) :=
  { writable := true, owner := .account 3, minSize := Percolator.Rec.Market.size,
    exactSize := some Percolator.Rec.Market.size, tag := some (0, MAGIC_MARKET) }

theorem adapter_sat : adapterSpec.Sat d.inputs 0 ↔
    IsRecord d.adapter.old d.pid Rec.Adapter.size Rec.Adapter.marker := by
  refine (d.sat_record 0 adapterSpec (size := Rec.Adapter.size) (marker := MAGIC_ADAPTER) rfl rfl rfl rfl
    (UInt64.le_refl _)).trans ?_
  exact ⟨fun h => h.2.2, fun h => ⟨nofun, nofun, h⟩⟩

theorem market_sat : marketSpec.Sat d.inputs 1 ↔ d.market.writable ∧
    IsRecord d.market.old d.core.key Percolator.Rec.Market.size Percolator.Rec.Market.marker :=
  (sat_owned d 1 3 marketSpec rfl rfl rfl rfl (UInt64.le_refl _)).trans
    ⟨fun h => ⟨h.1 rfl, h.2.2⟩, fun h => ⟨fun _ => h.1, nofun, h.2⟩⟩

/-- The checks between the two records, and what was read from them: the page's `facts`, and the stored bump. -/
theorem read_iff {s : CrankState} (read : (crankStateRead (l := 1)).eval d.inputs = .ok s) :
    let a := d.adapter.before
    let m := d.market.before
    (a.percProg, a.market, a.dex, a.marketId) = (d.core.key, d.market.key, m.dex, m.marketId) ∧
    (s.plan ⟨d.c.slot, d.c.unixTimestamp⟩).eval = d.facts.decides ∧ s.bump = a.pdaBump := by
  unfold crankStateRead sideQ at read
  svm_query_ok [Nat.add_zero] at read
  obtain ⟨core, named, dex, id, rfl⟩ := read
  have core := of_decide_eq_true core
  have named := of_decide_eq_true named
  have dex := of_decide_eq_true dex
  exact ⟨Prod.ext core.symm (Prod.ext named.symm (Prod.ext dex.symm id.symm)), rfl, rfl⟩

theorem read_ok (same : let a := d.adapter.before
      let m := d.market.before
      (a.percProg, a.market, a.dex, a.marketId) = (d.core.key, d.market.key, m.dex, m.marketId)) :
    ∃ s : CrankState, (crankStateRead (l := 1)).eval d.inputs = .ok s := by
  have core := (congrArg (·.1) same).symm
  have named := (congrArg (·.2.1) same).symm
  have dex := (congrArg (·.2.2.1) same).symm
  have id := (congrArg (·.2.2.2) same).symm
  unfold crankStateRead sideQ
  simp only [Query.query_bind, Query.query_pure, Query.check_ok, Query.same, Query.byte, Query.word,
    Query.key_account, Query.key_field, Except.ok.injEq, exists_eq_left', exists_and_left, decide_eq_true_eq]
  exact ⟨core, named, dex, beq_iff_eq.mpr id, _, default, default, default, default, rfl⟩

theorem four_keys : (d.metas.take 4).map TxAccMeta.key =
    [d.adapter.key, d.market.key, d.authority.key, d.core.key] := by
  refine List.ext_getElem (by simp [Nat.min_eq_left d.enough]) fun i hi hj => ?_
  simp only [List.getElem_map, List.getElem_take]
  match i, hj with
  | 0, _ => rfl
  | 1, _ => rfl
  | 2, _ => rfl
  | 3, _ => rfl
end

/-- All that a successful crank says of itself. -/
theorem did (d : Crank) (ok : d.ok) : ∃ u made, d.facts.decides = .ok u ∧ d.Allowed ∧
    (d.SignsAsItself ∨ d.authority.signed) ∧ d.calls = [made] ∧ made.Is d.core.key d.asked (request u) ∧
    WroteBut d.c d.committed d.pid [] [d.market.key] := by
  have timed := Handler.untimed (fun now => adapterCrankHandler now.unixTime) d.fits
    (show RanCalling (Handler.entryTimed (fun now => adapterCrankHandler now.unixTime)
      Handler.getClockNow PErr.aliasedAccounts) d.c d.metas d.sg d.ix d.pid d.committed d.calls from
        d.ran_routed routedCrank ok)
  obtain ⟨_, _, _, b, _, _, _, _, _, _, _, slots, _⟩ :=
    Handler.ran (fun _ => adapterCrankHandler d.c.unixTimestamp) (safe _) (bounded _) d.fits timed
  obtain ⟨_, s, u, _, sat, read, computed, _, called, wrote, _⟩ :=
    Handler.ran_call (fun _ => adapterCrankHandler d.c.unixTimestamp) (safe _) (bounded _) (spec := updateCall)
      (when_ := fun _ _ _ => true) sized (fun a slot new p => after_eq d.c.unixTimestamp slot a slot new p) d.fits timed
  obtain ⟨_, s', _, read', _, signs⟩ :=
    Handler.ran_call_signers (fun _ => adapterCrankHandler d.c.unixTimestamp) (safe _) (bounded _) (spec := updateCall)
      (when_ := fun _ _ _ => true) sized (fun a slot new p => after_eq d.c.unixTimestamp slot a slot new p) rfl
      (j := 0) (tag := TAG_ORAC_AUTH) (bump := fun a _ _ => a.bump) (fun _ _ _ => rfl) d.fits timed
  obtain rfl : s = s' := Except.ok.inj (read.symm.trans read')
  obtain ⟨made, one, is⟩ := called
  obtain ⟨same, plan, bump⟩ := read_iff d read
  have adapter := (adapter_sat d).mp (sat _ (List.Mem.head _))
  obtain ⟨writable, market⟩ := (market_sat d).mp (sat _ (List.Mem.tail _ (List.Mem.head _)))
  have decided : d.facts.decides = .ok u := plan.symm.trans computed
  have is : made.Is d.core.key d.asked (request u) := is
  refine ⟨u, made, decided, ⟨?_, adapter, market, writable, same, u, decided⟩, ?_, one, is, wrote⟩
  · have apart : ∀ i j : Fin 4, i ≠ j → d.key i ≠ d.key j := fun i j ne same =>
      ne (Fin.ext (show i.val = j.val from txAccSpecs_nonDup_unique d.c d.metas d.sg (prefixIndex 4 d.enough i).isLt
        (prefixIndex 4 d.enough j).isLt (b.hNonDup _ (slots i).1) (b.hNonDup _ (slots j).1) same))
    change [d.key 0, d.key 1, d.key 2, d.key 3].Nodup
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, not_false_eq_true, List.nodup_nil,
      and_true]
    exact ⟨⟨apart _ _ (by decide), apart _ _ (by decide), apart _ _ (by decide)⟩,
      ⟨apart _ _ (by decide), apart _ _ (by decide)⟩, apart _ _ (by decide)⟩
  · have who := signs made (one ▸ List.mem_singleton_self made) d.authority.key false (by
      unfold CpiCall.hasAccount
      rw [is.2.1]
      exact .tail _ (.head _))
    rcases who with signed | address
    · exact .inr signed
    · rw [bump] at address
      exact .inl ((address_iff _ _ _ _).mp address)

/-- A program accepts a call also after writes to accounts that it is not given. -/
theorem accepts_kept {c c₁ : Chain} {pid program : Pubkey} {cpi : VerifyCpiHandler} {data : List UInt8}
    {accounts : List (Pubkey × Bool × Bool)} {writes : List (Pubkey × Contract.Words)}
    (wrote : Wrote c c₁ pid writes) (apart : ∀ a ∈ accounts, a.1 ∉ writes.map Prod.fst)
    (accepts : Accepts cpi program data accounts c) : Accepts cpi program data accounts c₁ := by
  intro mem inv at_
  have same : ∀ a ∈ accounts, c₁.acctOrEmpty a.1 = c.acctOrEmpty a.1 := fun a inside => wrote.others _ (apart a inside)
  refine accepts mem inv { at_ with infos := ?_, executable := ?_ }
  · rw [at_.infos]
    exact List.map_congr_left fun a inside => by rw [same a inside]
  · intro i a info ha hi notProgram
    exact at_.executable i a info ha hi (by
      rw [same a (List.mem_of_getElem? ha)]
      exact notProgram)

theorem works (d : Crank) (may : d.Allowed) (address : d.SignsAsItself) (accepts : d.CoreAccepts) : d.ok := by
  obtain ⟨unique, adapter, market, writable, same, u, decided⟩ := may
  obtain ⟨s, read⟩ := read_ok d same
  obtain ⟨-, plan, bump⟩ := read_iff d read
  have sat : ∀ p ∈ (adapterCrankHandler d.c.unixTimestamp).specs, p.2.Sat d.inputs p.1 := by
    intro p hp
    simp only [adapterCrankHandler, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · exact (adapter_sat d).mpr adapter
    · exact (market_sat d).mpr ⟨writable, market⟩
  have entries : (updateCall.entries s d.c.slot u).list = [(1, true, false), (2, false, true)] := rfl
  have target : updateCall.target.eval (trailingInputs d.c d.metas d.sg d.ix d.pid (prefixIndex 4 d.enough) 4) =
      d.core.key := congrArg (·.1) same
  have different : d.market.key ≠ d.authority.key := fun same =>
    (List.nodup_cons.mp (List.nodup_cons.mp unique).2).1 (List.mem_cons.mpr (Or.inl same))
  have distinct : ((d.metas.take 4).map TxAccMeta.key).Nodup := by
    rw [four_keys]
    exact unique
  obtain ⟨_, _, _, _, _, post, ran, _⟩ := Handler.works_call_seeds
    (fun _ => adapterCrankHandler d.c.unixTimestamp) (safe _) (bounded _) (spec := updateCall)
    (when_ := fun _ _ _ => true) sized (fun a slot new p => after_eq d.c.unixTimestamp slot a slot new p)
    (signs := [d.authority.key])
    { progId := d.pid, isOffCurve := fun _ => False, isProgPda := fun _ => False, userSigns := fun _ => True,
      pdaSigns := fun _ => True, entrypoint := Handler.entry (fun _ => adapterCrankHandler d.c.unixTimestamp)
        getClockSlot PErr.aliasedAccounts }
    (dupErr := PErr.aliasedAccounts) (ms := d.metas) (sg := d.sg) (ix := d.ix) (c := d.c) (cpi := d.cpi)
    (linked := d.linked) (returns := d.returns) d.policy d.unlinked rfl
    (fun _ _ => Or.inl ⟨trivial, fun f => f⟩) d.fits d.enough distinct d.opcode.1 sat (fun _ hp => (nomatch hp)) read
    (plan.trans decided)
    (fun _ => ⟨0, d.authority.key, rfl, rfl, rfl, by
      change pdaMatchesBytes (keySeeds TAG_ORAC_AUTH d.adapter.key s.bump) d.pid d.authority.key = true
      rw [bump]
      exact (address_iff _ _ _ _).mpr address⟩)
    (fun _ =>
      { program := target.symm
        different := by
          rw [entries]
          exact List.nodup_cons.mpr ⟨fun h => different (List.mem_singleton.mp h),
            List.nodup_cons.mpr ⟨List.not_mem_nil, List.nodup_nil⟩⟩
        writable := fun e member writes => by
          rw [entries] at member
          rcases List.mem_cons.mp member with rfl | member
          · exact ⟨writable, accepts.1⟩
          rw [List.mem_singleton.mp member] at writes
          exact nomatch writes
        signed := fun e member signs => by
          rw [entries] at member
          rcases List.mem_cons.mp member with rfl | member
          · exact nomatch signs
          rw [List.mem_singleton.mp member]
          exact List.mem_append_left _ (List.mem_singleton.mpr rfl) })
    (fun _ c₁ wrote => by
      change Accepts d.cpi (updateCall.target.eval (trailingInputs d.c d.metas d.sg d.ix d.pid
        (prefixIndex 4 d.enough) 4)) (request u) d.asked c₁
      rw [target]
      exact accepts_kept wrote (fun _ _ => List.not_mem_nil) (accepts.2 u decided))
    (by
      change Query.Fits d.inputs 0 Rec.Adapter.percProgOff 32
      unfold Query.Fits
      rw [show (d.inputs.acct 0).data.size = _ from adapter.2.2.1]
      decide) (fun i => i.elim0)
  refine ⟨post, ?_⟩
  rw [d.at_start routedCrank]
  exact (Handler.entryTimed_start (fun now => adapterCrankHandler now.unixTime) PErr.aliasedAccounts
    d.cpi d.linked d.returns d.fits d.enough distinct).trans ran

theorem whoCan : WhoCan := by
  refine ⟨fun d ok => ?_, fun d => ⟨fun ok => ?_, works d⟩⟩
  · exact (Handler.ran (fun _ => adapterCrankHandler d.c.unixTimestamp) (safe _) (bounded _) d.fits
      (Handler.untimed (fun now => adapterCrankHandler now.unixTime) d.fits
        (show RanCalling (Handler.entryTimed (fun now => adapterCrankHandler now.unixTime)
          Handler.getClockNow PErr.aliasedAccounts) d.c d.metas d.sg d.ix d.pid d.committed d.calls from
            d.ran_routed routedCrank ok))).1
  · obtain ⟨_, _, _, may, signs, _⟩ := did d ok
    exact ⟨may, signs⟩

theorem asksCoreForThePrice : AsksCoreForThePrice := fun d ok => by
  obtain ⟨u, made, decided, _, _, one, is, _⟩ := did d ok
  exact ⟨u, made, decided, one, is⟩

theorem nothingElse : NothingElse := fun d ok => by
  obtain ⟨_, _, _, _, _, _, _, wrote⟩ := did d ok
  exact d.onlyChanges wrote (fun _ no => nomatch no) (fun _ listed => listed)

end Percolator.Oracles.Proofs.AdapterCrankPromises
