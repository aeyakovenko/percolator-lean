import Percolator.Oracles.Proofs.EwmaCrankPlan
import Percolator.Oracles.Proofs.ChainlinkBounds
import Percolator.Oracles.Audit.EwmaCrankProgram
import Percolator.EwmaOracle
import LeanSVM.Verify.TransactionKept

/-! What one successful crank did to the chain, for any way of reading the price. -/

set_option autoImplicit false

namespace Percolator.Oracles.Proofs.EwmaCrankProgram

open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.VerifiedHandler
open LeanSVM.Verify.DslMultiWrite LeanSVM.Verify.DslBoundCpiExt LeanSVM.Verify.CallRecord
open Percolator Percolator.EwmaOracle

variable (read : UInt64 → Query (Fin 5) 2 CrankView)

def cfgSpec : AccountSpec (Fin 5) where
  writable := true
  owner := .program
  minSize := Rec.Oracle.size
  exactSize := some Rec.Oracle.size
  tag := some (0, MAGIC_EWMA_ORACLE)

theorem safe (now : UInt64) : (crank read now).toUpdateN.Safe := by
  refine (crank read now).toVerifiedHandlerN.safe
    (tSpecs := fun _ => cfgSpec)
    (fun i j ne => absurd (Subsingleton.elim (α := Fin 1) i j) ne) (fun _ => List.Mem.head _)
    (fun _ => rfl) (fun _ => rfl) (fun _ _ _ _ _ _ _ _ _ _ => ?_)
  simp only [crank, Writes.put, Writes.nil, HandlerContract.Contract.Fits, List.mem_cons,
    List.not_mem_nil, or_false]
  intro f hf
  rcases hf with rfl | rfl | rfl | rfl
  all_goals
    dsimp only [cfgSpec]
    decide

theorem sized : Handler.WellSized updateOracleCall := by
  refine ⟨by decide, fun a slot b => ?_, by decide, fun a slot b => ?_, fun a slot b => ?_,
    fun _ h => by cases h⟩
  · change 18 ≤ 24
    decide
  · change 40 + 72 * 2 ≤ 184
    decide
  · change STACK_MEM_LO.toNat + 24 + 72 + 184 ≤ (STACK_MEM_HI - 40).toNat
    decide

example (input : Ptr) : crankPyth input = Handler.entryTimed
    (fun now => crank (pythRead now.unixTime) now.slot) Handler.getClockNow PErr.aliasedAccounts input := rfl

example (input : Ptr) :
    crankCustom input = Handler.entry (crank customRead) getClockSlot PErr.aliasedAccounts input := rfl
example (input : Ptr) :
    crankSettling input = Handler.entry (crank settlingRead) getClockSlot PErr.aliasedAccounts input := rfl
example (input : Ptr) :
    crankChainlink input = Handler.entry (crank chainlinkRead) getClockSlot PErr.aliasedAccounts input := rfl
example (input : Ptr) :
    crankSwitchboard input = Handler.entry (crank switchboardRead) getClockSlot PErr.aliasedAccounts input := rfl

theorem custom_bounded (now : UInt64) : (crank customRead now).toUpdateN.Bounded := by
  refine (crank customRead now).toVerifiedHandlerN.bounded (fun p hp => ?_) (fun x _ sat _ => ?_)
  · simp only [crank, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    all_goals exact ⟨trivial, by decide⟩
  have cfg := sat _ (List.Mem.head _)
  have mkt := sat _ (List.Mem.tail _ (List.Mem.head _))
  change (customRead now).bounded x
  unfold customRead crankViewQ crankStateQ crankCfgQ crankMktQ liveFeedQ
  unfold Percolator.Oracle.customQuote Percolator.Oracle.priced
  svm_query_bounds [LeanSVM.Verify.DslIxSysvar.queryU16]
  all_goals first
    | exact cfg.fits (by decide) (by decide)
    | exact mkt.fits (by decide) (by decide)

theorem chainlink_bounded (now : UInt64) : (crank chainlinkRead now).toUpdateN.Bounded := by
  refine (crank chainlinkRead now).toVerifiedHandlerN.bounded (fun p hp => ?_) (fun x _ sat _ => ?_)
  · simp only [crank, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    all_goals exact ⟨trivial, by decide⟩
  have cfg := sat _ (List.Mem.head _)
  have mkt := sat _ (List.Mem.tail _ (List.Mem.head _))
  change (chainlinkRead now).bounded x
  unfold chainlinkRead crankViewQ crankStateQ crankCfgQ crankMktQ liveFeedQ
  unfold Percolator.Oracle.chainlinkQuote Percolator.Oracle.priced
  svm_query_bounds [LeanSVM.Verify.DslIxSysvar.queryU16]
  all_goals first
    | exact cfg.fits (by decide) (by decide)
    | exact mkt.fits (by decide) (by decide)
    | exact ChainlinkBounds.entry_fits _ (ChainlinkBounds.ring_index _ _ (by
        simp only [bne_iff_ne] at *
        first | assumption | omega | exact And.right ‹_›)) _ (by assumption) (by decide)

theorem switchboard_bounded (now : UInt64) : (crank switchboardRead now).toUpdateN.Bounded := by
  refine (crank switchboardRead now).toVerifiedHandlerN.bounded (fun p hp => ?_) (fun x _ sat _ => ?_)
  · simp only [crank, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    all_goals exact ⟨trivial, by decide⟩
  have cfg := sat _ (List.Mem.head _)
  have mkt := sat _ (List.Mem.tail _ (List.Mem.head _))
  change (switchboardRead now).bounded x
  unfold switchboardRead crankViewQ crankStateQ crankCfgQ crankMktQ liveFeedQ
  unfold Percolator.Oracle.switchboardQuote Percolator.Oracle.priced
  svm_query_bounds [LeanSVM.Verify.DslIxSysvar.queryU16]
  all_goals first
    | exact cfg.fits (by decide) (by decide)
    | exact mkt.fits (by decide) (by decide)

theorem pyth_bounded (ts now : UInt64) : (crank (pythRead ts) now).toUpdateN.Bounded := by
  refine (crank (pythRead ts) now).toVerifiedHandlerN.bounded (fun p hp => ?_) (fun x _ sat _ => ?_)
  · simp only [crank, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    all_goals exact ⟨trivial, by decide⟩
  have cfg := sat _ (List.Mem.head _)
  have mkt := sat _ (List.Mem.tail _ (List.Mem.head _))
  change (pythRead ts now).bounded x
  unfold pythRead crankViewQ crankStateQ crankCfgQ crankMktQ liveFeedQ
  unfold Percolator.Oracle.pythQuote Percolator.Oracle.priced
  svm_query_bounds [LeanSVM.Verify.DslIxSysvar.queryU16]
  all_goals first
    | exact cfg.fits (by decide) (by decide)
    | exact mkt.fits (by decide) (by decide)

theorem settling_bounded (now : UInt64) : (crank settlingRead now).toUpdateN.Bounded := by
  refine (crank settlingRead now).toVerifiedHandlerN.bounded (fun p hp => ?_) (fun x _ sat _ => ?_)
  · simp only [crank, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    all_goals exact ⟨trivial, by decide⟩
  have cfg := sat _ (List.Mem.head _)
  have mkt := sat _ (List.Mem.tail _ (List.Mem.head _))
  change (settlingRead now).bounded x
  unfold settlingRead crankViewQ crankStateQ crankCfgQ crankMktQ
  svm_query_bounds [LeanSVM.Verify.DslIxSysvar.queryU16]
  all_goals first
    | exact cfg.fits (by decide) (by decide)
    | exact mkt.fits (by decide) (by decide)

/-- One successful crank, whatever reads the price: the checks passed, `crankPlan` decided, Core
got exactly one `UpdateOracle` with that price, and the four config words hold the result. -/
theorem crank_ran {c c' : Chain} {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray}
    {pid : Pubkey} {calls : List CpiCall} (bounds : AgaveTxBounds c ms sg ix)
    (bounded : (crank read c.slot).toUpdateN.Bounded)
    (success : RanCalling (Handler.entry (crank read) getClockSlot PErr.aliasedAccounts)
      c ms sg ix pid c' calls) :
    ∃ count : 5 ≤ ms.length,
      let x := trailingInputs c ms sg ix pid (prefixIndex 5 count) 5
      ∃ (v : CrankView) (o : CrankOut) (made : CpiCall),
        Saw x c ms sg ix pid ∧
        (∀ p ∈ (crank read c.slot).specs, p.2.Sat x p.1) ∧
        (read c.slot).eval x = .ok v ∧
        (crankPlan ⟨v.state, v.cfg, v.mkt, c.slot, v.feed⟩).eval = .ok o ∧
        calls = [made] ∧
        made.Is (x.key 4) [(x.key 1, true, false), (x.key 3, false, true)]
          (IxBytes.u8 IxOp.updateOracle
            (IxBytes.u64 o.mark (IxBytes.u8 0 (IxBytes.u64 0 IxBytes.nil)))).toBytes ∧
        WroteBut c c' pid
          [(x.key 0, ((crank read c.slot).fields 0 v c.slot o).words)]
          [x.key 1] := by
  obtain ⟨count, v, o, saw, sat, inner, computed, _, called, wrote, _⟩ :=
    Handler.ran_call (crank read) (safe read _) bounded (spec := updateOracleCall)
      (when_ := fun _ _ _ => true) sized (fun a slot new p => rfl) bounds success
  obtain ⟨made, one, is⟩ := called
  exact ⟨count, v, o, made, saw, sat, inner, computed, one, is, wrote⟩

/-! ### From the program's entry point to the crank of one kind -/

open LeanSVM.Verify.CheckedDispatch LeanSVM.Input HandlerContract ConstructiveChainAuto


def rows : OpcodeRows := [(0, Percolator.EwmaOracle.init), (1, handleCrank), (2, handleTriggerSettle)]

theorem dispatch_eq : dispatch = dispatchRows rows PErr.invalidInstruction :=
  funext fun _ => DslEvent.verifiedBody_eq _ _

/-- A successful `[1, kind]` ran the entry of that kind. -/
theorem kind_row {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {pid : Pubkey}
    {st post : SvmState} (bounds : AgaveTxBounds c ms sg ix)
    (same : st.mem = (serializeTx c ms sg ix pid).mem)
    (run : handleCrank ACC_MEM_LO st = .ok () post) :
    2 ≤ ix.size ∧ ∃ h, (byteArrayRead ix 1, h) ∈
        [(Percolator.OracleAdapter.FEED_CUSTOM, crankCustom), (Percolator.OracleAdapter.FEED_PYTH_V2, crankPyth),
            (Percolator.OracleAdapter.FEED_CHAINLINK, crankChainlink), (Percolator.OracleAdapter.FEED_SWITCHBOARD,
            crankSwitchboard), (KIND_SETTLING, crankSettling)] ∧
      h ACC_MEM_LO st = .ok () post := by
  have valid : ValidSerializedInput st ACC_MEM_LO (txAccSpecs c ms sg) (UInt64.ofNat ix.size) :=
    validSerializedInput_of_mem_eq same (serializeTx_valid_input_of_bounds c ms sg ix pid bounds)
  unfold handleCrank at run
  obtain ⟨⟨n, acc, slice, prog⟩, t, parse, run⟩ := (LeanSVM.Verify.bind_ok_iff ..).mp run
  rw [valid.parseIxOnly_valid] at parse
  cases parse
  dsimp only at run
  obtain ⟨_, t, enough, run⟩ := (LeanSVM.Verify.bind_ok_iff ..).mp run
  obtain ⟨check, same2⟩ := (require_ok_iff ..).mp enough
  rw [same2] at run
  have short := bounds.2.2
  have long : 2 ≤ ix.size := by
    have h := of_decide_eq_true check
    rw [ge_iff_le, UInt64.le_iff_toNat_le, UInt64.toNat_ofNat'] at h
    exact Nat.le_trans h (Nat.mod_le _ _)
  obtain ⟨kind, t', load, run⟩ := (LeanSVM.Verify.bind_ok_iff ..).mp run
  have byte : SvmState.readU8 st (afterAccsPtr ACC_MEM_LO (txAccSpecs c ms sg) + 8 + 1) = byteArrayRead ix 1 := by
    have h := serializeTx_ix_byte c ms sg ix pid short long
    exact (congrFun same _).trans h
  change SvmStep.ok (SvmState.readU8 st (afterAccsPtr ACC_MEM_LO (txAccSpecs c ms sg) + 8 + 1)) st
    = .ok kind t' at load
  rw [byte] at load
  cases load
  have chosen : selectOp
      [(Percolator.OracleAdapter.FEED_CUSTOM, crankCustom),
       (Percolator.OracleAdapter.FEED_PYTH_V2, crankPyth), (Percolator.OracleAdapter.FEED_CHAINLINK, crankChainlink),
           (Percolator.OracleAdapter.FEED_SWITCHBOARD, crankSwitchboard), (KIND_SETTLING, crankSettling)]
      Percolator.OracleAdapter.OErr.badFeedFormat (byteArrayRead ix 1) ACC_MEM_LO st = .ok () post := run
  exact ⟨long, (selectOp_iff (by decide)).mp chosen⟩

/-- A successful `[1, kind]` of the program ran the entry that the table names for `kind`. -/
theorem route {c c' : Chain} {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {pid : Pubkey}
    {calls : List CpiCall} {k : UInt8} {entry : Ptr → SolanaM Unit} (bounds : AgaveTxBounds c ms sg ix)
    (success : RanCalling dispatch c ms sg ix pid c' calls) (op : byteArrayRead ix 0 = 1)
    (kind : byteArrayRead ix 1 = k)
    (row : (k, entry) ∈ [(Percolator.OracleAdapter.FEED_CUSTOM, crankCustom),
      (Percolator.OracleAdapter.FEED_PYTH_V2, crankPyth), (Percolator.OracleAdapter.FEED_CHAINLINK, crankChainlink),
          (Percolator.OracleAdapter.FEED_SWITCHBOARD, crankSwitchboard), (KIND_SETTLING, crankSettling)]) :
    RanCalling entry c ms sg ix pid c' calls := by
  obtain ⟨st, post, same, stack, now, time, none, caller, privileges, lens, rent, policy, unlinked, run, rfl,
      recorded⟩ :=
    success
  rw [dispatch_eq] at run
  obtain ⟨_, h, member, done⟩ := dispatchRows_row bounds same run (by decide)
  rw [op] at member
  have : h = handleCrank := by simpa [rows] using member
  subst this
  obtain ⟨_, h', member, ran⟩ := kind_row bounds same done
  rw [kind] at member
  have unique : ([(Percolator.OracleAdapter.FEED_CUSTOM, crankCustom),
      (Percolator.OracleAdapter.FEED_PYTH_V2, crankPyth), (Percolator.OracleAdapter.FEED_CHAINLINK, crankChainlink),
          (Percolator.OracleAdapter.FEED_SWITCHBOARD, crankSwitchboard),
      (KIND_SETTLING, crankSettling)].map Prod.fst).Nodup := by decide
  have : h' = entry := by
    have eq : ∀ (l : List (UInt8 × (Ptr → SolanaM Unit))), (l.map Prod.fst).Nodup →
        ∀ a b, (k, a) ∈ l → (k, b) ∈ l → a = b := by
      intro l
      induction l with
      | nil => intro _ a b m; cases m
      | cons r l ih =>
        intro nd a b ma mb
        obtain ⟨fresh, tail⟩ := List.nodup_cons.mp nd
        rcases List.mem_cons.mp ma with ea | ma <;> rcases List.mem_cons.mp mb with eb | mb
        · exact congrArg Prod.snd (ea.trans eb.symm)
        · exact absurd (List.mem_map.mpr ⟨_, mb, by rw [← ea]⟩) fresh
        · exact absurd (List.mem_map.mpr ⟨_, ma, by rw [← eb]⟩) fresh
        · exact ih tail a b ma mb
    exact eq _ unique h' entry member row
  subst this
  exact ⟨st, post, same, stack, now, time, none, caller, privileges, lens, rent, policy, unlinked, ran, rfl, recorded⟩

/-! ### The sentences -/

open Percolator.Oracles.Audit.EwmaCrankProgram

/-- What the checks shared by all kinds say about an accepted read. -/
theorem view_ok {x : Inputs (Fin 5)} {st : UInt8}
    {quote : CrankCfg → Query (Fin 5) 2 Percolator.Oracle.Quote} {v : CrankView}
    (h : (crankViewQ st quote).eval x = .ok v) :
    byteArrayRead (x.acct 0).data Rec.Oracle.stateOff.toNat = st ∧
    x.key 4 = (Key.field 0 Rec.Oracle.percProgOff).get x ∧
    x.key 1 = (Key.field 0 Rec.Oracle.marketOff).get x ∧
    v.state = st ∧ v.word0 = byteArrayReadU64 (x.acct 0).data 0 ∧
    v.cfg = cfgOf (x.acct 0).data ∧ v.mkt = mktOf (x.acct 1).data ∧
    (quote v.cfg).eval x = .ok v.feed := by
  unfold crankViewQ crankStateQ crankCfgQ crankMktQ at h
  svm_query_ok [LeanSVM.Verify.DslIxSysvar.queryU16] at h
  obtain ⟨⟨h1, h2, h3⟩, q, hq, rfl⟩ := h
  exact ⟨h1, of_decide_eq_true h2, of_decide_eq_true h3, rfl, rfl, rfl, rfl, hq⟩

theorem cranked {c c' : Chain} {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {pid : Pubkey}
    {calls : List CpiCall} {st : UInt8}
    {quote : UInt64 → CrankCfg → Query (Fin 5) 2 Percolator.Oracle.Quote}
    {quoted : Inputs (Fin 5) → Handler.ClockNow → CrankCfg → Percolator.Oracle.Quote → Prop}
    (bounds : AgaveTxBounds c ms sg ix)
    (bounded : (crank (fun now => crankViewQ st (quote now)) c.slot).toUpdateN.Bounded)
    (means : ∀ x q, (quote c.slot (cfgOf (x.acct 0).data)).eval x = .ok q →
      quoted x ⟨c.slot, c.unixTimestamp⟩ (cfgOf (x.acct 0).data) q)
    (success : RanCalling (Handler.entry (crank (fun now => crankViewQ st (quote now))) getClockSlot
      PErr.aliasedAccounts) c ms sg ix pid c' calls) :
    Cranked st quoted c c' ms sg ix pid calls := by
  obtain ⟨count, v, o, made, saw, sat, inner, computed, one, is, wrote⟩ :=
    crank_ran _ bounds bounded success
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := view_ok inner
  have cfg := sat _ (List.Mem.head _)
  have mkt := sat _ (List.Mem.tail _ (List.Mem.head _))
  have owner : (_ : ChainAcct).owner = pid := cfg.owner.trans saw.program
  refine ⟨_, saw, owner, cfg.writable rfl, cfg.exactSize _ rfl, cfg.tag _ _ rfl, h1, h2, h3,
    mkt.owner, mkt.exactSize _ rfl, mkt.tag _ _ rfl, v.feed, o, made, ?_, ?_, one, is, ?_⟩
  · rw [← h6]
    exact h6 ▸ means _ _ (h6 ▸ h8)
  · rw [h4, h6, h7] at computed
    exact computed
  · rw [← h5, ← h4]
    exact wrote

theorem custom : CrankOfKind Percolator.OracleAdapter.FEED_CUSTOM STATE_LIVE CustomQuoted := by
  intro c c' ms sg ix pid calls bounds success op kind
  refine cranked (quote := fun now cfg => do
      liveFeedQ Percolator.OracleAdapter.FEED_CUSTOM
      Percolator.Oracle.customQuote (2 : Fin 5) now cfg.maxAge) bounds (custom_bounded _) (fun x q h => ?_)
    (route (entry := crankCustom) bounds success op kind (List.Mem.head _))
  svm_query_ok [liveFeedQ] at h
  exact ⟨⟨h.1.1, of_decide_eq_true h.1.2.1, of_decide_eq_true h.1.2.2⟩, h.2⟩

theorem pyth : CrankOfKind Percolator.OracleAdapter.FEED_PYTH_V2 STATE_LIVE PythQuoted := by
  intro c c' ms sg ix pid calls bounds success op kind
  have timed := Handler.untimed (fun now => crank (pythRead now.unixTime) now.slot) bounds
    (route (entry := crankPyth) bounds success op kind (List.Mem.tail _ (List.Mem.head _)))
  refine cranked (quote := fun now cfg => do
      liveFeedQ Percolator.OracleAdapter.FEED_PYTH_V2
      let flags ← Query.byte 0 Rec.Oracle.flagsOff
      Percolator.Oracle.pythQuote (2 : Fin 5) ((flags &&& FLAG_PIN_LIVE_FID) != 0)
        (.field 0 Rec.Oracle.liveFeedIdOff) now c.unixTimestamp cfg.maxAge) bounds (pyth_bounded _ _)
    (fun x q h => ?_) timed
  svm_query_ok [liveFeedQ] at h
  exact ⟨⟨h.1.1, of_decide_eq_true h.1.2.1, of_decide_eq_true h.1.2.2⟩, h.2⟩

theorem chainlink :
    CrankOfKind Percolator.OracleAdapter.FEED_CHAINLINK STATE_LIVE ChainlinkQuoted := by
  intro c c' ms sg ix pid calls bounds success op kind
  refine cranked (quote := fun now cfg => do
      liveFeedQ Percolator.OracleAdapter.FEED_CHAINLINK
      Percolator.Oracle.chainlinkQuote (2 : Fin 5) now cfg.maxAge) bounds (chainlink_bounded _)
    (fun x q h => ?_) (route (entry := crankChainlink) bounds success op kind (List.Mem.tail _ (List.Mem.tail _
        (List.Mem.head _))))
  svm_query_ok [liveFeedQ] at h
  exact ⟨⟨h.1.1, of_decide_eq_true h.1.2.1, of_decide_eq_true h.1.2.2⟩, h.2⟩

theorem switchboard :
    CrankOfKind Percolator.OracleAdapter.FEED_SWITCHBOARD STATE_LIVE SwitchboardQuoted := by
  intro c c' ms sg ix pid calls bounds success op kind
  refine cranked (quote := fun now cfg => do
      liveFeedQ Percolator.OracleAdapter.FEED_SWITCHBOARD
      Percolator.Oracle.switchboardQuote (2 : Fin 5) now cfg.maxAge) bounds (switchboard_bounded _)
    (fun x q h => ?_) (route (entry := crankSwitchboard) bounds success op kind (List.Mem.tail _ (List.Mem.tail _
        (List.Mem.tail _ (List.Mem.head _)))))
  svm_query_ok [liveFeedQ] at h
  exact ⟨⟨h.1.1, of_decide_eq_true h.1.2.1, of_decide_eq_true h.1.2.2⟩, h.2⟩

theorem settling : CrankOfKind KIND_SETTLING STATE_SETTLING NoQuote := by
  intro c c' ms sg ix pid calls bounds success op kind
  refine cranked (quote := fun _ _ => Query.pure ⟨false, 0, 0⟩) bounds (settling_bounded _)
    (fun x q h => ?_) (route (entry := crankSettling) bounds success op kind (List.Mem.tail _ (List.Mem.tail _
        (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))
  cases h
  rfl

theorem pythFreshness : PythFreshness := by
  intro slot now published posted maxAge
  have sign : ∀ a : UInt64, (a >>> 63 == 0) = true ↔ a.toNat < 2 ^ 63 := by
    intro a
    rw [beq_iff_eq, ← UInt64.toNat_inj, UInt64.toNat_shiftRight]
    change a.toNat >>> 63 = 0 ↔ _
    rw [Nat.shiftRight_eq_div_pow]
    omega
  have age : (now >= published && now - published <= maxAge) = true ↔
      published.toNat ≤ now.toNat ∧ now.toNat - published.toNat ≤ maxAge.toNat := by
    rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq, ge_iff_le, UInt64.le_iff_toNat_le]
    refine and_congr_right fun h => ?_
    rw [UInt64.le_iff_toNat_le, UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr h)]
  have ahead : (published > now && published - now <= 30) = true ↔
      now.toNat < published.toNat ∧ published.toNat - now.toNat ≤ 30 := by
    rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq, gt_iff_lt, UInt64.lt_iff_toNat_lt]
    refine and_congr_right fun h => ?_
    rw [UInt64.le_iff_toNat_le,
      UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (Nat.le_of_lt h))]
    exact Iff.rfl
  unfold Percolator.Oracle.pythFresh
  rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, Bool.or_eq_true, sign, sign, age, ahead,
    decide_eq_true_eq]
  simp only [and_assoc]

theorem onlyKinds : OnlyKinds := by
  intro c c' ms sg ix pid calls bounds success op
  obtain ⟨st, post, same, stack, now, time, none, caller, privileges, lens, rent, policy, unlinked, run, rfl,
      recorded⟩ :=
    success
  rw [dispatch_eq] at run
  obtain ⟨_, h, member, done⟩ := dispatchRows_row bounds same run (by decide)
  rw [op] at member
  have : h = handleCrank := by simpa [rows] using member
  subst this
  obtain ⟨long, _, member, _⟩ := kind_row bounds same done
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at member
  refine ⟨long, ?_⟩
  rcases member with ⟨e, _⟩ | ⟨e, _⟩ | ⟨e, _⟩ | ⟨e, _⟩ | ⟨e, _⟩
  · exact .inl e
  · exact .inr (.inl e)
  · exact .inr (.inr (.inl e))
  · exact .inr (.inr (.inr (.inl e)))
  · exact .inr (.inr (.inr (.inr e)))

theorem crankProgram : CrankProgram :=
  { custom, pyth, chainlink, switchboard, settling, pythFreshness, onlyKinds }

end Percolator.Oracles.Proofs.EwmaCrankProgram
