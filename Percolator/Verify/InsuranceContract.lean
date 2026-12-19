import LeanSVM.Verify.StrictInput
import LeanSVM.Verify.HandlerGuard
import LeanSVM.Verify.MathSpecs
import Percolator.Verify.PromiseDelayedExitFwdKit
import Percolator.InsuranceModule

/-! Insurance and buffer receipt contracts over the account database. -/
namespace Percolator.Verify.PromiseInsBufDelayedExitFwd
open LeanSVM LeanSVM.Verify HandlerContract Percolator.InsuranceModule

/-- Typed view of the `InsReceipt` account (`InsRecOff`). -/
svm_struct InsReceipt where
  | magic : u32 @ 0
  | bucket : u32 @ 4
  | shares : u64 @ 8
  | pool : pubkey @ 16
  | owner : pubkey @ 48
  | depositSlot : u64 @ 80
  | pending : u64 @ 88
  | unlock : u64 @ 96
  | startSlot : u64 @ 104
  | requestSlot : u64 @ 112
  | exitCap : u64 @ 120
  | minShares : u64 @ 128

abbrev recOf (c : Chain) (k : Pubkey) : InsReceipt := InsReceipt.readBytes (c.acctOrEmpty k).data

/-- Transaction privileges are independent of the instruction. The owner may be the fee payer. -/
structure QueueShape where
  receipt : Bool := true
  owner : Bool := false
  extra : List TxAccMeta := []
  pool : Bool := false
  market : Bool := false

def cancelMetas (receipt owner : Pubkey) (q : QueueShape := {}) : List TxAccMeta :=
  ⟨receipt, q.receipt⟩ :: ⟨owner, q.owner⟩ :: q.extra

def queueFields (pending slot unlock cap : UInt64) : Contract.Words :=
  [(InsRecOff.pendingWithdrawShares, pending), (InsRecOff.withdrawRequestSlot, slot),
   (InsRecOff.withdrawUnlockSlot, unlock), (InsRecOff.exitCapPayout, cap)]

/-- The compiler and the database model use the same signed update. -/
theorem cancel_layout : Record.Layout cancelAction := by
  refine ⟨by decide, by decide, fun _ => List.cons_ne_nil _ _, fun slot => ?_⟩
  simp [Contract.Fits, cancelAction, Writes.put, Writes.nil]
  decide

abbrev cancelContract (c : Chain) (receipt owner : Pubkey) : Contract :=
  Record.model cancelAction c receipt owner

variable {pid receipt owner : Pubkey} {c : Chain} {sg : List Pubkey}

theorem cancel_enabled {q : QueueShape} :
    (cancelContract c receipt owner).Enabled (fun _ _ => False) ⟨pid, cancelMetas receipt owner q, sg⟩
      c.acctOrEmpty ↔ metaIsWritable (cancelMetas receipt owner q) receipt = true ∧
    owner ∈ sg ∧ (c.acctOrEmpty receipt).owner = pid ∧
    (c.acctOrEmpty receipt).data.size = InsReceipt.size.toNat ∧
    (recOf c receipt).magic = MAGIC_INS_RECPT ∧ (recOf c receipt).owner = owner := by
  exact Record.enabled cancel_layout

open MathSpecs Percolator.Verify.PromiseDelayedExitFwdKit

/-- Typed view of the `InsPool` fields the exit handlers read (`InsPoolOff`). -/
svm_struct InsPool where
  | magic : u32 @ 0
  | kind : u8 @ 5
  | totalShares : u64 @ 16
  | core : pubkey @ 24
  | market : pubkey @ 88
  | delay : u64 @ 152
  | marketId : u64 @ 160

/-- Cash NAV a queued exit is priced at, by pool kind: `I + F` for insurance (`0`), `B` for a buffer pool. -/
def navRec (k : UInt8) (m : Market) : UInt64 := if k == 0 then m.insurance + m.insFronted else m.buffer

/-- The pool and market of an account. -/
abbrev poolOf (c : Chain) (k : Pubkey) : InsPool := InsPool.readBytes (c.acctOrEmpty k).data
abbrev mktOf (c : Chain) (k : Pubkey) : Market := Market.readBytes (c.acctOrEmpty k).data

/-- `RequestWithdraw` accounts: the pool, the writable receipt, its owner and the pool's market. -/
def requestMetas (pool receipt owner mkt : Pubkey) (q : QueueShape := {}) : List TxAccMeta :=
  ⟨pool, q.pool⟩ :: ⟨receipt, q.receipt⟩ :: ⟨owner, q.owner⟩ :: ⟨mkt, q.market⟩ :: q.extra

/-- A reused key does not identify a market without its owner, layout, magic and instance id. -/
def matching (c : Chain) (pool mkt : Pubkey) : Bool :=
  decide ((c.acctOrEmpty mkt).owner = (poolOf c pool).core) &&
  decide (Market.size.toNat ≤ (c.acctOrEmpty mkt).data.size) &&
  (mktOf c mkt).magic == MAGIC_MARKET && (mktOf c mkt).marketId == (poolOf c pool).marketId

def requestCash (c : Chain) (pool mkt : Pubkey) : UInt64 :=
  if matching c pool mkt then navRec (poolOf c pool).kind (mktOf c mkt) else 0

/-- Pre-state bounds for queueing shares, including when the market has closed or been replaced. -/
structure RequestReady (c : Chain) (pid pool receipt owner mkt : Pubkey) (ix : ByteArray) : Prop where
  tag : byteArrayRead ix 0 = 4
  len : 9 ≤ ix.size
  poolOwn : (c.acctOrEmpty pool).owner = pid
  poolSize : InsPool.size.toNat ≤ (c.acctOrEmpty pool).data.size
  poolMagic : (poolOf c pool).magic = MAGIC_INS_POOL
  market : (poolOf c pool).market = mkt
  delay : 0 < (poolOf c pool).delay
  total : 0 < (poolOf c pool).totalShares
  recOwn : (c.acctOrEmpty receipt).owner = pid
  recSize : (c.acctOrEmpty receipt).data.size = InsReceipt.size.toNat
  recMagic : (recOf c receipt).magic = MAGIC_INS_RECPT
  bound : (recOf c receipt).pool = pool
  mine : (recOf c receipt).owner = owner
  pos : 0 < ixReq ix
  le : ixReq ix ≤ (recOf c receipt).shares
  navFit : matching c pool mkt → (poolOf c pool).kind = 0 →
    (mktOf c mkt).insurance.toNat + (mktOf c mkt).insFronted.toNat < 2 ^ 64
  capFit : floorMulDiv (ixReq ix).toNat (requestCash c pool mkt).toNat (poolOf c pool).totalShares.toNat < 2 ^ 64
  slotFit : c.slot.toNat + (poolOf c pool).delay.toNat < 2 ^ 64

/-- The receipt after a queued request of `ix`'s shares at `c`'s slot, pool and market. -/
def requested (c : Chain) (pool mkt : Pubkey) (ix : ByteArray) (r : InsReceipt) : InsReceipt :=
  { r with pending := ixReq ix, requestSlot := c.slot, unlock := c.slot + (poolOf c pool).delay,
           exitCap := UInt64.ofNat (floorMulDiv (ixReq ix).toNat
             (requestCash c pool mkt).toNat (poolOf c pool).totalShares.toNat) }

theorem stale_cap {c : Chain} {pool mkt : Pubkey} (closed : matching c pool mkt = false)
    (ix : ByteArray) (r : InsReceipt) : (requested c pool mkt ix r).exitCap = 0 := by
  simp [requested, requestCash, closed, floorMulDiv]

def requestFields (r : InsReceipt) := queueFields r.pending r.requestSlot r.unlock r.exitCap

open scoped LeanSVM.Verify.Query

theorem request_layout (k : UInt8) : (requestAction k).Safe := by
  intro x slot fs h
  obtain ⟨_, q, read, unlock, _, rfl⟩ := (Query.Update.eval_ok ..).mp h
  svm_query_ok [requestAction, quote] at read
  obtain ⟨wr, _, _, own, sz, _⟩ := read
  have size : InsRecOff.size.toNat ≤ (x.acct Pos.receipt).data.size := by
    rw [← sz, UInt64.toNat_ofNat']
    exact Nat.mod_le _ _
  refine ⟨wr, of_decide_eq_true own, fun f hf => Nat.le_trans ?_ size⟩
  revert f
  simp [requestAction, Writes.put, Writes.nil]
  decide

def requestIndex (q : QueueShape) : Pos → Fin (q.extra.length + 4)
  | .pool => ⟨0, by omega⟩
  | .receipt => ⟨1, by omega⟩
  | .owner => ⟨2, by omega⟩
  | .mkt => ⟨3, by omega⟩

abbrev requestInput (c : Chain) (pid pool receipt owner mkt : Pubkey) (sg : List Pubkey) (ix : ByteArray)
    (q : QueueShape) := Query.inputs c (requestMetas pool receipt owner mkt q) sg ix pid (requestIndex q)

abbrev requestContract (c : Chain) (pid pool receipt owner mkt : Pubkey) (sg : List Pubkey) (ix : ByteArray)
    (q : QueueShape := {}) :=
  (requestAction (poolOf c pool).kind).model (requestInput c pid pool receipt owner mkt sg ix q) c.slot

variable {q : QueueShape}
variable {pool mkt : Pubkey} {ix : ByteArray}

local notation "act" => requestAction (InsPool.kind (poolOf c pool))
local notation "args" => requestInput c pid pool receipt owner mkt sg ix q

open ConstructiveChainAuto
local notation "rm" => requestMetas pool receipt owner mkt q

private theorem nav_ok (k : UInt8)
    (fits : k = 0 → (mktOf c mkt).insurance.toNat + (mktOf c mkt).insFronted.toNat < 2 ^ 64) :
    (navQuote k).eval args = .ok (navRec k (mktOf c mkt)) := by
  unfold navQuote navRec
  by_cases h : k = 0
  · simp only [Query.branch, beq_iff_eq.mpr h, ↓reduceIte]
    svm_query_ok [Query.add, Query.Scalar.query, Query.Scalar.add]
    exact ⟨fits h, rfl⟩
  simp only [Query.branch, beq_iff_eq, h, ↓reduceIte]
  rfl

theorem request_bounded (k : UInt8) : (requestAction k).Bounded := by
  intro x _
  svm_query_bounds [requestAction, quote, navQuote, Query.add, Query.mulDiv]

theorem price (S : StrictInput.Prefix 4 c rm sg ix pid) (R : RequestReady c pid pool receipt owner mkt ix)
    (auth : owner ∈ sg) (idle : (recOf c receipt).pending = 0)
    (wr : metaIsWritable rm receipt = true) :
    (act).eval args c.slot = .ok (requestFields (requested c pool mkt ix (recOf c receipt))) := by
  have wide {k : Pubkey} {amt : UInt64} (mem : (⟨k, q.pool⟩ : TxAccMeta) ∈ rm)
      (size : amt.toNat ≤ (c.acctOrEmpty k).data.size) : UInt64.ofNat (c.acctOrEmpty k).data.size ≥ amt := by
    apply UInt64.le_iff_toNat_le.mpr
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by
      exact Nat.lt_of_le_of_lt (Nat.le_add_right _ _) (S.bounds.2.1 _ mem))]
    exact size
  let nav := requestCash c pool mkt
  let cap := UInt64.ofNat (floorMulDiv (ixReq ix).toNat nav.toNat (poolOf c pool).totalShares.toNat)
  refine (Query.Update.eval_ok ..).mpr ⟨R.len, (ixReq ix, (poolOf c pool).delay, cap), ?_, _, ?_, rfl⟩
  · svm_query_ok [requestAction, quote]
    refine ⟨?_, decide_eq_true auth, ⟨decide_eq_true R.poolOwn, wide (k := pool) (by simp [requestMetas]) R.poolSize,
      R.poolMagic⟩,
      decide_eq_true R.recOwn, ?_, R.recMagic, decide_eq_true R.bound, decide_eq_true R.mine, R.pos, R.delay,
      decide_eq_true R.market.symm, R.total, R.le, idle,
      nav, ?_, cap, ?_, rfl⟩
    · exact wr
    · change UInt64.ofNat (c.acctOrEmpty receipt).data.size = _
      rw [R.recSize]
      rfl
    · simp only [Query.branch]
      have eq : decide (UInt64.ofNat ((args).acct Pos.mkt).data.size ≥ MktOff.size) =
          decide (Market.size.toNat ≤ (c.acctOrEmpty mkt).data.size) := by
        change decide (UInt64.ofNat (c.acctOrEmpty mkt).data.size ≥ MktOff.size) = _
        apply Bool.eq_iff_iff.mpr
        rw [decide_eq_true_eq, decide_eq_true_eq, ge_iff_le, UInt64.le_iff_toNat_le,
          UInt64.toNat_ofNat', Nat.mod_eq_of_lt]
        have h := S.bounds.2.1 ⟨mkt, q.market⟩ (by simp [requestMetas])
        exact Nat.lt_of_le_of_lt (Nat.le_add_right _ _) h
      rw [eq]
      let header := decide ((c.acctOrEmpty mkt).owner = (poolOf c pool).core) &&
        decide (Market.size.toNat ≤ (c.acctOrEmpty mkt).data.size)
      let fields := (mktOf c mkt).magic == MAGIC_MARKET && (mktOf c mkt).marketId == (poolOf c pool).marketId
      change (if header then (if fields then (navQuote (poolOf c pool).kind).eval args else .ok 0) else .ok 0) =
        .ok (requestCash c pool mkt)
      have test : matching c pool mkt = (header && fields) := by simp only [matching, header, fields, Bool.and_assoc]
      unfold requestCash
      have merge {α : Type} (p q : Bool) (y z : α) :
          (if p then (if q then y else z) else z) = if p && q then y else z := by
        cases p
        all_goals rfl
      rw [merge, ← test]
      split
      · exact nav_ok _ (R.navFit ‹_›)
      rfl
    simp only [Query.mulDiv, Query.Scalar.query, Query.Scalar.mulDiv, Query.succeeds_test]
    exact ⟨⟨fun h => absurd (h ▸ R.total : (0 : UInt64) < 0) (by decide), R.capFit⟩, rfl⟩
  simp only [requestAction, Query.Scalar.add, Query.succeeds_test]
  exact ⟨R.slotFit, rfl⟩

theorem request_enabled (S : StrictInput.Prefix 4 c rm sg ix pid) (R : RequestReady c pid pool receipt owner mkt ix) :
    (requestContract c pid pool receipt owner mkt sg ix q).Enabled (fun _ _ => False)
      ⟨pid, rm, sg⟩ c.acctOrEmpty ↔ metaIsWritable rm receipt = true ∧ owner ∈ sg ∧ (recOf c receipt).pending = 0 := by
  refine (Query.Update.enabled (act) (request_layout _) (c := c) (ms := rm)
    (sg := sg) (ix := ix) (pid := pid) (requestIndex q)).trans ?_
  refine ⟨?_, fun h => ⟨_, price S R h.2.1 h.2.2 h.1⟩⟩
  rintro ⟨fs, ok⟩
  obtain ⟨_, _, read, _⟩ := (Query.Update.eval_ok ..).mp ok
  svm_query_ok [requestAction, quote] at read
  obtain ⟨wr, auth, _, _, _, _, _, _, _, _, _, _, _, idle, _⟩ := read
  exact ⟨wr, of_decide_eq_true auth, idle⟩

/-- Unguarded market probe (pre-`dae6a4c` pattern): loads `MktOff.magic` and `MktOff.marketId`
before branching on `size mkt >= MktOff.size`. -/
def unguardedMarketNav (k : UInt8) : Query Pos 9 UInt64 := do
  let live := (← Query.same (.owner .mkt) (.field .pool InsPoolOff.percolatorProg)) &&
    (← Query.size .mkt) >= MktOff.size && (← Query.tag .mkt MktOff.magic) == MAGIC_MARKET &&
    (← Query.word .mkt MktOff.marketId) == (← Query.word .pool InsPoolOff.marketId)
  Query.branch live (navQuote k) (Pure.pure 0)

/-- Any closed/reaped 0-byte market account violates `Query.bounded` on the unguarded probe. -/
theorem unguardedMarketNav_unbounded (k : UInt8) (x : Query.Inputs Pos)
    (reaped : (x.acct .mkt).data.size = 0) : ¬ (unguardedMarketNav k).bounded x := by
  intro h
  simp only [unguardedMarketNav, Bind.bind, Query.bind, Query.same, Query.size, Query.tag,
    Query.Fits, AccountRegion.fits, reaped] at h
  exact absurd (h.2 _ rfl |>.2 _ rfl |>.1) (by decide)

/-- Non-vacuous chain-level witness: whenever `mkt` is absent (reaped) and `9 ≤ ix.size`,
the unguarded probe fails `Query.bounded` while `requestAction` stays bounded. -/
theorem reaped_market_bounded_gap (k : UInt8) (reaped : c.accts mkt = none) (len : 9 ≤ ix.size) :
    ¬ (unguardedMarketNav k).bounded args ∧ (requestAction k).read.bounded args :=
  ⟨unguardedMarketNav_unbounded k args
      (by simp [requestInput, Query.inputs, requestMetas, requestIndex, Chain.acctOrEmpty, reaped]),
    request_bounded k args len⟩

section CloseReceipt

theorem close_bounded : closeAction.Bounded := by
  intro x _
  simp only [closeAction, closeQuery, Query.bounded_bind, Pure.pure, Query.check,
    Query.same, Query.Key.fits, Query.size, Query.writable, Query.signer, Query.tag, Query.word,
    Query.succeeds_test, Except.ok.injEq, true_and, and_true, forall_const, implies_true,
    forall_eq', decide_eq_true_eq, beq_iff_eq, Query.Fits, AccountRegion.fits]
  intro _ _ _ _ _ hsz
  refine ⟨Nat.le_trans (by decide) (UInt64.le_iff_toNat_le.mp (UInt64.le_of_eq hsz.symm)),
    fun _ => ⟨Nat.le_trans (by decide) (UInt64.le_iff_toNat_le.mp (UInt64.le_of_eq hsz.symm)),
      fun _ => Nat.le_trans (by decide) (UInt64.le_iff_toNat_le.mp (UInt64.le_of_eq hsz.symm))⟩⟩

theorem close_layout : closeAction.Safe := by
  intro x slot fs h
  obtain ⟨_, _, _, read, _, _, rfl⟩ := (Query.Close.eval_ok ..).mp h
  svm_query_ok [closeAction, closeQuery] at read
  obtain ⟨ne, wrR, wrO, _, own, sz, _⟩ := read
  have size : InsRecOff.size.toNat ≤ (x.acct ClosePos.receipt).data.size := by
    rw [← sz, UInt64.toNat_ofNat']
    exact Nat.mod_le _ _
  have ne' : x.key ClosePos.receipt ≠ x.key ClosePos.owner :=
    fun h => Bool.noConfusion ((congrArg (!·) (decide_eq_true h)).symm.trans ne)
  refine ⟨ne', wrR, wrO, of_decide_eq_true own, fun f hf => Nat.le_trans ?_ size⟩
  revert f
  simp [closeAction, closeWrites, Writes.put, Writes.nil]
  decide

def closeIndex (q : QueueShape) : ClosePos → Fin (q.extra.length + 2)
  | .receipt => ⟨0, by omega⟩
  | .owner => ⟨1, by omega⟩

abbrev closeInput (c : Chain) (pid receipt owner : Pubkey) (sg : List Pubkey) (ix : ByteArray)
    (q : QueueShape) := Query.inputs c (cancelMetas receipt owner q) sg ix pid (closeIndex q)

abbrev closeContract (c : Chain) (pid receipt owner : Pubkey) (sg : List Pubkey) (ix : ByteArray)
    (q : QueueShape := {}) :=
  closeAction.model (closeInput c pid receipt owner sg ix q) 0

local notation "cm" => cancelMetas receipt owner q
local notation "cargs" => closeInput c pid receipt owner sg ix q

theorem close_reaped (ok : ∃ fs, closeAction.eval cargs 0 = .ok fs) :
    (closeContract c pid receipt owner sg ix q).commit ⟨pid, cm, sg⟩ c receipt = none :=
  closeAction.reaped close_layout (c := c) (ms := cm) (sg := sg) (ix := ix) (pid := pid) (closeIndex q) 0 ok

theorem close_credit (ok : ∃ fs, closeAction.eval cargs 0 = .ok fs)
    (live : (c.acctOrEmpty owner).lamports + (c.acctOrEmpty receipt).lamports ≠ 0) :
    (closeContract c pid receipt owner sg ix q).commit ⟨pid, cm, sg⟩ c owner =
      some { c.acctOrEmpty owner with
        lamports := (c.acctOrEmpty owner).lamports + (c.acctOrEmpty receipt).lamports } := by
  obtain ⟨fs, eq⟩ := ok
  obtain ⟨ne, _, wrO, _, _⟩ := close_layout cargs 0 fs eq
  change receipt ≠ owner at ne
  change metaIsWritable cm owner = true at wrO
  dsimp only [closeContract, Query.Close.model]
  rw [eq]
  change (Query.Close.contract receipt owner (c.acctOrEmpty receipt).lamports (.ok fs)).commit ⟨pid, cm, sg⟩ c owner = _
  have untouched : ∀ (ws : Contract.Words) (m : Pubkey → ChainAcct),
      (Contract.words receipt ws).apply m owner = m owner := by
    intro ws
    induction ws with
    | nil =>
      intro m
      rfl
    | cons _ _ ih =>
      intro m
      simp only [Contract.words, Contract.apply]
      rw [ih]
      simp only [ne.symm, ↓reduceIte]
  have live' : ((c.acctOrEmpty owner).lamports + (c.acctOrEmpty receipt).lamports == 0) = false :=
    beq_false_of_ne live
  simp only [Query.Close.contract, Contract.commit, Contract.apply, wrO, ↓reduceIte,
    ne.symm, untouched fs c.acctOrEmpty, live', Bool.false_eq_true]

theorem close_ledger {pda : Pubkey → Pubkey → Prop} {s : Scope} {next : Chain} {ok : Bool}
    (run : (closeContract c pid receipt owner sg ix q).Outcome pda s c ok next.accts)
    (token : s.program ≠ splTokenProgId) (initial : LedgerFunds c) : LedgerFunds next :=
  closeAction.ledger cargs 0 run token initial

theorem close_enabled (S : StrictInput.Prefix 2 c cm sg ix pid) :
    (closeContract c pid receipt owner sg ix q).Enabled (fun _ _ => False) ⟨pid, cm, sg⟩ c.acctOrEmpty ↔
      1 ≤ ix.size ∧ (c.acctOrEmpty owner).lamports.toNat + (c.acctOrEmpty receipt).lamports.toNat < 2 ^ 64 ∧
      receipt ≠ owner ∧ metaIsWritable cm receipt = true ∧ metaIsWritable cm owner = true ∧ owner ∈ sg ∧
      (c.acctOrEmpty receipt).owner = pid ∧ (c.acctOrEmpty receipt).data.size = InsReceipt.size.toNat ∧
      (recOf c receipt).magic = MAGIC_INS_RECPT ∧ (recOf c receipt).owner = owner ∧
      (recOf c receipt).shares = 0 := by
  refine (Query.Close.enabled closeAction close_layout (c := c) (ms := cm)
    (sg := sg) (ix := ix) (pid := pid) (closeIndex q) 0).trans ?_
  constructor
  · rintro ⟨fs, ok⟩
    obtain ⟨hLen, hLam, _, read, _, _, _⟩ := (Query.Close.eval_ok ..).mp ok
    svm_query_ok [closeAction, closeQuery] at read
    obtain ⟨ne, wrR, wrO, auth, own, sz, mag, mine, sh⟩ := read
    have recLen : (c.acctOrEmpty receipt).data.size = InsReceipt.size.toNat := by
      have lt64 : (c.acctOrEmpty receipt).data.size < 2 ^ 64 :=
        Nat.lt_of_le_of_lt (Nat.le_add_right _ _) (S.bounds.2.1 ⟨receipt, q.receipt⟩ List.mem_cons_self)
      change UInt64.ofNat (c.acctOrEmpty receipt).data.size = InsRecOff.size at sz
      have := congrArg UInt64.toNat sz
      have eq : (c.acctOrEmpty receipt).data.size = InsRecOff.size.toNat := by
        simpa [UInt64.toNat_ofNat', Nat.mod_eq_of_lt lt64] using this
      exact eq
    have ne' : receipt ≠ owner :=
      fun h => Bool.noConfusion ((congrArg (!·) (decide_eq_true h)).symm.trans ne)
    exact ⟨hLen, hLam, ne', wrR, wrO,
      of_decide_eq_true auth, of_decide_eq_true own, recLen, mag, of_decide_eq_true mine, sh⟩
  · rintro ⟨hLen, hLam, ne, wrR, wrO, auth, own, recLen, mag, mine, sh⟩
    refine ⟨closeWrites.words, (Query.Close.eval_ok ..).mpr ⟨hLen, hLam, (), ?_, (), rfl, rfl⟩⟩
    svm_query_ok [closeAction, closeQuery]
    have ne' : (!decide (receipt = owner)) = true := congrArg (!·) (decide_eq_false ne)
    refine ⟨ne', wrR, wrO,
      decide_eq_true auth, decide_eq_true own, ?_, mag, decide_eq_true mine, sh⟩
    change UInt64.ofNat (c.acctOrEmpty receipt).data.size = _
    rw [recLen]
    rfl

end CloseReceipt

end Percolator.Verify.PromiseInsBufDelayedExitFwd
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.PromiseInsBufDelayedExitFwd."
