import LeanSVM.Verify.TransactionHandlerPda
import LeanSVM.Verify.TransactionHandlerPdaWorks
import LeanSVM.Verify.HandlerMeetsPda
import LeanSVM.Verify.ExactAccounts
import LeanSVM.Verify.TypedRecordLemmas
import LeanSVM.Verify.DslAuto
import LeanSVM.Verify.LinkedCpiAuto
import Percolator.Oracles.Proofs.AdapterInit
import Percolator.Oracles.Audit.EwmaInit

/-! Op 0 of EwmaOracle: the promises of `Percolator.Oracles.Audit.EwmaInit`. -/

set_option autoImplicit false

namespace Percolator.Oracles.Proofs.EwmaInit

open LeanSVM LeanSVM.Input LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.VerifiedHandler
open LeanSVM.Verify.DslPubkeyQuery LeanSVM.Verify.DslPdaExt HandlerContract
open LeanSVM.Verify.ConstructiveChainAuto LeanSVM.Verify.TxForward
open Percolator Percolator.EwmaOracle Percolator.OracleAdapter
open Percolator.Oracle (nonZero)
open LeanSVM.Verify.FrameAuto
open Percolator.Oracles.Audit.EwmaInit
open Percolator.Oracles.Proofs.AdapterInit (bind_inv check_inv bind_run check_run nonZero_iff nodup_of)

svm_record_theorems Percolator.EwmaOracle.Rec.Oracle

/-- The accepted choices pass every check. -/
theorem plan_ok {a : InitArgs} {m : InitMkt} {d : UInt64} (h : (initPlan a m).eval = .ok d) :
    ((m.mark = 0 ∨ BPS_DEN ≤ m.mark) ∧ m.mark ≤ MAX_PRICE ∧ 2 ≤ m.maxMove ∧ m.maxMove ≤ BPS_DEN) ∧
    (m.mmBps ≤ m.imBps ∧ m.imBps ≤ BPS_DEN) ∧
    (a.band ≠ 0 ∧ a.band.toUInt64 * (BPS_DEN + m.mmBps) ≤ (m.imBps - m.mmBps) * BPS_DEN) ∧
    hasHandler a.feedKind = true ∧
    (1 ≤ a.maxAge ∧ a.maxAge ≤ 9000 ∧ a.maxConf ≤ BPS_DEN ∧ 1 ≤ a.horizon ∧
      a.horizon ≤ MAX_MARK_HORIZON_SLOTS ∧ a.maxDrift ≤ MAX_STALENESS) ∧
    1 ≤ d ∧
    (m.funding ≠ 0 ∧ 0 < m.tradeFee ∧ m.tradeFee ≤ BPS_DEN ∧
      d = (m.funding >>> 48) &&& 0xFFFF ∧ m.maxMove ≤ (m.funding >>> 32) &&& 0xFFFF ∧
      (m.funding >>> 32) &&& 0xFFFF ≤ MAX_FUND_8H_BPS ∧
      evBudgetOkU64 m.maxMove ((m.funding >>> 32) &&& 0xFFFF) d m.tradeFee a.horizon = true) := by
  unfold initPlan at h
  obtain ⟨_, h1, h⟩ := Scalar.eval_ok_bind.mp h
  obtain ⟨_, h2, h⟩ := Scalar.eval_ok_bind.mp h
  obtain ⟨_, h3, h⟩ := Scalar.eval_ok_bind.mp h
  obtain ⟨_, h4, h⟩ := Scalar.eval_ok_bind.mp h
  obtain ⟨_, h5, h⟩ := Scalar.eval_ok_bind.mp h
  obtain ⟨_, h6, h⟩ := Scalar.eval_ok_bind.mp h
  obtain ⟨_, h7, h⟩ := Scalar.eval_ok_bind.mp h
  have h1 := Scalar.eval_ok_require.mp h1
  have h2 := Scalar.eval_ok_require.mp h2
  have h3 := Scalar.eval_ok_require.mp h3
  have h4 := Scalar.eval_ok_require.mp h4
  have h5 := Scalar.eval_ok_require.mp h5
  have h6 := Scalar.eval_ok_require.mp h6
  have h7 := Scalar.eval_ok_require.mp h7
  have h := Scalar.eval_ok_pure.mp h
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq, bne_iff_ne,
    ge_iff_le, gt_iff_lt] at h1 h2 h3 h5 h6
  obtain ⟨⟨⟨r1, r2⟩, r3⟩, r4⟩ := h1
  obtain ⟨⟨⟨⟨⟨g1, g2⟩, g3⟩, g4⟩, g5⟩, g6⟩ := h5
  obtain ⟨⟨⟨⟨⟨f1, f2⟩, f3⟩, f4⟩, reach⟩, f5⟩ := h6
  refine ⟨⟨r1, r2, r3, r4⟩, h2, h3, h4, ⟨g1, g2, g3, g4, g5, g6⟩, ?_, ?_⟩
  · rw [← h]
    exact f4
  · rw [← h]
    exact ⟨f1, f2, f3, rfl, reach, f5, h7⟩

private theorem bps : BPS_DEN.toNat = 10000 := by decide

theorem handled (kind : UInt8) : hasHandler kind = true ↔ kind ≤ FEED_SWITCHBOARD := by
  revert kind
  decide

theorem band_iff {a : InitArgs} {m : InitMkt} (margins : m.mmBps ≤ m.imBps ∧ m.imBps ≤ BPS_DEN) :
    a.band.toUInt64 * (BPS_DEN + m.mmBps) ≤ (m.imBps - m.mmBps) * BPS_DEN ↔
      a.band.toNat * (10000 + m.mmBps.toNat) ≤ (m.imBps.toNat - m.mmBps.toNat) * 10000 := by
  obtain ⟨hm, hi⟩ := margins
  have i := UInt64.le_iff_toNat_le.mp hi
  have mm := UInt64.le_iff_toNat_le.mp hm
  rw [bps] at i
  have e : a.band.toUInt64.toNat = a.band.toNat := UInt16.toNat_toUInt64 _
  have small : a.band.toNat < 65536 := a.band.toNat_lt
  have sum : (BPS_DEN + m.mmBps).toNat = 10000 + m.mmBps.toNat := by
    rw [UInt64.toNat_add, bps]
    omega
  have left : a.band.toNat * (10000 + m.mmBps.toNat) < 2 ^ 64 :=
    Nat.lt_of_le_of_lt (Nat.mul_le_mul (Nat.le_of_lt small) (by omega : 10000 + m.mmBps.toNat ≤ 20000))
      (by decide)
  have right : (m.imBps.toNat - m.mmBps.toNat) * 10000 < 2 ^ 64 :=
    Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ (by omega : m.imBps.toNat - m.mmBps.toNat ≤ 10000)) (by decide)
  rw [UInt64.le_iff_toNat_le, UInt64.toNat_mul, UInt64.toNat_mul, UInt64.toNat_sub_of_le _ _ hm, sum, e, bps,
    Nat.mod_eq_of_lt left, Nat.mod_eq_of_lt right]

theorem low_half (x : UInt64) : (x &&& 0xFFFF).toNat < 65536 := by
  rw [UInt64.toNat_and]
  exact Nat.lt_of_le_of_lt Nat.and_le_right (by decide)

/-- The program's test of the fee does not overflow, so it is the one on the page. -/
theorem fee_iff {move fund decay fee horizon : UInt64} (moves : move ≤ BPS_DEN) (funds : fund ≤ MAX_FUND_8H_BPS)
    (decays : decay.toNat < 65536) (fees : fee ≤ BPS_DEN) (far : horizon ≤ MAX_MARK_HORIZON_SLOTS) :
    evBudgetOkU64 move fund decay fee horizon = true ↔
      2 * max fund.toNat move.toNat * decay.toNat * (horizon.toNat + 72000) ≤ fee.toNat * 72000 * horizon.toNat := by
  have hours : SLOTS_PER_8H.toNat = 72000 := by decide
  have most : MAX_FUND_8H_BPS.toNat ≤ 10000 := by decide
  have m := UInt64.le_iff_toNat_le.mp moves
  have f := UInt64.le_iff_toNat_le.mp funds
  have t := UInt64.le_iff_toNat_le.mp fees
  have h := UInt64.le_iff_toNat_le.mp far
  rw [bps] at m t
  rw [show MAX_MARK_HORIZON_SLOTS.toNat = 10000000 by decide] at h
  unfold evBudgetOkU64
  dsimp only
  rw [show (if fund > move then fund else move) = (if fund > move then fund else move) from rfl]
  have rate : (if fund > move then fund else move).toNat = max fund.toNat move.toNat := by
    split
    · rename_i g
      have := UInt64.lt_iff_toNat_lt.mp g
      omega
    · rename_i g
      have : ¬ move.toNat < fund.toNat := fun x => g (UInt64.lt_iff_toNat_lt.mpr x)
      omega
  generalize (if fund > move then fund else move) = r at rate
  rw [← rate]
  have small : r.toNat ≤ 10000 := by omega
  have p1 : 2 * r.toNat ≤ 20000 := by omega
  have p2 : 2 * r.toNat * decay.toNat ≤ 20000 * 65536 := Nat.mul_le_mul p1 (Nat.le_of_lt decays)
  have p3 : 2 * r.toNat * decay.toNat * (horizon.toNat + 72000) ≤ 20000 * 65536 * 10072000 :=
    Nat.mul_le_mul p2 (by omega)
  have q1 : fee.toNat * 72000 ≤ 10000 * 72000 := Nat.mul_le_mul_right _ t
  have q2 : fee.toNat * 72000 * horizon.toNat ≤ 10000 * 72000 * 10000000 := Nat.mul_le_mul q1 h
  rw [decide_eq_true_iff, UInt64.le_iff_toNat_le]
  simp only [UInt64.toNat_mul, UInt64.toNat_add, hours, show (2 : UInt64).toNat = 2 by decide]
  rw [Nat.mod_eq_of_lt (show 2 * r.toNat < 2 ^ 64 by omega),
    Nat.mod_eq_of_lt (show 2 * r.toNat * decay.toNat < 2 ^ 64 by omega),
    Nat.mod_eq_of_lt (show horizon.toNat + 72000 < 2 ^ 64 by omega),
    Nat.mod_eq_of_lt (show 2 * r.toNat * decay.toNat * (horizon.toNat + 72000) < 2 ^ 64 by omega),
    Nat.mod_eq_of_lt (show fee.toNat * 72000 < 2 ^ 64 by omega),
    Nat.mod_eq_of_lt (show fee.toNat * 72000 * horizon.toNat < 2 ^ 64 by omega)]

theorem accepted {a : InitArgs} {m : InitMkt} {d : UInt64} (h : (initPlan a m).eval = .ok d) :
    Accepted a m ∧ d = decayOf m := by
  obtain ⟨market, margins, ⟨some_, wide⟩, feed, ⟨young, old, conf, near, far, drift⟩, lasts,
    funded, paid, most, is, reach, fund, fee⟩ := plan_ok h
  subst is
  have paid_ := (fee_iff market.2.2.2 fund (low_half _) most far).mp fee
  rw [Nat.max_eq_left (UInt64.le_iff_toNat_le.mp reach)] at paid_
  exact ⟨{ market, feed := (handled _).mp feed, ages := ⟨young, old⟩, conf, horizon := ⟨near, far⟩
           drifting := drift, margins, band := ⟨some_, (band_iff margins).mp wide⟩, reach
           funding := ⟨funded, lasts, fund⟩, fee := ⟨paid, most, paid_⟩ }, rfl⟩

theorem planned {a : InitArgs} {m : InitMkt} (h : Accepted a m) : (initPlan a m).eval = .ok (decayOf m) := by
  have fee : evBudgetOkU64 m.maxMove (maxFundOf m) (decayOf m) m.tradeFee a.horizon = true := by
    refine (fee_iff h.market.2.2.2 h.funding.2.2 (low_half _) h.fee.2.1 h.horizon.2).mpr ?_
    rw [Nat.max_eq_left (UInt64.le_iff_toNat_le.mp h.reach)]
    exact h.fee.2.2
  have wide := (band_iff h.margins).mpr h.band.2
  unfold initPlan
  refine Scalar.eval_ok_bind.mpr ⟨(), Scalar.eval_ok_require.mpr ?_, ?_⟩
  · simpa [and_assoc] using h.market
  refine Scalar.eval_ok_bind.mpr ⟨(), Scalar.eval_ok_require.mpr ?_, ?_⟩
  · simpa using h.margins
  refine Scalar.eval_ok_bind.mpr ⟨(), Scalar.eval_ok_require.mpr ?_, ?_⟩
  · simpa using And.intro h.band.1 wide
  refine Scalar.eval_ok_bind.mpr ⟨(), Scalar.eval_ok_require.mpr ((handled _).mpr h.feed), ?_⟩
  refine Scalar.eval_ok_bind.mpr ⟨(), Scalar.eval_ok_require.mpr ?_, ?_⟩
  · simpa [and_assoc] using And.intro h.ages.1 (And.intro h.ages.2 (And.intro h.conf
      (And.intro h.horizon.1 (And.intro h.horizon.2 h.drifting))))
  refine Scalar.eval_ok_bind.mpr ⟨(), Scalar.eval_ok_require.mpr ?_, ?_⟩
  · have := And.intro h.funding.1 (And.intro h.fee.1 (And.intro h.fee.2.1
      (And.intro h.funding.2.1 (And.intro h.reach h.funding.2.2))))
    unfold decayOf maxFundOf at this
    simpa [and_assoc] using this
  refine Scalar.eval_ok_bind.mpr ⟨(), Scalar.eval_ok_require.mpr fee, ?_⟩
  exact Scalar.eval_ok_pure.mpr rfl

/-! ### The handler -/

variable {n : Nat} {oracle core mkt : Fin n} {read : Query (Fin n) 74 Setup}
  {signer : PdaSigner (Fin n)}

@[inline] def freshOracle {ι : Type} : AccountSpec ι :=
  { writable := true, signer := true, owner := .program, minSize := Rec.Oracle.size,
    exactSize := some Rec.Oracle.size, tag := some (0, 0) }

theorem safe : (initHandler oracle core mkt read signer).toUpdateN.Safe := by
  refine (initHandler oracle core mkt read signer).toVerifiedHandlerN.safe
    (tSpecs := fun _ => freshOracle)
    (fun i j ne => absurd (Subsingleton.elim (α := Fin 1) i j) ne) (fun _ => List.Mem.head _)
    (fun _ => rfl) (fun _ => rfl) (fun _ _ _ _ _ _ _ _ _ _ => ?_)
  intro f hf
  have inside : ∀ r : Percolator.EwmaOracle.Rec.Oracle, ((Percolator.EwmaOracle.Rec.Oracle.init r).words.all
      fun f => decide (f.1.toNat + 8 ≤ Percolator.EwmaOracle.Rec.Oracle.size.toNat)) = true := fun _ => rfl
  exact of_decide_eq_true (List.all_eq_true.mp (inside _) f hf)

theorem bounded (inside : ∀ x : Query.Inputs (Fin n), 74 ≤ x.ix.size →
      UInt64.ofNat (x.acct mkt).data.size = Percolator.Rec.Market.size → read.bounded x) :
    (initHandler oracle core mkt read signer).toUpdateN.Bounded := by
  refine (initHandler oracle core mkt read signer).toVerifiedHandlerN.bounded (fun p hp => ?_)
    (fun x long sat _ => ?_)
  · simp only [initHandler, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · exact ⟨trivial, show 0 + 4 ≤ Percolator.EwmaOracle.Rec.Oracle.size.toNat by decide⟩
    · exact ⟨trivial, show 0 + 4 ≤ Percolator.Rec.Market.size.toNat by decide⟩
  · have size : UInt64.ofNat (x.acct mkt).data.size = Percolator.Rec.Market.size :=
      (sat _ (List.Mem.tail _ (List.Mem.head _))).exactSize _ rfl
    exact inside x long size

/-! ### What the read checks and returns -/

variable {auth feed : Fin n}

/-- What the handler reads, from a call's accounts and data. -/
def mktOf (data : ByteArray) : InitMkt :=
  let m := Percolator.Rec.Market.readBytes data
  { mark := m.markPrice, maxMove := m.maxMoveBps, imBps := m.imBps, mmBps := m.mmBps,
    tradeFee := m.tradeFeeBps, funding := m.fundingCfg }

def expected (x : Query.Inputs (Fin n)) (core mkt feed : Fin n) : Setup :=
  { args := argsOf x.ix, mkt := mktOf (x.acct mkt).data,
    core := x.key core, market := x.key mkt,
    dex := byteArrayReadPubkey (x.acct mkt).data Percolator.Rec.Market.dexOff.toNat,
    marketId := byteArrayReadU64 (x.acct mkt).data Percolator.Rec.Market.marketIdOff.toNat, liveFeed := x.key feed,
    liveFeedOwner := (x.acct feed).owner, liveFeedId := byteArrayReadPubkey x.ix 42 }

structure Conds (x : Query.Inputs (Fin n)) (auth core mkt feed : Fin n) : Prop where
  length : UInt64.ofNat x.ix.size = 74
  feed : (x.acct feed).lamports ≠ 0
  core : x.key core ≠ x.pid
  active : (Percolator.Rec.Market.readBytes (x.acct mkt).data).status = STATUS_ACTIVE
  named : (Percolator.Rec.Market.readBytes (x.acct mkt).data).oracleAuth = x.key auth
  band : byteArrayReadU64 x.ix 2 ≤ BPS_DEN
  pinned : (argsOf x.ix).feedKind = FEED_PYTH_V2 → byteArrayReadPubkey x.ix 42 ≠ default

theorem setup_ok {x : Query.Inputs (Fin n)} {s : Setup}
    (h : (setup auth core mkt feed).eval x = .ok s) :
    Conds x auth core mkt feed ∧ s = expected x core mkt feed := by
  unfold setup at h
  obtain ⟨len, h1, h⟩ := bind_inv h; cases Except.ok.inj h1
  obtain ⟨_, h1, h⟩ := bind_inv h; have cLen := check_inv h1
  obtain ⟨l1, h1, h⟩ := bind_inv h; cases Except.ok.inj h1
  obtain ⟨_, h1, h⟩ := bind_inv h; have cFeed := check_inv h1
  obtain ⟨same, h1, h⟩ := bind_inv h; cases Except.ok.inj h1
  obtain ⟨_, h1, h⟩ := bind_inv h; have cCore := check_inv h1
  obtain ⟨st, h1, h⟩ := bind_inv h; cases Except.ok.inj h1
  obtain ⟨_, h1, h⟩ := bind_inv h; have cActive := check_inv h1
  obtain ⟨named, h1, h⟩ := bind_inv h; cases Except.ok.inj h1
  obtain ⟨_, h1, h⟩ := bind_inv h; have cNamed := check_inv h1
  obtain ⟨band, h1, h⟩ := bind_inv h; cases Except.ok.inj h1
  obtain ⟨_, h1, h⟩ := bind_inv h; have cBand := check_inv h1
  iterate 12
    obtain ⟨_, h1, h⟩ := bind_inv h; cases Except.ok.inj h1
  obtain ⟨_, h1, h⟩ := bind_inv h; have cPin := check_inv h1
  iterate 6
    obtain ⟨_, h1, h⟩ := bind_inv h; cases Except.ok.inj h1
  cases Except.ok.inj h
  refine ⟨?_, rfl⟩
  simp [Query.Key.get] at cCore cNamed
  have pin : (argsOf x.ix).feedKind = FEED_PYTH_V2 → byteArrayReadPubkey x.ix 42 ≠ default := by
    intro kind
    rcases Bool.or_eq_true_iff.mp cPin with other | yes
    · exact absurd kind (bne_iff_ne.mp other)
    · exact (nonZero_iff _).mp yes
  exact { length := by simpa using cLen, feed := by simpa using cFeed,
          core := of_decide_eq_false cCore, active := eq_of_beq cActive,
          named := of_decide_eq_true cNamed, band := by simpa using cBand, pinned := pin }

theorem setup_run {x : Query.Inputs (Fin n)} (c : Conds x auth core mkt feed) :
    (setup auth core mkt feed).eval x = .ok (expected x core mkt feed) := by
  unfold setup
  apply bind_run; rfl
  apply bind_run; exact check_run (beq_iff_eq.mpr c.length)
  apply bind_run; rfl
  apply bind_run; exact check_run (bne_iff_ne.mpr c.feed)
  apply bind_run; rfl
  apply bind_run; exact check_run (by exact congrArg (!·) (decide_eq_false c.core))
  apply bind_run; rfl
  apply bind_run; exact check_run (beq_iff_eq.mpr c.active)
  apply bind_run; rfl
  apply bind_run; exact check_run (by exact decide_eq_true c.named)
  apply bind_run; rfl
  apply bind_run; exact check_run (decide_eq_true c.band)
  have pin : ((argsOf x.ix).feedKind != FEED_PYTH_V2 || nonZero (byteArrayReadPubkey x.ix 42)) = true := by
    by_cases kind : (argsOf x.ix).feedKind = FEED_PYTH_V2
    · rw [(nonZero_iff _).mpr (c.pinned kind), Bool.or_true]
    · rw [bne_iff_ne.mpr kind, Bool.true_or]
  iterate 12 (apply bind_run; rfl)
  apply bind_run; exact check_run pin
  iterate 6 (apply bind_run; rfl)
  exact rfl

theorem setup_bounded (x : Query.Inputs (Fin n)) (long : 74 ≤ x.ix.size)
    (size : UInt64.ofNat (x.acct mkt).data.size = Percolator.Rec.Market.size) :
    (setup auth core mkt feed).bounded x := by
  unfold setup Percolator.Oracle.readDex
  repeat' first
    | exact trivial
    | apply And.intro
    | intro _ _
  all_goals first
    | exact Nat.le_trans (show _ ≤ 74 by decide) long
    | (show (_ : Nat) ≤ (UInt64.ofNat (x.acct mkt).data.size).toNat
       rw [size]
       decide)

/-! ### How the program reaches the two handlers -/

/-- Closes `verifiedBody compiled h = spec` with `verifiedBody_eq`, and leaves the check to the kernel. `exact` would
first have the elaborator compare the unrolled handler with itself, which takes minutes. -/
local elab "kernel_verified_body_eq" : tactic => do
  let goal ← Lean.Elab.Tactic.getMainGoal
  let some (_, body, _) := (← goal.getType').eq? | Lean.throwError "not an equation"
  unless body.isAppOfArity ``DslEvent.verifiedBody 4 do Lean.throwError "not a verifiedBody"
  goal.assign (Lean.mkAppN (Lean.mkConst ``DslEvent.verifiedBody_eq) body.getAppArgs)
  Lean.Elab.Tactic.replaceMainGoal []

theorem init_eq : initOracle = CheckedDispatch.exactly 5 (Handler.entryPda authority init) := by
  funext input
  unfold initOracle
  refine congrArg (fun e => CheckedDispatch.exactly 5 e Err.invalidArgument input) ?_
  funext i
  kernel_verified_body_eq

theorem dispatch_eq : Percolator.EwmaOracle.dispatch = CheckedDispatch.dispatchRows
    [(0, initOracle), (1, Percolator.EwmaOracle.handleCrank)] PErr.invalidInstruction :=
  funext fun _ => DslEvent.verifiedBody_eq _ _

theorem routed : Attempt.Routes Percolator.EwmaOracle.dispatch 0 initOracle := by
  intro c ms sg ix pid st bounds same nonEmpty op
  let b := CommitCoverage.fullBundle (progId := pid) bounds
  have valid : ValidSerializedInput st ACC_MEM_LO (txAccSpecs c ms sg) (UInt64.ofNat ix.size) :=
    LinkedCpiAuto.validSerializedInput_of_mem_eq (s0 := serializeTx c ms sg ix pid) same (bounds.valid_input pid)
  have long : UInt64.ofNat ix.size ≥ 1 := UInt64.le_iff_toNat_le.mpr (by
    rw [show (UInt64.ofNat ix.size).toNat = ix.size from b.ixSlice_len_toNat]
    exact nonEmpty)
  have byte : st.readU8 (afterAccsPtr ACC_MEM_LO (txAccSpecs c ms sg) + 8 + 0) = 0 := by
    have h : b.sPre.readU8 ((TxBuilderAuto.ixSlice b).ptr + 0) = byteArrayRead ix 0 :=
      TxBuilderAuto.readIxByte b 0 nonEmpty
    rw [op] at h
    exact (congrFun same _).trans h
  rw [dispatch_eq]
  unfold CheckedDispatch.dispatchRows
  rw [CheckedDispatch.bind_ok valid.parseIxOnly_valid]
  dsimp only
  simp only [SolanaM.require, decide_eq_true long, ↓reduceIte, Bind.bind, SolanaM.bind, SolanaM.pure, loadU8,
    rawLoadU8]
  rw [byte]
  rfl

/-! ### What a successful Init checked and wrote -/

theorem size_of_exact (d : Init) (i : Nat) (listed : i < d.metas.length) {w : UInt64}
    (exact_ : UInt64.ofNat (d.c.acctOrEmpty (d.metas[i]).key).data.size = w) :
    (d.c.acctOrEmpty (d.metas[i]).key).data.size = w.toNat := by
  have small : (d.c.acctOrEmpty (d.metas[i]).key).data.size < 2 ^ 64 := by
    have bound := d.fits.2.1 (d.metas[i]) (List.getElem_mem _)
    change (d.c.acctOrEmpty (d.metas[i]).key).data.size < _
    omega
  rw [← exact_, UInt64.toNat_ofNat', Nat.mod_eq_of_lt small]

theorem canonical_of {m : Nat} (d : Init) (check : PdaCheck (Fin m)) (x : Query.Inputs (Fin m))
    (flat : check.flatBytes x = seeds d.oracle.key) (prog : check.prog.get x = d.pid)
    (acct : x.key check.account = d.authority.key) (address : check.matchesPda x = true) :
    CanonicalBump (seeds d.oracle.key) d.pid d.authority.key (check.bump x) := by
  have found := (check.matchesPda_iff x).mp address
  unfold PdaSeeds.canonical at found
  rw [flat, prog, acct] at found
  exact found

/-- One of the two handlers succeeded: what follows. -/
theorem of_handler {m : Nat} (d : Init) (check : PdaGate (Fin m))
    (h : PdaSigner (Fin m) → UInt64 → Handler 1 (Fin m) 74 Setup UInt64)
    {dupErr : UInt64} {owned : check.seeds.prog = .program}
    (safe : ∀ signer, (h signer d.c.slot).toUpdateN.Safe)
    (bound : ∀ signer, (h signer d.c.slot).toUpdateN.Bounded)
    (quiet : ∀ signer v new p, (h signer d.c.slot).after v d.c.slot new p = Pure.pure ())
    (ran : RanCalling (CheckedDispatch.exactly m (Handler.entryPda check h dupErr owned))
      d.c d.metas d.sg d.ix d.pid d.committed d.calls)
    (fits : m < 2 ^ 64) :
    ∃ count : d.metas.length = m,
      let x := trailingInputs d.c d.metas d.sg d.ix d.pid (prefixIndex m (Nat.le_of_eq count.symm)) m
      let g := h (check.signer x) d.c.slot
      ∃ s decay, Saw x d.c d.metas d.sg d.ix d.pid ∧ check.matchesPda x = true ∧ (∀ p ∈ g.specs, p.2.Sat x p.1) ∧
        g.read.eval x = .ok s ∧ (g.compute s d.c.slot).eval = .ok decay ∧ d.Distinct ∧ d.calls = [] ∧
        Wrote d.c d.committed d.pid
          (List.ofFn fun i => (x.key (g.targets i), (g.fields i s d.c.slot decay).words)) := by
  obtain ⟨count, ran⟩ := RanCalling.exactly d.fits ran fits
  obtain ⟨_, v, _, b, _, _, _, _, _, read', _, _, slots, _⟩ := Handler.ran_pda h safe bound d.fits ran fits
  obtain ⟨_, s, decay, saw, address, sat, read, computed, _, noCalls, wrote⟩ :=
    Handler.ran_pda_no_call h safe bound quiet d.fits ran fits
  refine ⟨count, s, decay, saw, address, sat, read, computed, ?_, noCalls, wrote⟩
  refine nodup_of d.metas count fun i j ne same => ne ?_
  have ni := (slots i).1
  have nj := (slots j).1
  exact Fin.ext (txAccSpecs_nonDup_unique d.c d.metas d.sg (prefixIndex m (Nat.le_of_eq count.symm) i).isLt
    (prefixIndex m (Nat.le_of_eq count.symm) j).isLt (b.hNonDup _ ni) (b.hNonDup _ nj) same)

/-- What the two account specs say. -/
structure Accounts {n : Nat} (x : Query.Inputs (Fin n)) (oracle core mkt : Fin n) : Prop where
  signed : x.signer oracle = true
  writable : x.writable oracle = true
  owned : (x.acct oracle).owner = x.pid
  live : (x.acct oracle).lamports ≠ 0
  size : UInt64.ofNat (x.acct oracle).data.size = Percolator.EwmaOracle.Rec.Oracle.size
  tag : byteArrayReadU32 (x.acct oracle).data 0 = 0
  marketOwner : (x.acct mkt).owner = x.key core
  marketLive : (x.acct mkt).lamports ≠ 0
  marketSize : UInt64.ofNat (x.acct mkt).data.size = Percolator.Rec.Market.size
  marketTag : byteArrayReadU32 (x.acct mkt).data 0 = MAGIC_MARKET

theorem accounts_of {n : Nat} {x : Query.Inputs (Fin n)} {oracle core mkt : Fin n}
    {read : Query (Fin n) 74 Setup} {signer : PdaSigner (Fin n)}
    (sat : ∀ p ∈ (initHandler oracle core mkt read signer).specs, p.2.Sat x p.1) :
    Accounts x oracle core mkt := by
  have a : (freshOracle (ι := Fin n)).Sat x oracle := sat _ (List.Mem.head _)
  have m := sat _ (List.Mem.tail _ (List.Mem.head _))
  have live : (x.acct oracle).lamports ≠ 0 := a.lamports (by rfl)
  have marketLive : (x.acct mkt).lamports ≠ 0 := m.lamports (by rfl)
  exact ⟨a.signer rfl, a.writable rfl, a.owner, live,
    (a.exactSize Rec.Oracle.size rfl).trans (by decide), a.tag 0 0 rfl, m.owner, marketLive,
    m.exactSize Percolator.Rec.Market.size rfl, m.tag 0 Percolator.Rec.Market.marker rfl⟩

theorem initBounded {slot : UInt64} (signer : PdaSigner (Fin 5)) : (init signer slot).toUpdateN.Bounded :=
  bounded fun x long size => setup_bounded x long size

theorem initSafe {slot : UInt64} (signer : PdaSigner (Fin 5)) : (init signer slot).toUpdateN.Safe :=
  safe

/-- A successful Init ran the handler. -/
theorem chosen (d : Init) (ok : d.ok) :
    RanCalling initOracle d.c d.metas d.sg d.ix d.pid d.committed d.calls := by
  obtain ⟨st, post, same, stack, now, time, none_, caller, privileges, lens, rent, policy, unlinked, done,
    after, recorded⟩ := d.ran_routed routed ok
  exact ⟨st, post, same, stack, now, time, none_, caller, privileges, lens, rent, policy, unlinked, done, after,
    recorded⟩

/-- Everything a successful Init established. -/
structure Ran (d : Init) (s : Setup) (bump : UInt8) : Prop where
  allowed : d.Allowed
  canonical : CanonicalBump (seeds d.oracle.key) d.pid d.authority.key bump
  record : newOracle s bump d.c.slot (decayOf d.mkt) = d.record bump
  wrote : Wrote d.c d.committed d.pid
    [(d.oracle.key, (Percolator.EwmaOracle.Rec.Oracle.init (newOracle s bump d.c.slot (decayOf d.mkt))).words)]
  calls : d.calls = []

theorem expected_record (d : Init) (bump : UInt8) {n : Nat}
    (x : Query.Inputs (Fin n)) (core mkt feed : Fin n) (data : x.ix = d.ix)
    (hcore : x.key core = d.core.key) (hmkt : x.key mkt = d.market.key)
    (market : (x.acct mkt).data = (d.c.acctOrEmpty d.market.key).data)
    (before : d.market.before = Percolator.Rec.Market.readBytes (d.c.acctOrEmpty d.market.key).data)
    (hfeed : x.key feed = d.feed.key) (howner : (x.acct feed).owner = d.feed.old.owner) :
    newOracle (expected x core mkt feed) bump d.c.slot (decayOf d.mkt) = d.record bump ∧
      (expected x core mkt feed).args = d.args ∧ (expected x core mkt feed).mkt = d.mkt := by
  have args : (expected x core mkt feed).args = d.args := by
    change argsOf x.ix = argsOf d.ix
    rw [data]
  have mkts : (expected x core mkt feed).mkt = d.mkt := by
    change mktOf (x.acct mkt).data = d.mkt
    unfold Init.mkt
    rw [market, before]
    rfl
  refine ⟨?_, args, mkts⟩
  unfold newOracle Init.record
  simp only [args, mkts]
  simp only [expected, data, hcore, hmkt, hfeed, howner, Init.feedId, market, before]
  rfl

/-- The handler, given what it checked. -/
theorem allowed_of (d : Init) {n : Nat} (x : Query.Inputs (Fin n)) (auth core mkt feed : Fin n)
    (data : x.ix = d.ix) (checked : Conds x auth core mkt feed) (count : d.metas.length = 5)
    (distinct : d.Distinct) (choices : Accepted d.args d.mkt)
    (signed : d.oracle.signed ∧ d.oracle.writable)
    (fresh : IsRecord d.oracle.old d.pid Percolator.EwmaOracle.Rec.Oracle.size 0)
    (market : IsRecord d.market.old d.core.key Percolator.Rec.Market.size Percolator.MAGIC_MARKET)
    (authority : AtCanonical (seeds d.oracle.key) d.pid d.authority.key)
    (hcore : x.key core = d.core.key) (pid : x.pid = d.pid) (hauth : x.key auth = d.authority.key)
    (mdata : (x.acct mkt).data = (d.c.acctOrEmpty d.market.key).data)
    (before : d.market.before = Percolator.Rec.Market.readBytes (d.c.acctOrEmpty d.market.key).data)
    (feedLive : (x.acct feed).lamports = d.feed.old.lamports) : d.Allowed := by
  have len : d.ix.size = 74 := by
    have h := congrArg UInt64.toNat checked.length
    rw [data] at h
    exact (CommitCoverage.fullBundle (progId := d.pid) d.fits).ixSlice_len_toNat.symm.trans h
  refine
    { accounts := ⟨count, distinct⟩, length := len, band := data ▸ checked.band,
      choices, signed, fresh, authority, market,
      core := fun e => checked.core ((hcore.trans e).trans pid.symm), active := ?_, named := ?_,
      pinned := by have h := checked.pinned; rw [data] at h; exact h,
      feeds := feedLive ▸ checked.feed }
  · rw [before]
    exact (congrArg (fun b => (Percolator.Rec.Market.readBytes b).status) mdata).symm.trans checked.active
  · rw [before]
    exact (congrArg (fun b => (Percolator.Rec.Market.readBytes b).oracleAuth) mdata).symm.trans
      (checked.named.trans hauth)

theorem ran (d : Init) (ok : d.ok) : ∃ s bump, Ran d s bump := by
  have run := chosen d ok
  rw [init_eq] at run
  obtain ⟨count, s, decay, saw, address, sat, read, computed, distinct, calls, wrote⟩ :=
    of_handler d authority.gate init initSafe initBounded (fun _ _ _ _ => rfl) run (by decide)
  obtain ⟨checked, rfl⟩ := setup_ok read
  have acc := accounts_of sat
  have found := canonical_of d authority _ (by
    simp only [PdaSeeds.flatBytes, PdaSeedItem.bytes, authority, Query.Key.get, List.append_nil, seeds]
    rfl) saw.program rfl address
  obtain ⟨record, args, mkts⟩ := expected_record d
    (authority.bump (trailingInputs d.c d.metas d.sg d.ix d.pid (prefixIndex 5 (Nat.le_of_eq count.symm)) 5))
    (trailingInputs d.c d.metas d.sg d.ix d.pid (prefixIndex 5 (Nat.le_of_eq count.symm)) 5) 2 3 4
    saw.data rfl rfl rfl rfl rfl rfl
  obtain ⟨choices, rfl⟩ : Accepted d.args d.mkt ∧ decay = decayOf d.mkt := by
    refine accepted ?_
    rw [← args, ← mkts]
    exact computed
  refine ⟨_, _, ?_, found, record, wrote, calls⟩
  refine allowed_of d _ 1 2 3 4 saw.data checked count distinct choices ⟨?_, ?_⟩ ?_ ?_ ⟨_, found⟩ rfl
    saw.program rfl rfl rfl rfl
  · change d.oracle.key ∈ d.sg
    exact of_decide_eq_true ((saw.signer 0).symm.trans acc.signed)
  · exact (saw.writable 0).symm.trans acc.writable
  · exact ⟨acc.live, acc.owned.trans saw.program, size_of_exact d 0 (by omega) acc.size, acc.tag⟩
  · exact ⟨acc.marketLive, acc.marketOwner, size_of_exact d 3 (by omega) acc.marketSize, acc.marketTag⟩

/-! ### Init leaves every oracle alone -/

/-- A successful Init writes only an account whose marker was 0. -/
theorem keeps_marked {c c' : Chain} {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {pid : Pubkey}
    {calls : List CpiCall} (bounds : AgaveTxBounds c ms sg ix)
    (ran : RanCalling initOracle c ms sg ix pid c' calls) {k : Pubkey} {a : ChainAcct}
    (get : c.accts k = some a) (marked : byteArrayReadU32 a.data 0 ≠ 0) : c'.accts k = some a := by
  have kept : ∀ {m : Nat} (check : PdaGate (Fin m))
      (h : PdaSigner (Fin m) → UInt64 → Handler 1 (Fin m) 74 Setup UInt64)
      {dupErr : UInt64} {owned : check.seeds.prog = .program}
      (_ : ∀ signer, (h signer c.slot).toUpdateN.Safe) (_ : ∀ signer, (h signer c.slot).toUpdateN.Bounded)
      (_ : ∀ signer v new p, (h signer c.slot).after v c.slot new p = Pure.pure ())
      (oracle : Fin m)
      (_ : ∀ signer i, (h signer c.slot).targets i = oracle)
      (_ : ∀ signer x, (∀ p ∈ (h signer c.slot).specs, p.2.Sat x p.1) → byteArrayReadU32 (x.acct oracle).data 0 = 0)
      (_ : RanCalling (CheckedDispatch.exactly m (Handler.entryPda check h dupErr owned)) c ms sg ix pid c' calls)
      (_ : m < 2 ^ 64), c'.accts k = some a := by
    intro m check h dupErr owned safe bound quiet oracle target fresh run fits
    obtain ⟨count, run⟩ := RanCalling.exactly bounds run fits
    obtain ⟨_, s, decay, saw, _, sat, _, _, _, _, wrote⟩ :=
      Handler.ran_pda_no_call h safe bound quiet bounds run fits
    refine wrote.kept k a get fun member => ?_
    simp only [List.map_ofFn, List.mem_ofFn, Function.comp] at member
    obtain ⟨i, is⟩ := member
    rw [target] at is
    refine marked ?_
    have h0 := fresh _ _ sat
    rw [saw.acct oracle, is] at h0
    unfold Chain.acctOrEmpty at h0
    rwa [get] at h0
  rw [init_eq] at ran
  exact kept authority.gate init initSafe initBounded (fun _ _ _ _ => rfl) 0 (fun _ _ => rfl)
    (fun _ _ sat => (accounts_of sat).tag) ran (by decide)

/-! ### The promises -/

theorem onlyIf : ∀ d : Init, d.ok → d.Allowed := fun d ok =>
  have ⟨_, _, r⟩ := ran d ok
  r.allowed

theorem effect : Effect := by
  intro d ok
  obtain ⟨s, bump, r⟩ := ran d ok
  have fresh := r.allowed.fresh
  obtain ⟨found, has⟩ : ∃ found, d.c.accts d.oracle.key = some found := by
    cases h : d.c.accts d.oracle.key with
    | some found => exact ⟨found, rfl⟩
    | none =>
      have live : (d.c.acctOrEmpty d.oracle.key).lamports ≠ 0 := fresh.1
      simp only [Chain.acctOrEmpty, h] at live
      exact absurd rfl live
  have old : d.oracle.old = found := by
    change d.c.acctOrEmpty d.oracle.key = found
    simp [Chain.acctOrEmpty, has]
  rw [old] at fresh
  have new := r.wrote.written _ (List.mem_singleton.mpr rfl) found has
  have committed : d.oracle.committed =
      { found with data := afterWrites found (Percolator.EwmaOracle.Rec.Oracle.init (newOracle s bump d.c.slot
          (decayOf d.mkt))).words } := by
    change d.committed.acctOrEmpty d.oracle.key = _
    simp only [Chain.acctOrEmpty, new]
  have now : d.oracle.new = d.oracle.committed := by
    change d.after.acctOrEmpty d.oracle.key = d.committed.acctOrEmpty d.oracle.key
    have run : d.after = LeanSVM.Verify.removeEmptied d.c d.committed := by
      obtain ⟨post, run, accepted⟩ := ok
      unfold Attempt.after
      rw [Attempt.result_of_run _ run accepted]
    have live : found.lamports ≠ 0 := fresh.1
    have was : d.c.acctOrEmpty d.oracle.key = found := old
    rw [run]
    simp only [Chain.acctOrEmpty, LeanSVM.Verify.removeEmptied, new, has, live, false_and, ↓reduceIte]
  have fit : Percolator.EwmaOracle.Rec.Oracle.size.toNat ≤ found.data.size := by
    rw [show found.data.size = Percolator.EwmaOracle.Rec.Oracle.size.toNat from fresh.2.2.1]
    exact Nat.le_refl _
  refine ⟨⟨bump, r.canonical, ?_⟩, ?_, ?_, fun k out => r.wrote.others k (by simpa using out),
      r.calls⟩
  · change Percolator.EwmaOracle.Rec.Oracle.readBytes d.oracle.new.data = d.record bump
    rw [now, committed, ← r.record, TypedRecord.afterWrites_eq]
    exact Percolator.EwmaOracle.Rec.Oracle.readBytes_init _ _ fit
  · rw [now, committed, TypedRecord.afterWrites_eq]
    exact Percolator.EwmaOracle.Rec.Oracle.init_marker _ _ fit
  · refine ⟨by rw [old]; exact fresh.1, ?_, ?_⟩
    · rw [now, committed, old]
    · rw [now, committed, old, TypedRecord.afterWrites_eq]
      exact DslLifecycle.applyWordsBytes_size _ _

/-! ### An allowed Init succeeds -/

theorem works_of {m : Nat} (d : Init) (check : PdaGate (Fin m))
    (h : PdaSigner (Fin m) → UInt64 → Handler 1 (Fin m) 74 Setup UInt64) {dupErr : UInt64}
    {owned : check.seeds.prog = .program}
    (safe : ∀ signer, (h signer d.c.slot).toUpdateN.Safe)
    (bound : ∀ signer, (h signer d.c.slot).toUpdateN.Bounded)
    (quiet : ∀ signer v new p, (h signer d.c.slot).after v d.c.slot new p = Pure.pure ())
    (start : Percolator.EwmaOracle.dispatch ACC_MEM_LO d.start =
      CheckedDispatch.exactly m (Handler.entryPda check h dupErr owned) Err.invalidArgument ACC_MEM_LO d.start)
    (count : d.metas.length = m) (distinct : d.Distinct) (long : 74 ≤ d.ix.size) (fits : m < 2 ^ 64) :
    let x := trailingInputs d.c d.metas d.sg d.ix d.pid (prefixIndex m (Nat.le_of_eq count.symm)) m
    let g := h (check.signer x) d.c.slot
    ∀ {v : Setup} {decay : UInt64}, check.bounded x → check.matchesPda x = true → (∀ p ∈ g.specs, p.2.Sat x p.1) →
      (∀ p ∈ g.distinct, x.key p.1 ≠ x.key p.2) → g.read.eval x = .ok v →
      (g.compute v d.c.slot).eval = .ok decay → d.ok := by
  intro x g v decay bounded pda sat apart read computed
  have prefixUnique : ((d.metas.take m).map TxAccMeta.key).Nodup := by
    rw [List.take_of_length_le (Nat.le_of_eq count)]
    exact distinct
  let dep : Deployment :=
    { progId := d.pid, entrypoint := Handler.entryPda check h dupErr owned, isOffCurve := fun _ => False,
      isProgPda := fun _ => False, userSigns := fun _ => True, pdaSigns := fun _ => True }
  obtain ⟨_, _, _, post, run, -, -, accepted⟩ :=
      Handler.works_pda_no_call h (dupErr := dupErr) (owned := owned) safe bound quiet dep
    (ms := d.metas) (sg := d.sg) (ix := d.ix) (cpi := d.cpi) (linked := d.linked) (returns := d.returns) d.policy
    d.unlinked rfl (fun _ _ => Or.inl ⟨trivial, fun f => f⟩) d.fits (Nat.le_of_eq count.symm) prefixUnique long
    bounded pda sat apart read computed
  refine ⟨post, ?_, accepted⟩
  rw [start, CheckedDispatch.exactly_run (st := d.start) d.fits rfl fits, ite_eq_right (by omega),
    ite_eq_right (by omega)]
  exact run

theorem start_eq (d : Init) : Percolator.EwmaOracle.dispatch ACC_MEM_LO d.start = initOracle ACC_MEM_LO d.start :=
  routed _ _ _ _ _ d.start d.fits rfl d.opcode.1 d.opcode.2

theorem works : ∀ d : Init, d.Allowed → d.ok := by
  intro d a
  have count := a.accounts.1
  have long' : 74 ≤ d.ix.size := by rw [a.length]; exact Nat.le_refl _
  have size : UInt64.ofNat d.ix.size = 74 := by rw [a.length]; rfl
  have h0 : 0 < d.metas.length := by omega
  have h3 : 3 < d.metas.length := by omega
  have h4 : 4 < d.metas.length := by omega
  have fresh : IsRecord (d.c.acctOrEmpty (d.metas[0]).key) d.pid Percolator.EwmaOracle.Rec.Oracle.size 0 := a.fresh
  have market : IsRecord (d.c.acctOrEmpty (d.metas[3]).key) d.core.key Percolator.Rec.Market.size
      Percolator.MAGIC_MARKET := a.market
  have before : d.market.before =
      Percolator.Rec.Market.readBytes (d.c.acctOrEmpty (d.metas[3]).key).data := rfl
  have named := a.named
  rw [before] at named
  have active := a.active
  rw [before] at active
  have feed : (d.c.acctOrEmpty (d.metas[4]).key).lamports ≠ 0 := a.feeds
  have signed := a.signed
  obtain ⟨bump, found⟩ := a.authority
  have planned := planned a.choices
  have start := start_eq d
  rw [init_eq] at start
  have s := Saw.of_inputs (c := d.c) (ms := d.metas) (sg := d.sg) (ix := d.ix) (pid := d.pid)
    (show 5 ≤ d.metas.length by omega)
  have conds : Conds (trailingInputs d.c d.metas d.sg d.ix d.pid (prefixIndex 5 (Nat.le_of_eq count.symm)) 5)
      1 2 3 4 :=
    { length := (congrArg (fun y : ByteArray => UInt64.ofNat y.size) s.data).trans size, feed,
      core := fun e => a.core (e.trans s.program), active, named,
      band := (congrArg (fun y => byteArrayReadU64 y 2) s.data).symm ▸ a.band,
      pinned := s.data ▸ a.pinned }
  have read := setup_run conds
  obtain ⟨_, args, mkts⟩ := expected_record d bump
    (trailingInputs d.c d.metas d.sg d.ix d.pid (prefixIndex 5 (Nat.le_of_eq count.symm)) 5) 2 3 4
    s.data rfl rfl rfl rfl rfl rfl
  refine works_of d authority.gate init initSafe initBounded (fun _ _ _ _ => rfl) start count
      a.accounts.2 long'
    (by decide) (decay := decayOf d.mkt) ⟨trivial, trivial, trivial, trivial⟩ ?_ ?_ (fun _ h => nomatch h) read
    (by
      change (initPlan _ _).eval = .ok (decayOf d.mkt)
      rw [args, mkts]
      exact planned)
  · refine (authority.matchesPda_iff _).mpr ?_
    have same : authority.canonical
        (trailingInputs d.c d.metas d.sg d.ix d.pid (prefixIndex 5 (Nat.le_of_eq count.symm)) 5) =
        some (pubkeyToBytes d.authority.key, bump) := by
      unfold PdaSeeds.canonical
      rw [show authority.flatBytes _ = seeds d.oracle.key by
          simp only [PdaSeeds.flatBytes, PdaSeedItem.bytes, authority, Query.Key.get, List.append_nil, seeds]
          rfl]
      exact found
    have eq : authority.bump
        (trailingInputs d.c d.metas d.sg d.ix d.pid (prefixIndex 5 (Nat.le_of_eq count.symm)) 5) = bump := by
      unfold PdaCheck.bump
      rw [same]
      rfl
    rw [eq]
    exact same
  · have full : UInt64.ofNat (d.c.acctOrEmpty (d.metas[0]).key).data.size = Rec.Oracle.size := by
      rw [fresh.2.2.1]; decide
    have mfull : UInt64.ofNat (d.c.acctOrEmpty (d.metas[3]).key).data.size = Percolator.Rec.Market.size := by
      rw [market.2.2.1]; decide
    refine List.forall_mem_cons.2 ⟨
      { writable := fun _ => (s.writable 0).trans signed.2
        signer := fun _ => (s.signer 0).trans (decide_eq_true signed.1)
        owner := fresh.2.1.trans s.program.symm
        magic := fun _ _ h => (nomatch h)
        tag := fun _ _ h => by
          cases h
          exact fresh.2.2.2
        lamports := fun _ => fresh.1
        minSize := fun _ => by
          change Rec.Oracle.size ≤ UInt64.ofNat (d.c.acctOrEmpty (d.metas[0]).key).data.size
          rw [full]
          exact UInt64.le_refl _
        exactSize := fun _ h => by
          cases h
          exact full },
      List.forall_mem_cons.2 ⟨
      { writable := fun h => (nomatch h), signer := fun h => (nomatch h), magic := fun _ _ h => (nomatch h)
        owner := market.2.1
        tag := fun _ _ h => by
          cases h
          exact market.2.2.2
        lamports := fun _ => market.1
        minSize := fun _ => by
          change Percolator.Rec.Market.size ≤ UInt64.ofNat (d.c.acctOrEmpty (d.metas[3]).key).data.size
          rw [mfull]
          exact UInt64.le_refl _
        exactSize := fun _ h => by
          cases h
          exact mfull },
      fun _ h => (nomatch h)⟩⟩

theorem whoCan : WhoCan := fun d => ⟨onlyIf d, works d⟩

theorem promises : Promises := ⟨whoCan, effect⟩

#print axioms promises

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Oracles.Proofs.EwmaInit."

end Percolator.Oracles.Proofs.EwmaInit
