import LeanSVM.Verify.TransactionStepFacts
import LeanSVM.Verify.ExactAccounts
import Percolator.Insurance.Audit.InsuranceForfeit
import Percolator.Insurance.Proofs.DepositRun
import Percolator.Insurance.Proofs.Records

/-!
# Percolator.Insurance.Proofs.ForfeitRun

Op 6 `Forfeit`: what a successful run of the declared handler saw and wrote.
-/
set_option autoImplicit false

namespace Percolator.Insurance.Proofs.ForfeitRun

open LeanSVM LeanSVM.Input LeanSVM.Verify LeanSVM.Verify.VerifiedHandler LeanSVM.Verify.HandlerContract
open LeanSVM.Verify.ConstructiveChainAuto
open scoped LeanSVM.Verify.Query
open Percolator Percolator.InsuranceModule Percolator.Insurance.Audit

variable {c c' : Chain} {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {pid : Pubkey}
  {x : Query.Inputs (Fin 4)} {a : ForfeitRead} {total : UInt64} {slot : UInt64}

theorem forfeitEntry_eq : forfeitEntry =
    CheckedDispatch.exactly 4 (forfeit.entry LeanSVM.getClockSlot PErr.aliasedAccounts) :=
  funext fun input => congrFun (congrArg (CheckedDispatch.exactly 4)
    (funext fun _ => DslEvent.verifiedBody_eq ..)) input

abbrev poolOf (x : Query.Inputs (Fin 4)) : InsPoolView := InsPoolView.readBytes (x.acct 0).data
abbrev receiptOf (x : Query.Inputs (Fin 4)) : InsReceiptView := InsReceiptView.readBytes (x.acct 1).data
abbrev marketOf (x : Query.Inputs (Fin 4)) : Market := Market.readBytes (x.acct 3).data

/-- The market is there, and it is the one that the pool was made for. -/
def Alive (x : Query.Inputs (Fin 4)) : Prop :=
  ((x.acct 3).owner = (poolOf x).core ∧ MktOff.size ≤ UInt64.ofNat (x.acct 3).data.size) ∧
    (marketOf x).magic = MAGIC_MARKET ∧ (marketOf x).marketId = (poolOf x).marketId

instance (x : Query.Inputs (Fin 4)) : Decidable (Alive x) := by
  unfold Alive
  infer_instance

/-- The money that `forfeitRead` returns. -/
def moneyOf (x : Query.Inputs (Fin 4)) : UInt64 :=
  if Alive x then (if (poolOf x).kind == 0 then
    InsuranceModule.satAdd64 (marketOf x).insurance (marketOf x).insFronted else (marketOf x).buffer) else 0

/-- Everything that `forfeitRead` checks, and what it returns. -/
structure ReadOk (x : Query.Inputs (Fin 4)) (a : ForfeitRead) : Prop where
  pool : (receiptOf x).pool = x.key 0
  owner : (receiptOf x).owner = x.key 2
  market : (poolOf x).market = x.key 3
  positive : 0 < (receiptOf x).shares
  held : (receiptOf x).shares ≤ (poolOf x).totalShares
  value : a = { shares := (receiptOf x).shares, total := (poolOf x).totalShares, money := moneyOf x }

theorem sat_eq (u v : UInt64) :
    InsuranceModule.satAdd64 u v = if u.toNat + v.toNat < 2 ^ 64 then u + v else 0xFFFFFFFFFFFFFFFF := by
  have small := v.toNat_lt
  have room : (0xFFFFFFFFFFFFFFFF - v).toNat = 2 ^ 64 - 1 - v.toNat := by
    rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by
      change _ ≤ 2 ^ 64 - 1
      omega))]
    rfl
  have big : u > 0xFFFFFFFFFFFFFFFF - v ↔ ¬ u.toNat + v.toNat < 2 ^ 64 := by
    rw [gt_iff_lt, UInt64.lt_iff_toNat_lt, room]
    omega
  unfold InsuranceModule.satAdd64
  by_cases fit : u.toNat + v.toNat < 2 ^ 64
  · rw [ite_eq_left fit, ite_eq_right (fun h => big.mp h fit)]
  · rw [ite_eq_right fit, ite_eq_left (big.mpr fit)]

/-- The money as the handler reads it. -/
abbrev moneyRead (x : Query.Inputs (Fin 4)) : Except UInt64 UInt64 :=
  if (decide ((x.acct 3).owner = (poolOf x).core) && decide (UInt64.ofNat (x.acct 3).data.size ≥ MktOff.size)) = true
  then
    if ((marketOf x).magic == MAGIC_MARKET && (marketOf x).marketId == (poolOf x).marketId) = true
    then
      if (poolOf x).kind = 0
      then .ok (if (marketOf x).insurance.toNat + (marketOf x).insFronted.toNat < 2 ^ 64
        then (marketOf x).insurance + (marketOf x).insFronted else 0xFFFFFFFFFFFFFFFF)
      else .ok (marketOf x).buffer
    else .ok 0
  else .ok 0

theorem money_eq (x : Query.Inputs (Fin 4)) : moneyRead x = .ok (moneyOf x) := by
  unfold moneyRead moneyOf Alive
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, ge_iff_le]
  by_cases there : (x.acct 3).owner = (poolOf x).core ∧ MktOff.size ≤ UInt64.ofNat (x.acct 3).data.size
  · by_cases same : (marketOf x).magic = MAGIC_MARKET ∧ (marketOf x).marketId = (poolOf x).marketId
    · have both := And.intro there same
      rw [ite_eq_left there, ite_eq_left same, ite_eq_left (c := (_ ∧ _) ∧ _ ∧ _) both]
      by_cases kind : (poolOf x).kind = 0
      · rw [ite_eq_left kind, ite_eq_left kind, sat_eq]
      · rw [ite_eq_right kind, ite_eq_right kind]
    · rw [ite_eq_left there, ite_eq_right same, ite_eq_right fun both => same both.2]
  · rw [ite_eq_right there, ite_eq_right fun both => there both.1]

theorem read_iff : forfeitRead.eval x = .ok a ↔ ReadOk x a := by
  svm_query_ok [forfeitRead, Query.branch, Rec.Pool.q.marketId, Rec.Pool.q.poolKind, Rec.Pool.q.totalShares,
    Rec.Receipt.q.shares, Core.Rec.Market.q.marketId, Core.Rec.Market.q.insurance, Core.Rec.Market.q.insFronted,
    Core.Rec.Market.q.buffer]
  constructor
  · rintro ⟨h1, h2, h3, h4, h5, cash, h6, rfl⟩
    refine ⟨of_decide_eq_true h1, of_decide_eq_true h2, (of_decide_eq_true h3).symm, h4, h5, ?_⟩
    cases (money_eq x).symm.trans (show moneyRead x = .ok cash from h6)
    rfl
  · rintro ⟨h1, h2, h3, h4, h5, rfl⟩
    refine ⟨decide_eq_true h1, decide_eq_true h2, decide_eq_true h3.symm, h4, h5, moneyOf x, money_eq x, rfl⟩

theorem plan_iff : (forfeitPlan a slot).eval = .ok total ↔ a.total ≠ 0 ∧
    a.shares.toNat * a.money.toNat / a.total.toNat = 0 ∧ total.toNat + a.shares.toNat = a.total.toNat := by
  svm_query_ok [forfeitPlan, Query.Scalar.mulDiv, Query.Scalar.sub]
  constructor
  · rintro ⟨worth, ⟨⟨some_, fit⟩, rfl⟩, zero, held, rfl⟩
    have zero := congrArg UInt64.toNat zero
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt fit] at zero
    have held := UInt64.le_iff_toNat_le.mp held
    refine ⟨some_, zero, ?_⟩
    rw [u64_sub_toNat_noWrap held]
    omega
  · rintro ⟨some_, zero, sum⟩
    have held : a.shares ≤ a.total := UInt64.le_iff_toNat_le.mpr (by omega)
    refine ⟨0, ⟨⟨some_, zero ▸ (by decide)⟩, ?_⟩, rfl, held, ?_⟩
    · rw [zero]
      rfl
    · refine UInt64.toNat_inj.mp ?_
      rw [u64_sub_toNat_noWrap (UInt64.le_iff_toNat_le.mp held)]
      omega

theorem forfeit_bounded : forfeit.toUpdateNEv.Bounded := by
  refine forfeit.bounded (by decide) ?_
  intro x long sat _
  simp only [forfeit, DslMultiWrite.VerifiedHandlerNEv.mk2, List.forall_mem_cons] at sat
  have hP := UInt64.le_iff_toNat_le.mp (sat.1.minSize (by decide))
  have hR := UInt64.le_iff_toNat_le.mp (sat.2.1.minSize (by decide))
  change forfeitRead.bounded x
  svm_query_bounds [forfeitRead]
  all_goals try
    first
      | refine Nat.le_trans ?_ hP
        decide
      | refine Nat.le_trans ?_ hR
        decide
  all_goals
    refine Nat.le_trans ?_ (UInt64.le_iff_toNat_le.mp (by assumption : MktOff.size ≤ _))
    decide

theorem forfeit_safe : forfeit.toUpdateNEv.Safe := by
  let specs (i : Fin 2) : AccountSpec (Fin 4) := match i with
    | 0 => { writable := true, owner := .program, minSize := InsPoolOff.size,
             tag := some (InsPoolOff.magic, MAGIC_INS_POOL), errTag := PErr.invalidMagic }
    | 1 => { writable := true, owner := .program, minSize := InsRecOff.size, exactSize := some InsRecOff.size,
             tag := some (InsRecOff.magic, MAGIC_INS_RECPT), errTag := PErr.invalidMagic }
  refine forfeit.safe (tSpecs := specs) ?_ ?_ ?_ ?_ ?_
  · intro i j other
    match i, j with
    | 0, 0 => exact absurd rfl other
    | 0, 1 => exact .inl (.head _)
    | 1, 0 => exact .inr (.head _)
    | 1, 1 => exact absurd rfl other
  · intro i
    match i with
    | 0 => exact .head _
    | 1 => exact .tail _ (.head _)
  · intro i
    match i with
    | 0 => rfl
    | 1 => rfl
  · intro i
    match i with
    | 0 => rfl
    | 1 => rfl
  · intro _ _ _ _ _ _ _ _ _ i
    match i with
    | 0 => exact Rec.Pool.set_fits _ _ (by decide)
    | 1 => exact Rec.Receipt.set_fits _ _ (by decide)

theorem did (bounds : AgaveTxBounds c ms sg ix) (ran : Ran forfeitEntry c ms sg ix pid c') :
    ms.length = 4 ∧ ∃ x a total, Saw x c ms sg ix pid ∧ (∀ p ∈ forfeit.specs, p.2.Sat x p.1) ∧
      ReadOk x a ∧ (forfeitPlan a c.slot).eval = .ok total ∧ x.key 0 ≠ x.key 1 ∧
      Wrote c c' pid [(x.key 0, (forfeit.fields 0 a c.slot total).words),
        (x.key 1, (forfeit.fields 1 a c.slot total).words)] := by
  obtain ⟨st, post, same, stack, now, run, after⟩ := ran
  rw [forfeitEntry_eq] at run
  obtain ⟨four, run⟩ := CheckedDispatch.exactly_ok bounds same run
  obtain ⟨x, a, total, saw, sat, read, plan, apart, wrote⟩ :=
    forfeit.did forfeit_safe forfeit_bounded bounds ⟨st, post, same, stack, now, run, after⟩
  exact ⟨four, x, a, total, saw, sat, read_iff.mp read, plan, apart 0 1 (by decide), wrote⟩

end Percolator.Insurance.Proofs.ForfeitRun
