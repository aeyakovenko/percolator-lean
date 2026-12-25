import Percolator.Incentives.Proofs.OpenPool
import Percolator.Incentives.Proofs.Shared

/-!
# Percolator.Incentives.Proofs.OpenPoolRun

The audit's promises of op 1.
-/
set_option autoImplicit false

namespace Percolator.Incentives

open LeanSVM LeanSVM.Verify ConstructiveChainAuto HandlerContract
open LeanSVM.Verify.Query LeanSVM.Verify.VerifiedHandler LeanSVM.Verify.DslPdaExt LeanSVM.Verify.DslPubkeyQuery

private theorem bind_eq_ok {ε α β : Type} {x : Except ε α} {f : α → Except ε β} {c : β} :
    (x >>= f) = .ok c ↔ ∃ a, x = .ok a ∧ f a = .ok c := by
  cases x
  · exact ⟨fun h => (by cases h), fun ⟨_, h, _⟩ => (by cases h)⟩
  · exact ⟨fun h => ⟨_, rfl, h⟩, fun ⟨_, e, h⟩ => by injection e with e; subst e; exact h⟩

private theorem mulDiv_eq_ok {a b k c : UInt64} : (Scalar.mulDiv a b k).eval = .ok c ↔
    k ≠ 0 ∧ a.toNat * b.toNat / k.toNat < 2 ^ 64 ∧ c = UInt64.ofNat (a.toNat * b.toNat / k.toNat) := by
  change (if k ≠ 0 ∧ a.toNat * b.toNat / k.toNat < 2 ^ 64
    then Except.ok (UInt64.ofNat (a.toNat * b.toNat / k.toNat)) else Except.error _) = .ok c ↔ _
  split
  · rename_i h
    simp [h.1, h.2, eq_comm]
  · rename_i h
    exact iff_of_false (fun e => by cases e) (fun p => h ⟨p.1, p.2.1⟩)

def poolView (d : OpenPool) : PoolView :=
  let c := d.cfg.before
  let t := d.target.before
  ⟨c.genesisSlot, c.epochLenSlots, c.initEpochMint, c.rampStep, c.terminalEpochMint, c.activeMintBps, c.pendingMintBps,
    c.pendingMintActivateEpoch, t.activeWeight, t.pendingWeight, t.pendingActivateEpoch, byteArrayReadU64 d.ix 1,
    c.weightReserve, d.cfg.key, d.target.key⟩

instance (d : OpenPool) : Decidable d.Due := inferInstanceAs (Decidable (_ ∧ _))

/-- What the pool gives back to the reserve. -/
def poolFreed (d : OpenPool) : Nat :=
  let t := d.target.before
  if d.Due then reserved t.activeWeight t.pendingWeight t.pendingActivateEpoch - t.pendingWeight.toNat else 0

/-- The values that the handler calculates. -/
def poolPlan (d : OpenPool) : PoolPlan :=
  let t := d.target.before
  ⟨UInt64.ofNat d.cap, UInt64.ofNat (d.cfg.before.weightReserve.toNat - poolFreed d),
    inForce t.activeWeight t.pendingWeight t.pendingActivateEpoch d.epoch,
    if d.Due then 0 else t.pendingWeight, if d.Due then 0 else t.pendingActivateEpoch⟩

theorem pool_specs_iff (d : OpenPool) : (∀ p ∈ (openPool d.c.slot).specs, p.2.Sat d.inputs p.1) ↔
    (d.cfg.writable ∧ IsRecord d.cfg.old d.pid IncentiveConfig.size IncentiveConfig.marker) ∧
    (d.target.writable ∧ IsRecord d.target.old d.pid IncentiveTarget.size IncentiveTarget.marker) ∧ d.pool.writable ∧
    (d.payer.writable ∧ d.payer.signed) := by
  spec_facts [openPool, IncentiveConfig.account, IncentiveConfig.accountOf, IncentiveTarget.account,
    IncentiveTarget.accountOf]
  exact Iff.rfl

theorem pool_reads_iff (d : OpenPool) (v : PoolView) : (openPool d.c.slot).read.eval d.inputs = .ok v ↔
    UInt64.ofNat d.ix.size = 9 ∧ d.target.before.cfg = d.cfg.key ∧ poolView d = v := by
  have epoch (h) : (Query.arg (ι := Fin PoolAcc.count) (l := 9) 1 h).eval d.inputs =
      .ok (byteArrayReadU64 d.ix 1) := rfl
  simp only [openPool]
  query_ok [IncentiveTarget.q.cfg, IncentiveConfig.eval_q.genesisSlot, IncentiveConfig.eval_q.epochLenSlots,
    IncentiveConfig.eval_q.initEpochMint, IncentiveConfig.eval_q.rampStep, IncentiveConfig.eval_q.terminalEpochMint,
    IncentiveConfig.eval_q.activeMintBps, IncentiveConfig.eval_q.pendingMintBps,
    IncentiveConfig.eval_q.pendingMintActivateEpoch, IncentiveTarget.eval_q.activeWeight,
    IncentiveTarget.eval_q.pendingWeight, IncentiveTarget.eval_q.pendingActivateEpoch,
    IncentiveConfig.eval_q.weightReserve, readKey, epoch]
  exact Iff.rfl

/-- What the handler's calculation asks, and what it gives. -/
theorem pool_computed_iff (d : OpenPool) (out : PoolPlan) :
    ((openPool d.c.slot).compute (poolView d) d.c.slot).eval = .ok out ↔
    0 < d.cfg.before.epochLenSlots.toNat ∧ d.cfg.before.genesisSlot.toNat ≤ d.c.slot.toNat ∧
    d.epoch = epochAt d.cfg.before d.c.slot ∧ d.cfg.before.initEpochMint ≤ d.cfg.before.terminalEpochMint ∧
    d.rate ≤ FULL ∧ (0 < d.weight ∨ d.Due) ∧ d.weight ≤ FULL ∧
    poolFreed d ≤ d.cfg.before.weightReserve.toNat ∧ out = poolPlan d := by
  have le (a b : UInt64) : a ≤ b ↔ a.toNat ≤ b.toNat := UInt64.le_iff_toNat_le
  have lt (a b : UInt64) : a < b ↔ a.toNat < b.toNat := UInt64.lt_iff_toNat_lt
  have nat (n : Nat) (small : n < 2 ^ 64) : (UInt64.ofNat n).toNat = n := by
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt small]
  have rate : (inEffect (poolView d).bps (poolView d).nextBps (poolView d).bpsFrom (poolView d).epoch).toNat = d.rate :=
    congrArg UInt64.toNat (inEffect_eq _ _ _ _)
  have weight : (inEffect (poolView d).weight (poolView d).nextWeight (poolView d).weightFrom (poolView d).epoch).toNat
      = d.weight := congrArg UInt64.toNat (inEffect_eq _ _ _ _)
  have epoch (start : d.cfg.before.genesisSlot ≤ d.c.slot) :
      (byteArrayReadU64 d.ix 1 == (d.c.slot - d.cfg.before.genesisSlot) / d.cfg.before.epochLenSlots) = true ↔
      d.epoch = epochAt d.cfg.before d.c.slot := by
    rw [beq_iff_eq, ← UInt64.toNat_inj, UInt64.toNat_div, UInt64.toNat_sub_of_le _ _ start]
    exact Iff.rfl
  have scaled (a b : UInt64) (part : b.toNat ≤ 10000) : a.toNat * b.toNat / 10000 < 2 ^ 64 := by
    have := Nat.div_le_div_right (c := 10000) (Nat.mul_le_mul_left a.toNat part)
    rw [Nat.mul_div_cancel _ (by decide : 0 < 10000)] at this
    exact Nat.lt_of_le_of_lt this a.toNat_lt
  have value (fits : d.cfg.before.initEpochMint ≤ d.cfg.before.terminalEpochMint) (part : d.rate ≤ FULL)
      (share : d.weight ≤ FULL) (budget : UInt64)
      (is : budget = UInt64.ofNat ((baseMint (poolView d).initMint (poolView d).ramp (poolView d).terminal
        (poolView d).epoch).toNat * d.rate / 10000)) : budget.toNat * d.weight / 10000 = d.cap := by
    have base := baseMint_eq d.cfg.before (byteArrayReadU64 d.ix 1) fits
    have small := scaled (baseMint (poolView d).initMint (poolView d).ramp (poolView d).terminal (poolView d).epoch)
      (inEffect (poolView d).bps (poolView d).nextBps (poolView d).bpsFrom (poolView d).epoch)
      (by rw [rate]; exact part)
    rw [rate] at small
    rw [is, nat _ small]
    exact congrArg (fun n => n * d.rate / 10000 * d.weight / 10000) base
  have due : ((poolView d).weightFrom != 0 && (poolView d).weightFrom <= (poolView d).epoch) = true ↔ d.Due := by
    simp only [Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq, le]
    exact Iff.rfl
  -- what is given back
  have freed : (if ((poolView d).weightFrom != 0 && (poolView d).weightFrom <= (poolView d).epoch) = true
      then taken (poolView d).weight (poolView d).nextWeight (poolView d).weightFrom -
        inEffect (poolView d).weight (poolView d).nextWeight (poolView d).weightFrom (poolView d).epoch
      else 0).toNat = poolFreed d := by
    unfold poolFreed
    by_cases is : d.Due
    · have now : inEffect (poolView d).weight (poolView d).nextWeight (poolView d).weightFrom (poolView d).epoch
          = (poolView d).nextWeight := ite_eq_left (due.mpr is)
      have held : (poolView d).nextWeight.toNat ≤
          (taken (poolView d).weight (poolView d).nextWeight (poolView d).weightFrom).toNat := by
        rw [taken_eq]
        exact pending_le_reserved _ _ _ is.1
      rw [ite_eq_left (due.mpr is), now, UInt64.toNat_sub_of_le _ _ ((le _ _).mpr held), taken_eq]
      exact (ite_eq_left is).symm
    · rw [ite_eq_right (fun h => is (due.mp h)), ite_eq_right is]
      rfl
  have nextW : (if ((poolView d).weightFrom != 0 && (poolView d).weightFrom <= (poolView d).epoch) = true then 0
      else (poolView d).nextWeight) = (poolPlan d).nextWeight := by
    by_cases is : d.Due
    · exact (ite_eq_left (due.mpr is)).trans (ite_eq_left is).symm
    · exact (ite_eq_right (fun h => is (due.mp h))).trans (ite_eq_right is).symm
  have nextF : (if ((poolView d).weightFrom != 0 && (poolView d).weightFrom <= (poolView d).epoch) = true then 0
      else (poolView d).weightFrom) = (poolPlan d).weightFrom := by
    by_cases is : d.Due
    · exact (ite_eq_left (due.mpr is)).trans (ite_eq_left is).symm
    · exact (ite_eq_right (fun h => is (due.mp h))).trans (ite_eq_right is).symm
  have now : inEffect (poolView d).weight (poolView d).nextWeight (poolView d).weightFrom (poolView d).epoch
      = (poolPlan d).weight := inEffect_eq _ _ _ _
  have left (held : poolFreed d ≤ d.cfg.before.weightReserve.toNat) (x : UInt64) (is : x.toNat = poolFreed d) :
      (poolView d).reserve - x = (poolPlan d).reserve := by
    refine UInt64.toNat_inj.mp ?_
    have small : d.cfg.before.weightReserve.toNat - poolFreed d < 2 ^ 64 :=
      Nat.lt_of_le_of_lt (Nat.sub_le _ _) d.cfg.before.weightReserve.toNat_lt
    change (d.cfg.before.weightReserve - x).toNat = (UInt64.ofNat _).toNat
    rw [UInt64.toNat_sub_of_le _ _ ((le _ _).mpr (by rw [is]; exact held)), nat _ small, is]
  have positive : (decide (0 < inEffect (poolView d).weight (poolView d).nextWeight (poolView d).weightFrom
        (poolView d).epoch) || ((poolView d).weightFrom != 0 && (poolView d).weightFrom <= (poolView d).epoch)) = true ↔
      0 < d.weight ∨ d.Due := by
    rw [Bool.or_eq_true, due, decide_eq_true_eq, lt, weight]
    exact Iff.rfl
  have len : (0 : UInt64) < d.cfg.before.epochLenSlots ↔ 0 < d.cfg.before.epochLenSlots.toNat := lt _ _
  have sub_eq_ok {a b c : UInt64} : (Scalar.sub a b).eval = .ok c ↔ b.toNat ≤ a.toNat ∧ c = a - b := sub_ok
  simp only [openPool, Scalar.eval_bind, bind_eq_ok, Scalar.eval_ok_require]
  change (∃ _, decide (0 < d.cfg.before.epochLenSlots) = true ∧
    ∃ _, decide (d.cfg.before.genesisSlot ≤ d.c.slot) = true ∧
    ∃ _, (byteArrayReadU64 d.ix 1 == (d.c.slot - d.cfg.before.genesisSlot) / d.cfg.before.epochLenSlots) = true ∧
    ∃ _, (decide (d.cfg.before.initEpochMint ≤ d.cfg.before.terminalEpochMint) &&
      decide (inEffect (poolView d).bps (poolView d).nextBps (poolView d).bpsFrom (poolView d).epoch ≤ 10000)) = true ∧
    ∃ _, ((decide (0 < inEffect (poolView d).weight (poolView d).nextWeight (poolView d).weightFrom
      (poolView d).epoch) || ((poolView d).weightFrom != 0 && (poolView d).weightFrom <= (poolView d).epoch)) &&
      decide (inEffect (poolView d).weight (poolView d).nextWeight (poolView d).weightFrom (poolView d).epoch ≤ 10000))
      = true ∧
    ∃ budget, (Scalar.mulDiv (baseMint (poolView d).initMint (poolView d).ramp (poolView d).terminal (poolView d).epoch)
      (inEffect (poolView d).bps (poolView d).nextBps (poolView d).bpsFrom (poolView d).epoch) 10000).eval
        = .ok budget ∧
    ∃ cap, (Scalar.mulDiv budget (inEffect (poolView d).weight (poolView d).nextWeight (poolView d).weightFrom
      (poolView d).epoch) 10000).eval = .ok cap ∧
    ∃ reserve, (Scalar.sub (poolView d).reserve
      (if ((poolView d).weightFrom != 0 && (poolView d).weightFrom <= (poolView d).epoch) = true
        then taken (poolView d).weight (poolView d).nextWeight (poolView d).weightFrom -
          inEffect (poolView d).weight (poolView d).nextWeight (poolView d).weightFrom (poolView d).epoch
        else 0)).eval = .ok reserve ∧
    (Scalar.pure (⟨cap, reserve,
      inEffect (poolView d).weight (poolView d).nextWeight (poolView d).weightFrom (poolView d).epoch,
      if ((poolView d).weightFrom != 0 && (poolView d).weightFrom <= (poolView d).epoch) = true then 0
        else (poolView d).nextWeight,
      if ((poolView d).weightFrom != 0 && (poolView d).weightFrom <= (poolView d).epoch) = true then 0
        else (poolView d).weightFrom⟩ : PoolPlan)).eval = .ok out) ↔ _
  have pure_ok (a b : PoolPlan) : (Scalar.pure a).eval = .ok b ↔ a = b :=
    ⟨fun h => Except.ok.inj h, fun h => h ▸ rfl⟩
  generalize ((poolView d).weightFrom != 0 && (poolView d).weightFrom <= (poolView d).epoch) = b at *
  rw [nextW, nextF]
  simp only [Bool.and_eq_true _ (decide (inEffect _ _ _ _ ≤ 10000)), positive]
  simp only [decide_eq_true_eq, le, lt, mulDiv_eq_ok,
    sub_eq_ok, pure_ok]
  have zero : (0 : UInt64).toNat = 0 := rfl
  have full : (10000 : UInt64).toNat = 10000 := rfl
  simp only [rate, weight, freed, zero, full, FULL]
  constructor
  · rintro ⟨_, hlen, _, start, _, is_now, _, ⟨fits, part⟩, _, ⟨some_, share⟩, budget, ⟨-, -, is⟩, cap, ⟨-, -, capIs⟩,
      reserve, ⟨held, rfl⟩, rfl⟩
    have start' := (le _ _).mpr start
    have fits' := (le _ _).mpr fits
    have held' : poolFreed d ≤ d.cfg.before.weightReserve.toNat := freed ▸ held
    refine ⟨hlen, start, (epoch start').mp is_now, fits', part, some_, share, held', ?_⟩
    rw [left held' _ freed, now, capIs, value fits' part share budget is]
    rfl
  · rintro ⟨hlen, start, is_now, fits, part, some_, share, held, rfl⟩
    have start' := (le _ _).mpr start
    have b := scaled (baseMint (poolView d).initMint (poolView d).ramp (poolView d).terminal (poolView d).epoch)
      (inEffect (poolView d).bps (poolView d).nextBps (poolView d).bpsFrom (poolView d).epoch)
      (by rw [rate]; exact part)
    rw [rate] at b
    refine ⟨(), hlen, (), start, (), (epoch start').mpr is_now, (), ⟨(le _ _).mp fits, part⟩, (), ⟨some_, share⟩, _,
      ⟨by decide, b, rfl⟩, _, ⟨by decide, ?_, rfl⟩, _, ⟨?_, rfl⟩, ?_⟩
    · have w := scaled (UInt64.ofNat ((baseMint (poolView d).initMint (poolView d).ramp (poolView d).terminal
        (poolView d).epoch).toNat * d.rate / 10000))
        (inEffect (poolView d).weight (poolView d).nextWeight (poolView d).weightFrom (poolView d).epoch)
        (by rw [weight]; exact share)
      rwa [weight] at w
    · exact freed.symm ▸ held
    · rw [left held _ freed, now, value fits part share _ rfl]
      rfl

end Percolator.Incentives
