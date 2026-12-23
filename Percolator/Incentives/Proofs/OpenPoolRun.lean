import Percolator.Incentives.Proofs.OpenPool

/-!
# Percolator.Incentives.Proofs.OpenPoolRun

Not yet part of the deployed program: the Incentives module still runs the old handlers.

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
    d.cfg.key, d.target.key⟩

theorem pool_specs_iff (d : OpenPool) : (∀ p ∈ (openPool d.c.slot).specs, p.2.Sat d.inputs p.1) ↔
    IsRecord d.cfg.old d.pid IncentiveConfig.size IncentiveConfig.marker ∧
    IsRecord d.target.old d.pid IncentiveTarget.size IncentiveTarget.marker ∧ d.pool.writable ∧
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
    IncentiveTarget.eval_q.pendingWeight, IncentiveTarget.eval_q.pendingActivateEpoch, readKey, epoch]
  exact Iff.rfl

/-- What the handler's calculation asks, and the cap it gives. -/
theorem pool_computed_iff (d : OpenPool) (cap : UInt64) :
    ((openPool d.c.slot).compute (poolView d) d.c.slot).eval = .ok cap ↔
    0 < d.cfg.before.epochLenSlots.toNat ∧ d.cfg.before.genesisSlot.toNat ≤ d.c.slot.toNat ∧
    d.epoch = epochAt d.cfg.before d.c.slot ∧ d.cfg.before.initEpochMint ≤ d.cfg.before.terminalEpochMint ∧
    d.rate ≤ FULL ∧ 0 < d.weight ∧ d.weight ≤ FULL ∧ cap = UInt64.ofNat d.cap := by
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
  have len : (0 : UInt64) < d.cfg.before.epochLenSlots ↔ 0 < d.cfg.before.epochLenSlots.toNat := lt _ _
  simp only [openPool, Scalar.eval_bind, bind_eq_ok, Scalar.eval_ok_require]
  change (∃ _, decide (0 < d.cfg.before.epochLenSlots) = true ∧
    ∃ _, decide (d.cfg.before.genesisSlot ≤ d.c.slot) = true ∧
    ∃ _, (byteArrayReadU64 d.ix 1 == (d.c.slot - d.cfg.before.genesisSlot) / d.cfg.before.epochLenSlots) = true ∧
    ∃ _, (decide (d.cfg.before.initEpochMint ≤ d.cfg.before.terminalEpochMint) &&
      decide (inEffect (poolView d).bps (poolView d).nextBps (poolView d).bpsFrom (poolView d).epoch ≤ 10000)) = true ∧
    ∃ _, (decide (0 < inEffect (poolView d).weight (poolView d).nextWeight (poolView d).weightFrom
      (poolView d).epoch) &&
      decide (inEffect (poolView d).weight (poolView d).nextWeight (poolView d).weightFrom (poolView d).epoch ≤ 10000))
      = true ∧
    ∃ budget, (Scalar.mulDiv (baseMint (poolView d).initMint (poolView d).ramp (poolView d).terminal (poolView d).epoch)
      (inEffect (poolView d).bps (poolView d).nextBps (poolView d).bpsFrom (poolView d).epoch) 10000).eval
        = .ok budget ∧
    (Scalar.mulDiv budget (inEffect (poolView d).weight (poolView d).nextWeight (poolView d).weightFrom
      (poolView d).epoch) 10000).eval = .ok cap) ↔ _
  simp only [Bool.and_eq_true, decide_eq_true_eq, le, lt, mulDiv_eq_ok]
  have zero : (0 : UInt64).toNat = 0 := rfl
  have full : (10000 : UInt64).toNat = 10000 := rfl
  simp only [rate, weight, zero, full, FULL]
  constructor
  · rintro ⟨_, hlen, _, start, _, now, _, ⟨fits, part⟩, _, ⟨some_, share⟩, budget, ⟨-, -, is⟩, -, -, out⟩
    have start' := (le _ _).mpr start
    have fits' := (le _ _).mpr fits
    refine ⟨hlen, start, (epoch start').mp now, fits', part, some_, share, ?_⟩
    rw [out, value fits' part share budget is]
  · rintro ⟨hlen, start, now, fits, part, some_, share, out⟩
    have start' := (le _ _).mpr start
    have b := scaled (baseMint (poolView d).initMint (poolView d).ramp (poolView d).terminal (poolView d).epoch)
      (inEffect (poolView d).bps (poolView d).nextBps (poolView d).bpsFrom (poolView d).epoch)
      (by rw [rate]; exact part)
    rw [rate] at b
    refine ⟨(), hlen, (), start, (), (epoch start').mpr now, (), ⟨(le _ _).mp fits, part⟩, (), ⟨some_, share⟩, _,
      ⟨by decide, b, rfl⟩, by decide, ?_, ?_⟩
    · have w := scaled (UInt64.ofNat ((baseMint (poolView d).initMint (poolView d).ramp (poolView d).terminal
        (poolView d).epoch).toNat * d.rate / 10000))
        (inEffect (poolView d).weight (poolView d).nextWeight (poolView d).weightFrom (poolView d).epoch)
        (by rw [weight]; exact share)
      rwa [weight] at w
    · rw [out, value fits part share _ rfl]

end Percolator.Incentives
