import LeanSVM.Verify.HandlerMeets
import LeanSVM.Verify.PromiseCreate
import LeanSVM.Verify.TransactionHandlerCreate
import Percolator.Incentives.Audit.OpenPool
import Percolator.Incentives.Proofs.Records

/-!
# Percolator.Incentives.Proofs.OpenPool

The handler of op 1 in the words of its audit: what it reads, what it calculates, and the address it checks.
-/
set_option autoImplicit false

namespace Percolator.Incentives

open LeanSVM LeanSVM.Verify ConstructiveChainAuto HandlerContract
open LeanSVM.Verify.Query LeanSVM.Verify.VerifiedHandler LeanSVM.Verify.DslPdaExt LeanSVM.Verify.DslPubkeyQuery

theorem openPoolCreate_eq : openPoolCreate = Handler.createEntry newPool openPool Err.invalidAccountData := rfl

theorem pool_safe (now : UInt64) : (openPool now).toUpdateN.Safe := by
  refine (openPool now).safe
    (tSpecs := fun i => if i = 0 then IncentiveConfig.account { writable := true }
      else IncentiveTarget.account { writable := true })
    (fun i j ne => ?_) (fun i => ?_) (fun i => ?_) (fun i => ?_) (fun _ _ _ _ _ _ _ _ _ i => ?_)
  · match i, j with
    | 0, 0 => exact absurd rfl ne
    | 0, 1 => exact .inl (List.Mem.head _)
    | 1, 0 => exact .inr (List.Mem.head _)
    | 1, 1 => exact absurd rfl ne
  · match i with
    | 0 => exact List.Mem.head _
    | 1 => exact List.Mem.tail _ (List.Mem.head _)
  · match i with
    | 0 => rfl
    | 1 => rfl
  · match i with
    | 0 => rfl
    | 1 => rfl
  · match i with
    | 0 => exact fun f hf => IncentiveConfig.set_inside _ f hf
    | 1 => exact fun f hf => IncentiveTarget.set_inside _ f hf

theorem pool_bounded (now : UInt64) : (openPool now).toUpdateN.Bounded := by
  refine (openPool now).bounded (fun p hp => ?_) (fun x long sat _ => ?_)
  · simp only [openPool, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · exact ⟨trivial, show 0 + 4 ≤ 208 by decide⟩
    · exact ⟨trivial, show 0 + 4 ≤ 168 by decide⟩
    · exact ⟨trivial, trivial⟩
    · exact ⟨trivial, trivial⟩
  · have cfgSize : UInt64.ofNat (x.acct PoolAcc.cfg).data.size = 208 :=
      (sat _ (List.Mem.head _)).exactSize 208 rfl
    have targetSize : UInt64.ofNat (x.acct PoolAcc.target).data.size = 168 :=
      (sat _ (List.Mem.tail _ (List.Mem.head _))).exactSize 168 rfl
    change 9 ≤ x.ix.size at long
    simp only [openPool]
    repeat' first
      | exact trivial
      | apply And.intro
      | intro _ _
    all_goals first
      | (show (_ : Nat) ≤ (UInt64.ofNat (x.acct PoolAcc.cfg).data.size).toNat
         rw [cfgSize]
         decide)
      | (show (_ : Nat) ≤ (UInt64.ofNat (x.acct PoolAcc.target).data.size).toNat
         rw [targetSize]
         decide)
      | exact Nat.le_trans (show _ ≤ 9 by decide) long

theorem startEpoch_ok {now delay start : UInt64} : (startEpoch now delay).eval = .ok start ↔
    now.toNat + delay.toNat + 1 < 2 ^ 64 ∧ start = now + delay + 1 := by
  have add (a b c : UInt64) : (Scalar.add a b).eval = .ok c ↔ a.toNat + b.toNat < 2 ^ 64 ∧ c = a + b := by
    change (if a.toNat + b.toNat < 2 ^ 64 then Except.ok (a + b) else Except.error _) = .ok c ↔ _
    split
    · simp [*, eq_comm]
    · simp [*]
  have split : (startEpoch now delay).eval = .ok start ↔
      ∃ whole, (Scalar.add now delay).eval = .ok whole ∧ (Scalar.add whole 1).eval = .ok start := by
    unfold startEpoch
    rw [Scalar.eval_bind]
    cases (Scalar.add now delay).eval
    · exact ⟨fun h => (by cases h), fun ⟨_, h, _⟩ => (by cases h)⟩
    · exact ⟨fun h => ⟨_, rfl, h⟩, fun ⟨_, e, h⟩ => by injection e with e; subst e; exact h⟩
  rw [split]
  constructor
  · rintro ⟨whole, first, second⟩
    obtain ⟨fits, rfl⟩ := (add _ _ _).mp first
    obtain ⟨fits', rfl⟩ := (add _ _ _).mp second
    rw [UInt64.toNat_add, Nat.mod_eq_of_lt fits] at fits'
    exact ⟨fits', rfl⟩
  · rintro ⟨fits, rfl⟩
    have first : now.toNat + delay.toNat < 2 ^ 64 := by omega
    refine ⟨_, (add _ _ _).mpr ⟨first, rfl⟩, (add _ _ _).mpr ⟨?_, rfl⟩⟩
    rw [UInt64.toNat_add, Nat.mod_eq_of_lt first]
    exact fits

/-- What the address of a pool is made of. -/
def poolSeeds (target : Pubkey) (epoch : UInt64) : List UInt8 :=
  u32ToLeBytes seedPool ++ pubkeyToBytes target ++ u64ToLeBytes epoch

theorem seeds_of (x : Query.Inputs (Fin PoolAcc.count)) :
    newPool.address.flatBytes x = poolSeeds (x.key PoolAcc.target) (byteArrayReadU64 x.ix 1) := by
  rw [poolSeeds, List.append_assoc]
  rfl

/-- The addresses that the check accepts are the ones that the promise names. -/
theorem accepted_iff (x : Query.Inputs (Fin PoolAcc.count)) : newPool.address.matchesPda x = true ↔
    AtCanonical (poolSeeds (x.key PoolAcc.target) (byteArrayReadU64 x.ix 1)) x.pid (x.key PoolAcc.pool) := by
  have bytes := seeds_of x
  constructor
  · intro ok
    rw [PdaCheck.matchesPda_iff] at ok
    unfold PdaSeeds.canonical at ok
    rw [bytes] at ok
    exact ⟨_, ok⟩
  · rintro ⟨bump, found⟩
    rw [PdaCheck.matchesPda_iff]
    unfold PdaSeeds.canonical
    rw [bytes]
    have same : newPool.address.bump x = bump := by
      unfold PdaCheck.bump PdaSeeds.canonical
      rw [bytes]
      exact congrArg (fun r : Option (List UInt8 × UInt8) => (r.map Prod.snd).getD 0) found
    rw [same]
    exact found

/-! ### The calculation -/

theorem taken_eq (active pending activate : UInt64) :
    (taken active pending activate).toNat = reserved active pending activate := by
  unfold taken reserved
  by_cases zero : activate = 0 <;> by_cases less : active < pending <;> simp [zero, less]

/-- A planned weight is held in full, so what a pool gives back never wraps. -/
theorem pending_le_reserved (active pending activate : UInt64) (planned : activate ≠ 0) :
    pending.toNat ≤ reserved active pending activate := by
  unfold reserved
  by_cases less : active < pending
  · rw [ite_eq_left ⟨planned, less⟩]
    exact Nat.le_refl _
  · rw [ite_eq_right (fun h => less h.2)]
    exact UInt64.le_iff_toNat_le.mp (UInt64.not_lt.mp less)

theorem inEffect_eq (active pending activate epoch : UInt64) :
    inEffect active pending activate epoch = inForce active pending activate epoch.toNat := by
  have le : activate ≤ epoch ↔ activate.toNat ≤ epoch.toNat := UInt64.le_iff_toNat_le
  unfold inEffect inForce
  by_cases zero : activate = 0 <;> by_cases past : activate.toNat ≤ epoch.toNat <;> simp [zero, past, le]

theorem baseMint_eq (c : IncentiveConfig) (epoch : UInt64) (fits : c.initEpochMint ≤ c.terminalEpochMint) :
    (baseMint c.initEpochMint c.rampStep c.terminalEpochMint epoch).toNat = scheduled c epoch.toNat := by
  have le := UInt64.le_iff_toNat_le.mp fits
  have lt := c.terminalEpochMint.toNat_lt
  unfold baseMint scheduled
  by_cases zero : c.rampStep = 0
  · rw [ite_eq_left (by simp [zero]), zero]
    change _ = min _ (_ + epoch.toNat * 0)
    omega
  · have pos : 0 < c.rampStep.toNat := by
      refine Nat.pos_of_ne_zero fun z => zero (UInt64.toNat_inj.mp ?_)
      exact z
    have diff : ((c.terminalEpochMint - c.initEpochMint) / c.rampStep).toNat =
        (c.terminalEpochMint.toNat - c.initEpochMint.toNat) / c.rampStep.toNat := by
      rw [UInt64.toNat_div, UInt64.toNat_sub_of_le _ _ fits]
    rw [ite_eq_right (by simp [zero])]
    by_cases past : (c.terminalEpochMint - c.initEpochMint) / c.rampStep < epoch
    · rw [ite_eq_left past]
      have p := UInt64.lt_iff_toNat_lt.mp past
      rw [diff, Nat.div_lt_iff_lt_mul pos] at p
      omega
    · rw [ite_eq_right past]
      have p : epoch.toNat ≤ (c.terminalEpochMint.toNat - c.initEpochMint.toNat) / c.rampStep.toNat := by
        rw [← diff]
        exact Nat.le_of_not_lt fun q => past (UInt64.lt_iff_toNat_lt.mpr q)
      rw [Nat.le_div_iff_mul_le pos] at p
      have small : epoch.toNat * c.rampStep.toNat < 2 ^ 64 := by omega
      rw [UInt64.toNat_add, UInt64.toNat_mul, Nat.mod_eq_of_lt small, Nat.mod_eq_of_lt (by omega)]
      omega

end Percolator.Incentives
