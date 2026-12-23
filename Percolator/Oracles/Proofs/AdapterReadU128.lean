import Percolator.Oracles.Proofs.AdapterRead

/-! The Chainlink and Switchboard sentences of `Percolator.Oracles.Audit.AdapterRead`. -/

set_option autoImplicit false

namespace Percolator.Oracles.Proofs.AdapterRead

open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query Percolator Percolator.OracleAdapter Percolator.Oracle
open Percolator.Oracles.Audit.AdapterRead
open LeanSVM.Verify.DslArithU128

theorem top (w : UInt64) : ((w >>> 63) == 0) = true ↔ w.toNat < 2 ^ 63 := by
  have := w.toNat_lt
  rw [beq_iff_eq, ← UInt64.toNat_inj, UInt64.toNat_shiftRight,
    show (63 : UInt64).toNat % 64 = 63 by decide, Nat.shiftRight_eq_div_pow, UInt64.toNat_zero]
  omega

theorem eq_zero (w : UInt64) : w = 0 ↔ w.toNat = 0 :=
  ⟨fun h => by simp [h], fun h => UInt64.toNat_inj.mp h⟩

theorem dec_neg {dec : UInt8} (h : dec ≤ 18) : i32Val (0 - dec.toUInt32) = -(dec.toNat : Int) := by
  have d : dec.toNat ≤ 18 := UInt8.le_iff_toNat_le.mp h
  unfold i32Val
  rw [UInt32.toNat_sub, UInt8.toNat_toUInt32, UInt32.toNat_zero]
  split <;> omega

/-- The scaled value of a Chainlink answer, and when it is small enough to scale. -/
theorem chain_facts {dec : UInt8} {hi lo : UInt64} (h : dec ≤ 18) :
    let v := hi.toNat * 2 ^ 64 + lo.toNat
    let pe := scaleE6SpecNat v (0 - dec.toUInt32) false
    let fit := if dec.toUInt64 ≤ 6 then hi == 0 && decide (lo ≤ pow10 (6 + dec.toUInt64))
      else decide (hi < pow10 (dec.toUInt64 - 6))
    (pe ≤ 1000000000000 → fit = true) ∧ (fit = true → pe < 2 ^ 64) := by
  have d : dec.toNat ≤ 18 := UInt8.le_iff_toNat_le.mp h
  have d64 : dec.toUInt64.toNat = dec.toNat := UInt8.toNat_toUInt64 _
  have lolt := lo.toNat_lt
  dsimp only
  unfold scaleE6SpecNat
  rw [dec_neg h]
  dsimp only
  by_cases six : dec.toNat ≤ 6
  · have c : dec.toUInt64 ≤ 6 := UInt64.le_iff_toNat_le.mpr (by rw [d64]; exact six)
    have sum : (6 + dec.toUInt64).toNat = 6 + dec.toNat := by
      rw [UInt64.toNat_add, d64, show (6 : UInt64).toNat = 6 by decide, Nat.mod_eq_of_lt (by omega)]
    have bound : (pow10 (6 + dec.toUInt64)).toNat = 10 ^ (6 + dec.toNat) := by
      unfold pow10
      rw [pow10U64_toNat (by rw [sum]; omega), sum]
    have e : (-(dec.toNat : Int) + 6).toNat = 6 - dec.toNat := by omega
    rw [ite_eq_left (show (0 : Int) ≤ -(dec.toNat : Int) + 6 by omega), ite_eq_left c, e]
    have pos : 0 < 10 ^ (6 - dec.toNat) := Nat.pow_pos (by decide)
    have total : (10 : Nat) ^ 12 = 10 ^ (6 + dec.toNat) * 10 ^ (6 - dec.toNat) := by
      rw [← Nat.pow_add]
      congr 1
      omega
    have small : (10 : Nat) ^ (6 + dec.toNat) ≤ 10 ^ 12 :=
      Nat.pow_le_pow_right (by decide) (by omega)
    constructor
    · intro m
      have m' : hi.toNat * 2 ^ 64 + lo.toNat ≤ 10 ^ (6 + dec.toNat) := by
        refine Nat.le_of_mul_le_mul_right ?_ pos
        rw [← total]
        exact m
      have h0 : hi = 0 := (eq_zero hi).mpr (by omega)
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]
      exact ⟨h0, UInt64.le_iff_toNat_le.mpr (by rw [bound]; omega)⟩
    · intro f
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at f
      obtain ⟨h0, l⟩ := f
      have l' := UInt64.le_iff_toNat_le.mp l
      rw [bound] at l'
      have : (hi.toNat * 2 ^ 64 + lo.toNat) * 10 ^ (6 - dec.toNat) ≤ 10 ^ 12 := by
        rw [total, (eq_zero hi).mp h0]
        exact Nat.mul_le_mul_right _ (by omega)
      omega
  · have c : ¬ dec.toUInt64 ≤ 6 := fun c => six (by
      have := UInt64.le_iff_toNat_le.mp c
      rwa [d64] at this)
    have diff : (dec.toUInt64 - 6).toNat = dec.toNat - 6 := by
      rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by
        rw [d64, show (6 : UInt64).toNat = 6 by decide]; omega)), d64,
        show (6 : UInt64).toNat = 6 by decide]
    have bound : (pow10 (dec.toUInt64 - 6)).toNat = 10 ^ (dec.toNat - 6) := by
      unfold pow10
      rw [pow10U64_toNat (by rw [diff]; omega), diff]
    have e : (-(-(dec.toNat : Int) + 6)).toNat = dec.toNat - 6 := by omega
    rw [ite_eq_right (show ¬ (0 : Int) ≤ -(dec.toNat : Int) + 6 by omega), ite_eq_right c, e]
    simp only [Bool.false_eq_true, ↓reduceIte]
    have pos : 0 < 10 ^ (dec.toNat - 6) := Nat.pow_pos (by decide)
    have top10 : (10 : Nat) ^ (dec.toNat - 6) ≤ 10 ^ 12 :=
      Nat.pow_le_pow_right (by decide) (by omega)
    rw [decide_eq_true_eq, UInt64.lt_iff_toNat_lt, bound]
    generalize 10 ^ (dec.toNat - 6) = q at pos top10 ⊢
    constructor
    · intro m
      refine Nat.lt_of_not_le fun big => ?_
      have : q * 2 ^ 64 ≤ hi.toNat * 2 ^ 64 + lo.toNat :=
        Nat.le_trans (Nat.mul_le_mul_right _ big) (Nat.le_add_right _ _)
      have : 2 ^ 64 ≤ (hi.toNat * 2 ^ 64 + lo.toNat) / q :=
        (Nat.le_div_iff_mul_le pos).mpr (by rw [Nat.mul_comm]; exact this)
      omega
    · intro f
      refine (Nat.div_lt_iff_lt_mul pos).mpr ?_
      have : (hi.toNat + 1) * 2 ^ 64 ≤ q * 2 ^ 64 := Nat.mul_le_mul_right _ f
      omega

/-! One read at a time: unfolding a whole reader at once is too deep for the kernel. -/

section Steps
variable {l : Nat} {β : Type} (x : Inputs (Fin 2))

theorem size_step (i : Fin 2) (f : UInt64 → Query (Fin 2) l β) :
    (Query.size i >>= f).eval x = (f (UInt64.ofNat (x.acct i).data.size)).eval x := rfl
theorem word_step (i : Fin 2) (o : UInt64) (f : UInt64 → Query (Fin 2) l β) :
    (Query.word i o >>= f).eval x = (f (byteArrayReadU64 (x.acct i).data o.toNat)).eval x := rfl
theorem tag_step (i : Fin 2) (o : UInt64) (f : UInt32 → Query (Fin 2) l β) :
    (Query.tag i o >>= f).eval x = (f (byteArrayReadU32 (x.acct i).data o.toNat)).eval x := rfl
theorem byte_step (i : Fin 2) (o : UInt64) (f : UInt8 → Query (Fin 2) l β) :
    (Query.byte i o >>= f).eval x = (f (byteArrayRead (x.acct i).data o.toNat)).eval x := rfl
theorem check_step {b : Bool} (h : b = true) (e : UInt64) (f : Unit → Query (Fin 2) l β) :
    (Query.check b e >>= f).eval x = (f ()).eval x := by subst h; rfl
theorem scalar_step (v : Query.Scalar UInt64) {a : UInt64} (h : v.eval = .ok a)
    (f : UInt64 → Query (Fin 2) l β) :
    ((v.query : Query (Fin 2) l UInt64) >>= f).eval x = (f a).eval x := by
  change (v.eval >>= fun r => (f r).eval x) = _
  rw [h]
  rfl
theorem pure_step (b : β) : (Pure.pure b : Query (Fin 2) l β).eval x = .ok b := rfl

end Steps

set_option maxHeartbeats 1000000 in
theorem chainlink : Chainlink := by
  intro l lim x
  dsimp only
  intro size fits'
  have size' : decide (UInt64.ofNat (x.acct 1).data.size ≥
      ChainlinkOff.headerTotal + ChainlinkOff.entrySize) = true := by
    rw [show ChainlinkOff.headerTotal + ChainlinkOff.entrySize = 248 by decide]
    exact decide_eq_true size
  unfold chainlinkReading
  rw [size_step, check_step x size', word_step, byte_step, byte_step, tag_step, tag_step, tag_step]
  dsimp only
  rw [show ChainlinkOff.version.toNat = 8 by decide, show ChainlinkOff.decimals.toNat = 138 by decide,
    show ChainlinkOff.latestRoundId.toNat = 143 by decide,
    show ChainlinkOff.liveLength.toNat = 148 by decide,
    show ChainlinkOff.liveCursor.toNat = 152 by decide, show (0 : UInt64).toNat = 0 by decide]
  rw [show ChainlinkOff.headerTotal = 200 by decide, show ChainlinkOff.entrySize = 48 by decide]
  generalize byteArrayReadU32 (x.acct 1).data 152 = cur at fits' ⊢
  generalize byteArrayReadU32 (x.acct 1).data 148 = len at fits' ⊢
  have index : (if (len == 0) = true then (0 : UInt64)
        else (cur.toUInt64 + len.toUInt64 - 1) % len.toUInt64) =
      (if len.toUInt64 = 0 then 0 else (cur.toUInt64 + len.toUInt64 - 1) % len.toUInt64) := by
    have z : ((len == 0) = true) ↔ len.toUInt64 = 0 := by
      rw [beq_iff_eq]
      refine ⟨fun h => by rw [h]; rfl, fun h => ?_⟩
      have := congrArg UInt64.toNat h
      rw [UInt32.toNat_toUInt64] at this
      exact UInt32.toNat_inj.mp this
    by_cases h : len.toUInt64 = 0
    · rw [ite_eq_left (z.mpr h), ite_eq_left h]
    · rw [ite_eq_right (fun c => h (z.mp c)), ite_eq_right h]
  rw [index]
  generalize (if len.toUInt64 = 0 then (0 : UInt64)
    else (cur.toUInt64 + len.toUInt64 - 1) % len.toUInt64) = idx at fits' ⊢
  generalize entryE : (200 : UInt64) + idx * 48 = entry at fits' ⊢
  rw [check_step x (decide_eq_true fits'), word_step, word_step, word_step]
  rw [show ChainlinkOff.entrySlot = 0 by decide, show ChainlinkOff.entryAnswerLo = 16 by decide,
    show ChainlinkOff.entryAnswerHi = 24 by decide, show entry + 0 = entry from UInt64.add_zero entry]
  generalize byteArrayReadU64 (x.acct 1).data entry.toNat = slot
  generalize byteArrayReadU64 (x.acct 1).data (entry + 16).toNat = lo
  generalize byteArrayReadU64 (x.acct 1).data (entry + 24).toNat = hi
  generalize byteArrayReadU64 (x.acct 1).data 0 = disc
  generalize byteArrayRead (x.acct 1).data 8 = version
  generalize byteArrayRead (x.acct 1).data 138 = dec
  generalize byteArrayReadU32 (x.acct 1).data 143 = round
  generalize hok : (disc == DISC_CHAINLINK && version == 2 && round != 0 && len != 0 && _ && _ &&
    _ && _) = ok
  have okIff : ok = true ↔ (disc = DISC_CHAINLINK ∧ version = 2 ∧ round ≠ 0 ∧ len.toUInt64 ≠ 0 ∧
      hi.toNat < 2 ^ 63 ∧ (hi ≠ 0 ∨ lo ≠ 0) ∧ dec ≤ 18 ∧ slot ≤ lim.now.slot) := by
    have l : len.toUInt64 ≠ 0 ↔ len ≠ 0 := by
      refine not_congr ⟨fun h => ?_, fun h => by simp [h]⟩
      have := congrArg UInt64.toNat h
      rw [UInt32.toNat_toUInt64] at this
      exact UInt32.toNat_inj.mp this
    rw [← hok]
    simp only [Bool.and_eq_true, top]
    simp only [Bool.or_eq_true, beq_iff_eq, bne_iff_ne, decide_eq_true_eq, l,
      and_assoc]
  generalize hfit : (ok && _) = fit
  have facts : ok = true →
      (scaleE6SpecNat (hi.toNat * 2 ^ 64 + lo.toNat) (0 - dec.toUInt32) false ≤ 1000000000000 →
        fit = true) ∧
      (fit = true → scaleE6SpecNat (hi.toNat * 2 ^ 64 + lo.toNat) (0 - dec.toUInt32) false <
        2 ^ 64) := by
    intro o
    have f := chain_facts (hi := hi) (lo := lo) (okIff.mp o).2.2.2.2.2.2.1
    dsimp only at f
    rw [o, Bool.true_and] at hfit
    rw [hfit] at f
    exact f
  have noFit : fit = true → ok = true := by
    intro t
    rw [← hfit] at t
    simp only [Bool.and_eq_true] at t
    exact t.1
  have pv : scaleE6SpecNat ((if fit = true then hi else 0).toNat * 2 ^ 64 +
      (if fit = true then lo else 0).toNat) (0 - dec.toUInt32) false < 2 ^ 64 := by
    cases h : fit
    · simp [spec_zero]
    · exact (facts (noFit h)).2 h
  rw [scalar_step x _ ((scaleU128Shared_eval _ _ _ _).trans (scaleU128_eval pv)), pure_step]
  refine ⟨_, rfl, ?_⟩
  cases o : ok
  · rw [ite_eq_right (by simp)]
    exact says_broken (fun w => by rw [okIff.mpr w] at o; cases o)
  · rw [ite_eq_left rfl]
    refine says_reading (okIff.mp o) ?_ ?_
    · cases h : fit
      · refine ⟨fun t => absurd t.1 (by simp), fun u => ?_⟩
        rw [(facts o).1 u.2.1] at h
        cases h
      · simp only [↓reduceIte, toNat_ofNat_lt ((facts o).2 h), UInt64.toNat_zero, true_and]
    · intro u
      have h := (facts o).1 u.2.1
      simp only [h, ↓reduceIte, toNat_ofNat_lt ((facts o).2 h), UInt64.toNat_zero, and_self]

theorem spec18 (n : Nat) (ceil : Bool) : scaleE6SpecNat n (0 - 18) ceil =
    if ceil = true then (n + 10 ^ 12 - 1) / 10 ^ 12 else n / 10 ^ 12 := by
  unfold scaleE6SpecNat
  dsimp only
  have e : i32Val (0 - 18) + 6 = -12 := by
    rw [show i32Val (0 - 18) = -18 by decide]
    decide
  rw [e, ite_eq_right (show ¬ (0 : Int) ≤ -12 by decide), show (-(-12 : Int)).toNat = 12 by decide]

set_option maxHeartbeats 1000000 in
theorem switchboard : Switchboard := by
  intro l lim x size
  dsimp only
  have size' : decide (UInt64.ofNat (x.acct 1).data.size ≥ SwitchboardOff.minSize) = true :=
    decide_eq_true size
  unfold switchboardReading
  rw [size_step, check_step x size', word_step, word_step, word_step, word_step, word_step,
    byte_step, word_step]
  dsimp only
  rw [show SwitchboardOff.resValLo.toNat = 2264 by decide,
    show SwitchboardOff.resValHi.toNat = 2272 by decide,
    show SwitchboardOff.resStdLo.toNat = 2280 by decide,
    show SwitchboardOff.resStdHi.toNat = 2288 by decide,
    show SwitchboardOff.numSamples.toNat = 2360 by decide,
    show SwitchboardOff.resSlot.toNat = 2368 by decide, show (0 : UInt64).toNat = 0 by decide]
  generalize byteArrayReadU64 (x.acct 1).data 2264 = lo
  generalize byteArrayReadU64 (x.acct 1).data 2272 = hi
  generalize byteArrayReadU64 (x.acct 1).data 2280 = stdLo
  generalize byteArrayReadU64 (x.acct 1).data 2288 = stdHi
  generalize byteArrayReadU64 (x.acct 1).data 2368 = slot
  generalize byteArrayReadU64 (x.acct 1).data 0 = disc
  generalize byteArrayRead (x.acct 1).data 2360 = samples
  generalize hok : (disc == DISC_SWITCHBOARD && samples != 0 && slot != 0 && _ && _ && _ && _) = ok
  have okIff : ok = true ↔ (disc = DISC_SWITCHBOARD ∧ samples ≠ 0 ∧ slot ≠ 0 ∧ hi.toNat < 2 ^ 63 ∧
      (hi ≠ 0 ∨ lo ≠ 0) ∧ stdHi.toNat < 2 ^ 63 ∧ slot ≤ lim.now.slot) := by
    rw [← hok]
    simp only [Bool.and_eq_true, top]
    simp only [Bool.or_eq_true, beq_iff_eq, bne_iff_ne, decide_eq_true_eq, and_assoc]
  generalize hfit : (ok && decide (hi < 999999999999) && _) = fit
  have shape : ∀ (a b : UInt64) (ceil : Bool),
      scaleE6SpecNat (a.toNat * 2 ^ 64 + b.toNat) (0 - 18) ceil =
        if ceil then (a.toNat * 2 ^ 64 + b.toNat + 10 ^ 12 - 1) / 10 ^ 12
        else (a.toNat * 2 ^ 64 + b.toNat) / 10 ^ 12 := by
    intro a b ceil
    exact spec18 _ ceil
  have los := lo.toNat_lt
  have sls := stdLo.toNat_lt
  have facts : ok = true →
      (scaleE6SpecNat (hi.toNat * 2 ^ 64 + lo.toNat) (0 - 18) false ≤ 1000000000000 →
        scaleE6SpecNat (stdHi.toNat * 2 ^ 64 + stdLo.toNat) (0 - 18) true ≤
          scaleE6SpecNat (hi.toNat * 2 ^ 64 + lo.toNat) (0 - 18) false → fit = true) ∧
      (fit = true →
        scaleE6SpecNat (hi.toNat * 2 ^ 64 + lo.toNat) (0 - 18) false < 2 ^ 64 ∧
        scaleE6SpecNat (stdHi.toNat * 2 ^ 64 + stdLo.toNat) (0 - 18) true < 2 ^ 64) := by
    intro o
    have shl := stdHi.toNat_lt
    have under : hi < 999999999999 ↔ hi.toNat < 999999999999 := by
      rw [UInt64.lt_iff_toNat_lt, show (999999999999 : UInt64).toNat = 999999999999 by decide]
    have order : (decide (stdHi < hi) || (stdHi == hi && decide (stdLo ≤ lo))) = true ↔
        stdHi.toNat * 2 ^ 64 + stdLo.toNat ≤ hi.toNat * 2 ^ 64 + lo.toNat := by
      rw [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq, beq_iff_eq,
        UInt64.lt_iff_toNat_lt, UInt64.le_iff_toNat_le, ← UInt64.toNat_inj]
      omega
    rw [shape, shape]
    simp only [Bool.false_eq_true, ↓reduceIte]
    constructor
    · intro m c
      have le : stdHi.toNat * 2 ^ 64 + stdLo.toNat ≤ hi.toNat * 2 ^ 64 + lo.toNat :=
        le_of_ceil_le_floor (by decide) c
      have u : hi < 999999999999 := under.mpr (by omega)
      rw [← hfit, o, decide_eq_true u, order.mpr le]
      rfl
    · intro t
      rw [← hfit] at t
      simp only [Bool.and_eq_true, decide_eq_true_eq] at t
      have u := under.mp t.1.2
      have le := order.mp t.2
      omega
  have noFit : fit = true → ok = true := by
    intro t
    rw [← hfit] at t
    simp only [Bool.and_eq_true] at t
    exact t.1.1
  have pv : scaleE6SpecNat ((if fit = true then hi else 0).toNat * 2 ^ 64 +
      (if fit = true then lo else 0).toNat) (0 - 18) false < 2 ^ 64 := by
    cases h : fit
    · simp [spec_zero]
    · exact ((facts (noFit h)).2 h).1
  have cv : scaleE6SpecNat ((if fit = true then stdHi else 0).toNat * 2 ^ 64 +
      (if fit = true then stdLo else 0).toNat) (0 - 18) true < 2 ^ 64 := by
    cases h : fit
    · simp [spec_zero]
    · exact ((facts (noFit h)).2 h).2
  rw [scalar_step x _ ((scaleU128Shared_eval _ _ _ _).trans (scaleU128_eval pv)), scalar_step x _ ((scaleU128Shared_eval _ _ _ _).trans (scaleU128_eval cv)), pure_step]
  refine ⟨_, rfl, ?_⟩
  have p6 : ∀ n : Nat, n / 10 ^ 12 = scaleE6SpecNat n (0 - 18) false := fun n => by
    rw [spec18, ite_eq_right (by simp)]
  have c6 : ∀ n : Nat, (n + 10 ^ 12 - 1) / 10 ^ 12 = scaleE6SpecNat n (0 - 18) true := fun n => by
    rw [spec18, ite_eq_left rfl]
  rw [p6, c6]
  cases o : ok
  · rw [ite_eq_right (by simp)]
    exact says_broken (fun w => by rw [okIff.mpr w] at o; cases o)
  · rw [ite_eq_left rfl]
    refine says_reading (okIff.mp o) ?_ ?_
    · cases h : fit
      · refine ⟨fun t => absurd t.1 (by simp), fun u => ?_⟩
        obtain ⟨_, m, _, c, n⟩ := u
        rw [(facts o).1 m (narrow_le (UInt64.le_iff_toNat_le.mp c) n)] at h
        cases h
      · simp only [↓reduceIte, toNat_ofNat_lt ((facts o).2 h).1, toNat_ofNat_lt ((facts o).2 h).2,
          true_and]
    · intro u
      obtain ⟨_, m, _, c, n⟩ := u
      have h := (facts o).1 m (narrow_le (UInt64.le_iff_toNat_le.mp c) n)
      simp only [h, ↓reduceIte, toNat_ofNat_lt ((facts o).2 h).1, toNat_ofNat_lt ((facts o).2 h).2,
        and_self]

theorem readPromises : ReadPromises := { custom, pyth, chainlink, switchboard }

end Percolator.Oracles.Proofs.AdapterRead
