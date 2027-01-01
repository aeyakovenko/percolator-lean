import Percolator.Oracles.Audit.AdapterRead

set_option autoImplicit false

namespace Percolator.Oracles.Proofs.AdapterRead

open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query Percolator Percolator.OracleAdapter Percolator.Oracle
open Percolator.Oracles.Audit.AdapterRead

theorem scaleE6Shared_eval (v : UInt64) (expo : UInt32) (ceil : Bool) :
    (scaleE6Shared v expo ceil).eval = (DslArithU128.scaleE6 v expo ceil).eval := rfl

theorem scaleU128Shared_eval (hi lo : UInt64) (expo : UInt32) (ceil : Bool) :
    (scaleU128Shared hi lo expo ceil).eval = (DslArithU128.scaleU128ToE6 hi lo expo ceil).eval := rfl

/-- The program's test of a time ahead is a comparison of numbers. -/
theorem notFarAhead_iff (now : Now) (time : UInt64) : notFarAhead now time = true ↔ time.toNat ≤ now.time.toNat + 30 := by
  have t30 : (30 : UInt64).toNat = 30 := by decide
  unfold notFarAhead
  rw [decide_eq_true_eq]
  by_cases h : time > now.time
  · have h' := UInt64.lt_iff_toNat_lt.mp h
    rw [ite_eq_left h, UInt64.le_iff_toNat_le, UInt64.toNat_sub_of_le _ _ (UInt64.le_of_lt h), t30]
    omega
  · rw [ite_eq_right h]
    rw [gt_iff_lt, UInt64.not_lt] at h
    have := UInt64.le_iff_toNat_le.mp h
    exact ⟨fun _ => by omega, fun _ => by decide⟩

/-- The program's test of an age is what the page says. -/
theorem young (inSeconds : Bool) (now : Now) (maxAge time : UInt64) :
    freshAt inSeconds now time maxAge = true ↔ Young inSeconds now maxAge time := by
  have past : ∀ a b m : UInt64, (decide (a ≥ b) && decide (a - b ≤ m)) = true ↔
      b.toNat ≤ a.toNat ∧ a.toNat - b.toNat ≤ m.toNat := by
    intro a b m
    rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq]
    constructor
    · rintro ⟨h, k⟩
      rw [UInt64.le_iff_toNat_le, UInt64.toNat_sub_of_le _ _ h] at k
      exact ⟨UInt64.le_iff_toNat_le.mp h, k⟩
    · rintro ⟨h, k⟩
      have h' : b ≤ a := UInt64.le_iff_toNat_le.mpr h
      exact ⟨h', by rwa [UInt64.le_iff_toNat_le, UInt64.toNat_sub_of_le _ _ h']⟩
  unfold freshAt Young
  cases inSeconds
  · simpa [Nat.add_comm] using past now.slot time maxAge
  · simp only [↓reduceIte, Bool.and_eq_true, decide_eq_true_eq, notFarAhead_iff]
    by_cases h : time > now.time
    · have h' := UInt64.lt_iff_toNat_lt.mp h
      rw [ite_eq_left h, UInt64.le_iff_toNat_le, UInt64.toNat_zero]
      omega
    · rw [ite_eq_right h]
      rw [gt_iff_lt, UInt64.not_lt] at h
      have h' := UInt64.le_iff_toNat_le.mp h
      rw [UInt64.le_iff_toNat_le, UInt64.toNat_sub_of_le _ _ h]
      omega

theorem usable_iff (inSeconds : Bool) (lim : Limits) (time price conf : UInt64) :
    (freshAt inSeconds lim.now time lim.maxAge && price != 0 && price <= MAX_PRICE &&
      lim.maxConf <= BPS_DEN && conf <= price * lim.maxConf / BPS_DEN) = true ↔
    Usable inSeconds lim time price.toNat conf.toNat := by
  have eq0 : price ≠ 0 ↔ 0 < price.toNat :=
    ⟨fun h => Nat.pos_of_ne_zero fun z => h (UInt64.toNat_inj.mp z), fun h z => by simp [z] at h⟩
  have maxp : MAX_PRICE.toNat = 1000000000000 := by decide
  have bps : BPS_DEN.toNat = 10000 := by decide
  unfold Usable Priced
  rw [← young]
  simp only [Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq, eq0]
  rw [UInt64.le_iff_toNat_le, UInt64.le_iff_toNat_le, UInt64.le_iff_toNat_le,
    UInt64.le_iff_toNat_le, maxp, bps, show (10000 : UInt64).toNat = 10000 by decide]
  have narrow : price.toNat ≤ 1000000000000 → lim.maxConf.toNat ≤ 10000 →
      (price * lim.maxConf / BPS_DEN).toNat = price.toNat * lim.maxConf.toNat / 10000 := by
    intro p c
    have prod : price.toNat * lim.maxConf.toNat < 2 ^ 64 :=
      Nat.lt_of_le_of_lt (Nat.mul_le_mul p c) (by decide)
    rw [UInt64.toNat_div, UInt64.toNat_mul, Nat.mod_eq_of_lt prod, bps]
  constructor
  · rintro ⟨⟨⟨⟨f, p⟩, m⟩, c⟩, n⟩
    exact ⟨⟨p, m⟩, f, c, by rwa [narrow m c] at n⟩
  · rintro ⟨⟨p, m⟩, f, c, n⟩
    exact ⟨⟨⟨⟨f, p⟩, m⟩, c⟩, by rwa [narrow m c]⟩

theorem judged : Judged := by
  intro inSeconds lim t
  dsimp only
  unfold judge
  cases h : t.formed && t.dated
  · have no : ¬(t.formed = true ∧ t.dated = true) := by
      rw [← Bool.and_eq_true, h]
      exact Bool.false_ne_true
    exact ⟨⟨fun o => by simp [broken] at o, fun c => absurd c no⟩, fun o => by simp [broken] at o⟩
  · rw [ite_eq_left rfl]
    exact ⟨⟨fun _ => Bool.and_eq_true_iff.mp h, fun _ => rfl⟩,
      fun _ => ⟨rfl, rfl, rfl, rfl, usable_iff _ _ _ _ _⟩⟩

theorem reads : Reads :=
  fun _ _ _ => ⟨rfl, rfl, rfl, fun _ => rfl⟩

theorem custom : Custom := by
  intro n l i now x size
  dsimp only
  have size' : decide (UInt64.ofNat (x.acct i).data.size ≥ FeedOff.size) = true := decide_eq_true size
  unfold seeCustom
  simp only [Bind.bind, Query.bind, Query.check, Query.size, Query.word, Query.tag, Pure.pure,
    Query.pure, Except.bind, size', ↓reduceIte]
  refine ⟨_, rfl, ?_⟩
  rw [show FeedOff.magic.toNat = 0 by decide, show FeedOff.price.toNat = 8 by decide,
    show FeedOff.conf.toNat = 16 by decide, show FeedOff.publishSlot.toNat = 24 by decide]
  exact ⟨beq_iff_eq, fun _ => decide_eq_true_iff, fun _ => ⟨rfl, rfl⟩, fun _ => Iff.rfl,
    fun _ _ => ⟨rfl, fun _ => rfl, id⟩, fun _ => ⟨fun h => Bool.noConfusion h, False.elim⟩, fun _ => False.elim⟩

open LeanSVM.Verify.DslArithU128

theorem spec_zero (expo : UInt32) (ceil : Bool) : scaleE6SpecNat 0 expo ceil = 0 := by
  unfold scaleE6SpecNat
  dsimp only
  split
  · simp
  · have d : 0 < 10 ^ (-(i32Val expo + 6)).toNat := Nat.pow_pos (by decide)
    split
    · rw [Nat.zero_add]; exact Nat.div_eq_of_lt (by omega)
    · exact Nat.zero_div _

theorem toNat_ofNat_lt {n : Nat} (h : n < 2 ^ 64) : (UInt64.ofNat n).toNat = n :=
  UInt64.toNat_ofNat_of_lt' h

/-- A price reads as tiny exactly if it scales to 0: one too big to scale does not. -/
theorem tiny_iff {fit : Bool} {p n : Nat} (low : n ≤ 1000000000000 → fit = true) (high : fit = true → n < 2 ^ 64)
    (is : fit = true → p = n) : (fit && UInt64.ofNat p == 0) = true ↔ n = 0 := by
  cases h : fit
  · simp only [Bool.false_and, Bool.false_eq_true, false_iff]
    intro z
    rw [low (by omega)] at h
    cases h
  · rw [Bool.true_and, beq_iff_eq, is h, ← UInt64.toNat_inj, toNat_ofNat_lt (high h), UInt64.toNat_zero]

/-- A ceiling quotient is at most the floor quotient only if the numerator is at most. -/
theorem le_of_ceil_le_floor {a b d : Nat} (dp : 0 < d) (h : (a + d - 1) / d ≤ b / d) : a ≤ b := by
  have up : a ≤ d * ((a + d - 1) / d) := by
    have := Nat.div_add_mod (a + d - 1) d
    have := Nat.mod_lt (a + d - 1) dp
    omega
  exact Nat.le_trans up (Nat.le_trans (Nat.mul_le_mul_left _ h) (Nat.mul_div_le b d))

theorem ceil_le_self {a d : Nat} (dp : 0 < d) : (a + d - 1) / d ≤ a := by
  rcases Nat.eq_zero_or_pos a with z | p
  · subst z; rw [Nat.zero_add, Nat.div_eq_of_lt (by omega)]; exact Nat.le_refl 0
  refine Nat.div_le_of_le_mul ?_
  have h1 : a ≤ d * a := Nat.le_mul_of_pos_left a dp
  have h2 : d ≤ d * a := Nat.le_mul_of_pos_right d p
  obtain ⟨k, rfl⟩ : ∃ k, a = k + 1 := ⟨a - 1, by omega⟩
  obtain ⟨m, rfl⟩ : ∃ m, d = m + 1 := ⟨d - 1, by omega⟩
  simp only [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]
  omega

/-- A price that scales to 0 has a confidence up to it that rounds up to at most 1. -/
theorem ceil_le_one {p c : Nat} {expo : UInt32} (pos : 0 < p) (zero : scaleE6SpecNat p expo false = 0)
    (le : c ≤ p) : scaleE6SpecNat c expo true ≤ 1 := by
  unfold scaleE6SpecNat at zero ⊢
  dsimp only at zero ⊢
  generalize i32Val expo + 6 = e at zero ⊢
  by_cases sign : 0 ≤ e
  · rw [ite_eq_left sign] at zero
    have := Nat.mul_pos pos (Nat.pow_pos (n := e.toNat) (show 0 < 10 by decide))
    omega
  · rw [ite_eq_right sign] at zero ⊢
    rw [ite_eq_right (by simp)] at zero
    rw [ite_eq_left rfl]
    have d : 0 < 10 ^ (-e).toNat := Nat.pow_pos (by decide)
    have low : p < 10 ^ (-e).toNat := (Nat.div_eq_zero_iff_lt d).mp zero
    exact Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul d).mpr (by omega))

theorem negative (expo : UInt32) : ((expo &&& 0x80000000) != 0) = decide (2 ^ 31 ≤ expo.toNat) := by
  have small := expo.toNat_lt
  have bit : expo.toNat.testBit 31 = decide (2 ^ 31 ≤ expo.toNat) := by
    rw [Nat.testBit_eq_decide_div_mod_eq]
    exact decide_eq_decide.mpr (by omega)
  have v : (expo &&& 0x80000000).toNat = if 2 ^ 31 ≤ expo.toNat then 2 ^ 31 else 0 := by
    rw [UInt32.toNat_and, show (0x80000000 : UInt32).toNat = 2 ^ 31 by decide]
    have two : expo.toNat &&& 2 ^ 31 = if expo.toNat.testBit 31 = true then 2 ^ 31 else 0 := by
      refine Nat.eq_of_testBit_eq fun i => ?_
      rw [Nat.testBit_and, Nat.testBit_two_pow]
      by_cases e : 31 = i
      · subst e
        cases h : expo.toNat.testBit 31
        · rw [ite_eq_right (by simp)]
          simp
        · rw [ite_eq_left rfl]; decide
      · cases expo.toNat.testBit 31
        · rw [ite_eq_right (by simp), Nat.zero_testBit, decide_eq_false e, Bool.and_false]
        · rw [ite_eq_left rfl, Nat.testBit_two_pow_of_ne e, decide_eq_false e, Bool.and_false]
    rw [two, bit]
    by_cases h : 2 ^ 31 ≤ expo.toNat <;> simp [h]
  by_cases h : 2 ^ 31 ≤ expo.toNat
  · rw [ite_eq_left h] at v
    have : expo &&& 0x80000000 ≠ 0 := fun z => by rw [z] at v; simp at v
    simp [this, h]
  · rw [ite_eq_right h] at v
    have : expo &&& 0x80000000 = 0 := UInt32.toNat_inj.mp v
    simp [this, h]

theorem scaleE6_eval {v : UInt64} {expo : UInt32} {ceil : Bool}
    (h : scaleE6SpecNat v.toNat expo ceil < 2 ^ 64) :
    (scaleE6 v expo ceil).eval = .ok (UInt64.ofNat (scaleE6SpecNat v.toNat expo ceil)) :=
  (scaleE6_eval_ok_iff _ _ _ _).mpr ⟨h, toNat_ofNat_lt h⟩

theorem scaleU128_eval {hi lo : UInt64} {expo : UInt32} {ceil : Bool}
    (h : scaleE6SpecNat (hi.toNat * 2 ^ 64 + lo.toNat) expo ceil < 2 ^ 64) :
    (scaleU128ToE6 hi lo expo ceil).eval =
      .ok (UInt64.ofNat (scaleE6SpecNat (hi.toNat * 2 ^ 64 + lo.toNat) expo ceil)) :=
  (scaleU128ToE6_eval_ok_iff _ _ _ _ _).mpr ⟨h, toNat_ofNat_lt h⟩

/-- A usable Pyth price fits the bound and dominates its confidence; and what fits does not
overflow. `e` is the decimal shift. -/
theorem shift_facts {price conf : Nat} {expo : UInt32} (hp : price < 2 ^ 63) :
    let pe := scaleE6SpecNat price expo false
    let ce := scaleE6SpecNat conf expo true
    let e := i32Val expo + 6
    (pe ≤ 1000000000000 → ce ≤ pe → (0 ≤ e → e ≤ 12 → price ≤ 10 ^ (12 - e.toNat)) ∧ conf ≤ price) ∧
    (conf ≤ price → (0 ≤ e → e ≤ 12 ∧ price ≤ 10 ^ (12 - e.toNat)) → pe < 2 ^ 64 ∧ ce < 2 ^ 64) := by
  unfold scaleE6SpecNat
  dsimp only
  generalize i32Val expo + 6 = e
  by_cases sign : 0 ≤ e
  · simp only [ite_eq_left sign]
    have d : 0 < 10 ^ e.toNat := Nat.pow_pos (by decide)
    have split : e ≤ 12 → (10 : Nat) ^ 12 = 10 ^ (12 - e.toNat) * 10 ^ e.toNat := by
      intro le
      rw [← Nat.pow_add]
      congr 1
      omega
    refine ⟨fun m c => ⟨fun _ le => ?_, Nat.le_of_mul_le_mul_right c d⟩, fun c b => ?_⟩
    · refine Nat.le_of_mul_le_mul_right ?_ d
      rw [← split le]
      exact m
    · obtain ⟨le, pb⟩ := b sign
      have m : price * 10 ^ e.toNat ≤ 10 ^ 12 := split le ▸ Nat.mul_le_mul_right _ pb
      have cm : conf * 10 ^ e.toNat ≤ price * 10 ^ e.toNat := Nat.mul_le_mul_right _ c
      omega
  · simp only [ite_eq_right sign, Bool.false_eq_true, ↓reduceIte]
    have d : 0 < 10 ^ (-e).toNat := Nat.pow_pos (by decide)
    refine ⟨fun _ c => ⟨fun s => absurd s sign, le_of_ceil_le_floor d c⟩, fun c _ => ⟨?_, ?_⟩⟩
    · have := Nat.div_le_self price (10 ^ (-e).toNat)
      omega
    · have := ceil_le_self (a := conf) d
      omega

theorem narrow_le {p c m : Nat} (hm : m ≤ 10000) (h : c ≤ p * m / 10000) : c ≤ p := by
  have : p * m / 10000 ≤ p := Nat.div_le_of_le_mul (by
    rw [Nat.mul_comm 10000]
    exact Nat.mul_le_mul_left _ hm)
  omega

set_option maxHeartbeats 4000000 in
theorem pyth : Pyth := by
  intro n l i now pin fid x size
  dsimp only
  have size' : decide (UInt64.ofNat (x.acct i).data.size ≥ PythOff.minSize) = true := decide_eq_true size
  unfold seePyth notFarAhead
  dsimp only [Bind.bind, Query.bind, Query.check, Query.size, Query.word, Query.tag, Query.byte,
    Query.same, Scalar.query, Pure.pure, Query.pure, Except.bind]
  rw [ite_eq_left size']
  dsimp only [Except.bind]
  rw [show PythOff.verLevel.toNat = 40 by decide, show PythOff.price.toNat = 73 by decide,
    show PythOff.conf.toNat = 81 by decide, show PythOff.expo.toNat = 89 by decide,
    show PythOff.publishTime.toNat = 93 by decide, show PythOff.postedSlot.toNat = 125 by decide,
    show (0 : UInt64).toNat = 0 by decide]
  generalize byteArrayReadU64 (x.acct i).data 73 = price
  generalize byteArrayReadU64 (x.acct i).data 81 = conf
  generalize byteArrayReadU32 (x.acct i).data 89 = expo
  generalize byteArrayReadU64 (x.acct i).data 93 = time
  generalize byteArrayReadU64 (x.acct i).data 125 = posted
  generalize byteArrayReadU64 (x.acct i).data 0 = disc
  generalize byteArrayRead (x.acct i).data 40 = level
  generalize (Key.field i PythOff.feedId).get x = got
  generalize fid.get x = want
  rw [negative]
  have es := expo.toNat_lt
  generalize hneg : decide (2 ^ 31 ≤ expo.toNat) = neg
  generalize hsize : (if neg = true then 0 - expo else expo).toUInt64 = size
  have sizeNat : size.toNat = if 2 ^ 31 ≤ expo.toNat then 2 ^ 32 - expo.toNat else expo.toNat := by
    rw [← hsize, ← hneg]
    by_cases h : 2 ^ 31 ≤ expo.toNat
    · simp only [decide_eq_true h, ↓reduceIte, ite_eq_left h, UInt32.toNat_toUInt64, UInt32.toNat_sub,
        UInt32.toNat_zero]
      omega
    · simp [h]
  have val : i32Val expo =
      if 2 ^ 31 ≤ expo.toNat then (expo.toNat : Int) - (4294967296 : Int) else (expo.toNat : Int) := by
    unfold i32Val
    split <;> split <;> omega
  have range : decide (size ≤ (if neg = true then 18 else 6)) = true ↔
      -18 ≤ i32Val expo ∧ i32Val expo ≤ 6 := by
    rw [← hneg, val, decide_eq_true_eq, UInt64.le_iff_toNat_le, sizeNat]
    by_cases h : 2 ^ 31 ≤ expo.toNat
    · rw [ite_eq_left h, ite_eq_left h, ite_eq_left (decide_eq_true h), show (18 : UInt64).toNat = 18 by decide]
      omega
    · rw [ite_eq_right h, ite_eq_right h, ite_eq_right (by simpa using h), show (6 : UInt64).toNat = 6 by decide]
      omega
  generalize hok : (disc == DISC_PYTH_V2 && level == 1 && _ && price != 0 && _ && _) = ok
  have top : ∀ w : UInt64, ((w >>> 63) == 0) = true ↔ w.toNat < 2 ^ 63 := by
    intro w
    have := w.toNat_lt
    rw [beq_iff_eq, ← UInt64.toNat_inj, UInt64.toNat_shiftRight,
      show (63 : UInt64).toNat % 64 = 63 by decide, Nat.shiftRight_eq_div_pow, UInt64.toNat_zero]
    omega
  have okIff : ok = true ↔ (disc = DISC_PYTH_V2 ∧ level = 1 ∧ (pin = true → got = want) ∧
      0 < price.toNat ∧ price.toNat < 2 ^ 63 ∧ -18 ≤ i32Val expo ∧ i32Val expo ≤ 6) := by
    have nz : (price != 0) = true ↔ 0 < price.toNat := by
      rw [bne_iff_ne]
      exact ⟨fun h => Nat.pos_of_ne_zero fun z => h (UInt64.toNat_inj.mp z), fun h z => by simp [z] at h⟩
    have pinned : (decide (got = want) || !pin) = true ↔ (pin = true → got = want) := by
      cases pin <;> simp
    rw [← hok]
    simp only [Bool.and_eq_true, pinned, range, nz, top, beq_iff_eq, and_assoc]
  generalize hdated : (time >>> 63 == 0 && _ && _ && _) = dated
  have datedIff : dated = true ↔ (time.toNat < 2 ^ 63 ∧ now.time.toNat < 2 ^ 63 ∧
      time.toNat ≤ now.time.toNat + 30 ∧ posted ≤ now.slot) := by
    have ahead : decide ((if time > now.time then time - now.time else 0) ≤ 30) = true ↔
        time.toNat ≤ now.time.toNat + 30 := by
      rw [decide_eq_true_eq, UInt64.le_iff_toNat_le, show (30 : UInt64).toNat = 30 by decide]
      split
      · rename_i h
        have h' := UInt64.lt_iff_toNat_lt.mp h
        rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_of_lt h)]
        omega
      · rename_i h
        rw [gt_iff_lt, UInt64.not_lt, UInt64.le_iff_toNat_le] at h
        rw [UInt64.toNat_zero]
        omega
    rw [← hdated]
    simp only [Bool.and_eq_true, top, ahead, decide_eq_true_eq, and_assoc]
  generalize hshift : (if neg = true then (if size > 6 then 0 else 6 - size) else 6 + size) = shf
  generalize hbound : (if (if neg = true then size else 0) > 6 then (0xFFFFFFFFFFFFFFFF : UInt64)
    else pow10 (12 - shf)) = bound
  generalize hfits : decide (price - 1 < (if ok = true then bound else 0)) = fits
  have below : ∀ limit : UInt64, price.toNat ≠ 0 →
      (price - 1 < limit ↔ price.toNat ≤ limit.toNat) := by
    intro limit nz
    have le : (1 : UInt64) ≤ price := UInt64.le_iff_toNat_le.mpr (by
      rw [show (1 : UInt64).toNat = 1 by decide]; omega)
    rw [UInt64.lt_iff_toNat_lt, UInt64.toNat_sub_of_le _ _ le,
      show (1 : UInt64).toNat = 1 by decide]
    omega
  -- what `fits` means, for a well-formed update
  have facts : ok = true →
      (scaleE6SpecNat price.toNat expo false ≤ 1000000000000 → fits = true) ∧
      (fits = true → scaleE6SpecNat price.toNat expo false < 2 ^ 64 ∧
        (conf ≤ price → scaleE6SpecNat conf.toNat expo true < 2 ^ 64)) := by
    intro o
    obtain ⟨_, _, _, pos, hp, lo, hi⟩ := okIff.mp o
    have shift : (0 ≤ i32Val expo + 6 → i32Val expo + 6 ≤ 12 ∧
          bound.toNat = 10 ^ (12 - (i32Val expo + 6).toNat)) ∧
        (¬ 0 ≤ i32Val expo + 6 → price ≤ bound) := by
      have mag : size.toNat ≤ 18 := by
        rw [sizeNat]
        rw [val] at lo hi
        by_cases h : 2 ^ 31 ≤ expo.toNat
        · rw [ite_eq_left h] at lo hi ⊢; omega
        · rw [ite_eq_right h] at lo hi ⊢; omega
      by_cases h : 2 ^ 31 ≤ expo.toNat
      · have n : neg = true := by rw [← hneg]; exact decide_eq_true h
        have v : i32Val expo = -(size.toNat : Int) := by rw [val, sizeNat, ite_eq_left h, ite_eq_left h]; omega
        by_cases big : size > 6
        · have big' := UInt64.lt_iff_toNat_lt.mp big
          rw [show (6 : UInt64).toNat = 6 by decide] at big'
          refine ⟨fun s => absurd s (by omega), fun _ => ?_⟩
          rw [← hbound, ite_eq_left (by simp [n, big])]
          exact UInt64.le_iff_toNat_le.mpr (by
            have := price.toNat_lt
            rw [show (0xFFFFFFFFFFFFFFFF : UInt64).toNat = 2 ^ 64 - 1 by decide]
            omega)
        · have small := UInt64.le_iff_toNat_le.mp (UInt64.not_lt.mp big)
          rw [show (6 : UInt64).toNat = 6 by decide] at small
          have six : size ≤ 6 := UInt64.not_lt.mp big
          refine ⟨fun _ => ⟨by omega, ?_⟩, fun s => absurd (show 0 ≤ i32Val expo + 6 by omega) s⟩
          have k : (12 - (6 - size)).toNat = 12 - (i32Val expo + 6).toNat := by
            have a : (6 - size).toNat = 6 - size.toNat := UInt64.toNat_sub_of_le _ _ six
            rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by
              rw [a, show (12 : UInt64).toNat = 12 by decide]; omega)), a,
              show (12 : UInt64).toNat = 12 by decide]
            omega
          rw [← hbound, ite_eq_right (by simp [n, big]), ← hshift, ite_eq_left n, ite_eq_right big]
          unfold pow10
          rw [pow10U64_toNat (by rw [k]; omega), k]
      · have n : neg = false := by rw [← hneg]; exact decide_eq_false h
        have v : i32Val expo = (size.toNat : Int) := by rw [val, sizeNat, ite_eq_right h, ite_eq_right h]
        have six : size.toNat ≤ 6 := by omega
        refine ⟨fun _ => ⟨by omega, ?_⟩, fun s => absurd (show 0 ≤ i32Val expo + 6 by omega) s⟩
        have k : (12 - (6 + size)).toNat = 12 - (i32Val expo + 6).toNat := by
          have a : (6 + size).toNat = 6 + size.toNat := by
            rw [UInt64.toNat_add, show (6 : UInt64).toNat = 6 by decide, Nat.mod_eq_of_lt (by omega)]
          rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by
            rw [a, show (12 : UInt64).toNat = 12 by decide]; omega)), a,
            show (12 : UInt64).toNat = 12 by decide]
          omega
        rw [← hbound, ite_eq_right (by simp [n]), ← hshift, ite_eq_right (by simp [n])]
        unfold pow10
        rw [pow10U64_toNat (by rw [k]; omega), k]
    have pz : price.toNat ≠ 0 := by omega
    have bounded : price ≤ bound → ∀ c : UInt64, c ≤ price →
        scaleE6SpecNat price.toNat expo false < 2 ^ 64 ∧ scaleE6SpecNat c.toNat expo true < 2 ^ 64 := by
      intro a c le
      have f := shift_facts (conf := c.toNat) (expo := expo) hp
      dsimp only at f
      refine f.2 (UInt64.le_iff_toNat_le.mp le) fun s => ?_
      obtain ⟨small, b⟩ := shift.1 s
      exact ⟨small, b ▸ UInt64.le_iff_toNat_le.mp a⟩
    constructor
    · intro m
      have f := shift_facts (conf := 0) (expo := expo) hp
      dsimp only at f
      obtain ⟨pb, _⟩ := f.1 m (by rw [spec_zero]; exact Nat.zero_le _)
      have a : price ≤ bound := by
        by_cases s : 0 ≤ i32Val expo + 6
        · obtain ⟨le, b⟩ := shift.1 s
          exact UInt64.le_iff_toNat_le.mpr (b ▸ pb s le)
        · exact shift.2 s
      rw [← hfits, ite_eq_left o]
      exact decide_eq_true ((below _ pz).mpr (UInt64.le_iff_toNat_le.mp a))
    · intro t
      rw [← hfits, ite_eq_left o, decide_eq_true_eq, below _ pz] at t
      have a : price ≤ bound := UInt64.le_iff_toNat_le.mpr t
      exact ⟨(bounded a 0 (UInt64.le_iff_toNat_le.mpr (by rw [UInt64.toNat_zero]; omega))).1,
        fun c => (bounded a conf c).2⟩
  have noFit : fits = true → ok = true := by
    intro t
    cases o : ok
    · rw [← hfits, o, decide_eq_true_eq] at t
      simp only [Bool.false_eq_true, ↓reduceIte] at t
      have := UInt64.lt_iff_toNat_lt.mp t
      rw [UInt64.toNat_zero] at this
      omega
    · rfl
  have pv : scaleE6SpecNat (if fits = true then price else 0).toNat expo false < 2 ^ 64 := by
    cases h : fits
    · simp [spec_zero]
    · exact ((facts (noFit h)).2 h).1
  have cv : scaleE6SpecNat (if conf ≤ price then (if fits = true then conf else 0) else 0).toNat expo true
      < 2 ^ 64 := by
    by_cases c : conf ≤ price
    · rw [ite_eq_left c]
      cases h : fits
      · simp [spec_zero]
      · exact ((facts (noFit h)).2 h).2 c
    · simp [c, spec_zero]
  rw [scaleE6Shared_eval, scaleE6_eval pv]
  dsimp only
  rw [scaleE6Shared_eval, scaleE6_eval cv]
  refine ⟨_, rfl, ⟨okIff, fun _ => datedIff, fun _ => ⟨rfl, rfl⟩, fun w => ?_, fun w u => ?_, fun w => ?_,
    fun w zero narrow => ?_⟩⟩
  · have o := okIff.mpr w
    cases h : fits
    · simp only [Bool.false_eq_true, ↓reduceIte, UInt64.toNat_zero, spec_zero]
      refine ⟨fun p => absurd p.1 (Nat.lt_irrefl 0), fun p => ?_⟩
      rw [(facts o).1 p.2] at h
      cases h
    · simp only [↓reduceIte, toNat_ofNat_lt ((facts o).2 h).1]
  · have o := okIff.mpr w
    have h := (facts o).1 u.2
    have pe := toNat_ofNat_lt ((facts o).2 h).1
    have f := shift_facts (conf := conf.toNat) (expo := expo) w.2.2.2.2.1
    dsimp only at f
    have raw := fun c => (f.1 u.2 c).2
    simp only [h, ↓reduceIte, pe, true_and]
    by_cases c : conf ≤ price
    · rw [ite_eq_left c, ite_eq_left c, toNat_ofNat_lt (((facts o).2 h).2 c)]
      exact ⟨fun _ => rfl, id⟩
    · refine ⟨fun le => absurd (UInt64.le_iff_toNat_le.mpr (raw le)) c, fun _ => ?_⟩
      have := u.2
      rw [ite_eq_right c, show WIDE.toNat = 2 ^ 64 - 1 by decide]
      omega
  · have o := okIff.mpr w
    exact tiny_iff (facts o).1 (fun h => ((facts o).2 h).1) (fun h => by rw [ite_eq_left h])
  · have o := okIff.mpr w
    have h := (facts o).1 (by omega)
    have c : conf ≤ price := UInt64.le_iff_toNat_le.mpr narrow
    simp only [h, c, ↓reduceIte, toNat_ofNat_lt (((facts o).2 h).2 c)]
    exact ceil_le_one w.2.2.2.1 zero narrow

end Percolator.Oracles.Proofs.AdapterRead
