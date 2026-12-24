import Percolator.Core.Proofs.MarginTight

/-! # 4d: how long a margin lasts -/
set_option autoImplicit false

namespace Percolator.Core.Proofs.Margin
open LeanSVM Percolator Percolator.Core Percolator.Core.Audit.Headline

/-! ### Five full moves against the rule of Op 2 -/

/-- One more full move, for an upper bound `a + b * m + c * m²` with `m ≤ 1500`. -/
private theorem step {x a b c m s : Nat} (small : m ≤ 1500) (hs : s = m * m) (h : x ≤ a + b * m + c * s) :
    x * (10000 + m) ≤ 10000 * a + (a + 10000 * b) * m + (b + 11500 * c) * s := by
  have cube : c * s * m ≤ c * s * 1500 := Nat.mul_le_mul_left _ small
  refine Nat.le_trans (Nat.mul_le_mul_right _ h) ?_
  have e : (a + b * m + c * s) * (10000 + m) = 10000 * a + (a + 10000 * b) * m + (b + 10000 * c) * s + c * s * m := by
    subst hs
    simp only [Nat.add_mul, Nat.mul_add, Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc]
    omega
  rw [e, Nat.add_mul b (11500 * c), Nat.add_mul b (10000 * c)]
  have : 11500 * c * s = 10000 * c * s + c * s * 1500 := by
    rw [show c * s * 1500 = 1500 * c * s by rw [Nat.mul_comm, Nat.mul_assoc], ← Nat.add_mul, ← Nat.add_mul]
  omega

/-- Five and three moves against a margin that is at least the swing of Op 2's rule. -/
private theorem rates (move mm liq : Nat) (small : move ≤ 1500)
    (rule : 5 * move + (move * move * 12 + 9999) / 10000 +
      (liq + (liq * (5 * move + (move * move * 12 + 9999) / 10000) + 9999) / 10000) ≤ mm) :
    (10000 + move) ^ 5 ≤ (10000 + mm) * 10000 ^ 4 ∧ 5 * (10000 + move) ^ 3 ≤ (50000 + 3 * mm) * 10000 ^ 2 := by
  let swing := 5 * move + (move * move * 12 + 9999) / 10000
  change swing + (liq + (liq * swing + 9999) / 10000) ≤ mm at rule
  have s : swing ≤ mm := by omega
  have ceil : move * move * 12 ≤ 10000 * ((move * move * 12 + 9999) / 10000) := by omega
  have one : 10000 + move ≤ 10000 + 1 * move + 0 * (move * move) := by omega
  have two := step small rfl one
  have three := step small rfl two
  have four := step small rfl three
  have five := step small rfl four
  have p3 : (10000 + move) ^ 3 = (10000 + move) * (10000 + move) * (10000 + move) := by
    simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul]
  have p5 : (10000 + move) ^ 5 =
      (10000 + move) * (10000 + move) * (10000 + move) * (10000 + move) * (10000 + move) := by
    simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul]
  have q : (10000 : Nat) ^ 4 = 10000000000000000 := by decide
  have q2 : (10000 : Nat) ^ 2 = 100000000 := by decide
  rw [p3, p5, q, q2]
  simp only [swing] at s
  generalize move * move = sq at *
  omega

/-! ### Any updates: the product of what each may move -/

/-- Prices that updates may give one after another. -/
def Path : List Nat → Nat → Nat → Prop
  | [], p, q => q = p
  | e :: es, p, q => ∃ p', (p' - p) + (p - p') ≤ p * e / 10000 ∧ Path es p' q

/-- The price if every update moves it up as far as it may. -/
private def top : List Nat → Nat → Nat
  | [], p => p
  | e :: es, p => top es (p + p * e / 10000)

private theorem top_path : ∀ (limits : List Nat) (p : Nat), Path limits p (top limits p) := by
  intro limits
  induction limits with
  | nil => exact fun _ => rfl
  | cons e es ih => exact fun p => ⟨p + p * e / 10000, by omega, ih _⟩

/-- Whatever the updates take is at most what the price gains if it only goes up. So funding needs no extra margin. -/
private theorem below_top : ∀ (limits : List Nat) (p q loss v : Nat), Takes limits p q loss → p ≤ v →
    q ≤ top limits v ∧ loss + v ≤ top limits v := by
  intro limits
  induction limits with
  | nil =>
    rintro p q loss v ⟨rfl, rfl⟩ le
    exact ⟨le, Nat.le_of_eq (Nat.zero_add v)⟩
  | cons e es ih =>
    rintro p q loss v ⟨p', now, rest, moved, taken, rfl, later⟩ le
    have grows : p * e / 10000 ≤ v * e / 10000 := Nat.div_le_div_right (Nat.mul_le_mul_right e le)
    obtain ⟨end_, sum⟩ := ih p' q rest (v + v * e / 10000) later (by omega)
    refine ⟨end_, ?_⟩
    change now + rest + v ≤ top es (v + v * e / 10000)
    omega

/-- The highest and the lowest factor that these updates can reach, times `10000` per update. -/
def up (limits : List Nat) : Nat := (limits.map (10000 + ·)).prod
def down (limits : List Nat) : Nat := (limits.map (10000 - ·)).prod

private theorem upper : ∀ (limits : List Nat) (p q : Nat), Path limits p q → q * 10000 ^ limits.length ≤ p * up limits
  | [], p, q, path => by
    have same : q = p := path
    simp [up, same]
  | e :: es, p, q, ⟨next, near, path⟩ => by
    have one : next * 10000 ≤ p * (10000 + e) := by
      rw [Nat.mul_add]
      omega
    have rest := upper es next q path
    calc q * 10000 ^ (e :: es).length
        = q * 10000 ^ es.length * 10000 := by rw [List.length_cons, Nat.pow_succ, Nat.mul_assoc]
      _ ≤ next * up es * 10000 := Nat.mul_le_mul_right _ rest
      _ = next * 10000 * up es := Nat.mul_right_comm ..
      _ ≤ p * (10000 + e) * up es := Nat.mul_le_mul_right _ one
      _ = p * up (e :: es) := by rw [Nat.mul_assoc]; rfl

private theorem lower : ∀ (limits : List Nat) (p q : Nat), Path limits p q → p * down limits ≤ q * 10000 ^ limits.length
  | [], p, q, path => by
    have same : q = p := path
    simp [down, same]
  | e :: es, p, q, ⟨next, near, path⟩ => by
    have one : p * (10000 - e) ≤ next * 10000 := by
      rw [Nat.mul_sub]
      omega
    have rest := lower es next q path
    calc p * down (e :: es)
        = p * (10000 - e) * down es := by rw [Nat.mul_assoc]; rfl
      _ ≤ next * 10000 * down es := Nat.mul_le_mul_right _ one
      _ = next * down es * 10000 := Nat.mul_right_comm ..
      _ ≤ q * 10000 ^ es.length * 10000 := Nat.mul_le_mul_right _ rest
      _ = q * 10000 ^ (e :: es).length := by rw [List.length_cons, Nat.pow_succ, Nat.mul_assoc]

/-- The price falls no further than it rises. -/
private theorem balance : ∀ limits : List Nat,
    down limits ≤ up limits ∧ 2 * 10000 ^ limits.length ≤ down limits + up limits
  | [] => by decide
  | e :: es => by
    obtain ⟨order, sum⟩ := balance es
    have d : down (e :: es) = (10000 - e) * down es := rfl
    have u : up (e :: es) = (10000 + e) * up es := rfl
    have le : down (e :: es) ≤ up (e :: es) := by
      rw [d, u]
      exact Nat.mul_le_mul (by omega) order
    refine ⟨le, ?_⟩
    have pow : 2 * 10000 ^ (e :: es).length = 10000 * (2 * 10000 ^ es.length) := by
      rw [List.length_cons, Nat.pow_succ, ← Nat.mul_assoc, Nat.mul_comm]
    have scaled := Nat.mul_le_mul_left 10000 sum
    rw [pow, d, u]
    by_cases small : e ≤ 10000
    · have x : (10000 - e) * down es + e * down es = 10000 * down es := by
        rw [← Nat.add_mul, Nat.sub_add_cancel small]
      have y : (10000 + e) * up es = 10000 * up es + e * up es := Nat.add_mul ..
      have z : e * down es ≤ e * up es := Nat.mul_le_mul_left _ order
      rw [Nat.mul_add] at scaled
      omega
    · have y : 2 * 10000 * up es ≤ (10000 + e) * up es := Nat.mul_le_mul_right _ (by omega)
      have z : 10000 * (down es + up es) ≤ 2 * 10000 * up es := by
        rw [Nat.mul_comm 2, Nat.mul_assoc]
        exact Nat.mul_le_mul_left _ (by omega)
      omega

/-- The price condition: at the new price, the loss and the fee fit into the margin at the old one. -/
private theorem price {limits : List Nat} {p q liq mm : Nat} (path : Path limits p q)
    (fits : up limits * (10000 + liq) ≤ (10000 + mm) * 10000 ^ limits.length) :
    ((q - p) + (p - q)) * 10000 + q * liq ≤ p * mm := by
  have high := upper limits p q path
  have low := lower limits p q path
  have sum := (balance limits).2
  have positive : 0 < 10000 ^ limits.length := Nat.pow_pos (by decide)
  generalize 10000 ^ limits.length = n at high low sum fits positive
  generalize up limits = u at high sum fits
  generalize down limits = l at low sum
  have whole : p * (u * (10000 + liq)) ≤ p * ((10000 + mm) * n) := Nat.mul_le_mul_left _ fits
  refine Nat.le_of_mul_le_mul_right (c := n) ?_ positive
  have fee : q * n * liq ≤ p * u * liq := Nat.mul_le_mul_right _ high
  have pl : p * (2 * n) ≤ p * l + p * u := by
    rw [← Nat.mul_add]
    exact Nat.mul_le_mul_left _ sum
  have expand : p * (u * (10000 + liq)) = p * u * 10000 + p * u * liq := by
    rw [← Nat.mul_assoc, Nat.mul_add]
  have target : p * ((10000 + mm) * n) = p * n * 10000 + p * mm * n := by
    rw [Nat.add_mul, Nat.mul_add, Nat.mul_comm 10000 n, ← Nat.mul_assoc p n, ← Nat.mul_assoc p mm]
  have left : (((q - p) + (p - q)) * 10000 + q * liq) * n =
      ((q * n - p * n) + (p * n - q * n)) * 10000 + q * n * liq := by
    rw [Nat.add_mul, Nat.mul_right_comm, Nat.add_mul (q - p), Nat.sub_mul, Nat.sub_mul, Nat.mul_right_comm q liq]
  have double : p * (2 * n) = p * n + p * n := by rw [Nat.two_mul, Nat.mul_add]
  rw [left]
  omega

/-- From the price condition to the money of a position, rounded as the program rounds. -/
private theorem money {p q units fee liq mm scale : Nat} (positive : 0 < scale)
    (near : ((q - p) + (p - q)) * 10000 + q * liq ≤ p * mm) (paid : fee ≤ units * q / scale * liq / 10000) :
    units * ((q - p) + (p - q)) / scale + fee ≤ (units * p + scale - 1) / scale * mm / 10000 := by
  have ceil : units * p ≤ (units * p + scale - 1) / scale * scale := by
    have whole := Nat.div_add_mod (units * p + scale - 1) scale
    have rest := Nat.mod_lt (units * p + scale - 1) positive
    rw [Nat.mul_comm scale] at whole
    omega
  generalize (units * p + scale - 1) / scale = notional at ceil ⊢
  have loss : units * ((q - p) + (p - q)) / scale * scale ≤ units * ((q - p) + (p - q)) := Nat.div_mul_le_self ..
  have at_ : units * q / scale * scale ≤ units * q := Nat.div_mul_le_self ..
  have fee10 : fee * 10000 ≤ units * q / scale * liq :=
    Nat.le_trans (Nat.mul_le_mul_right _ paid) (Nat.div_mul_le_self ..)
  generalize units * ((q - p) + (p - q)) / scale = lost at loss ⊢
  generalize units * q / scale = value at at_ fee10
  refine (Nat.le_div_iff_mul_le (by decide)).mpr (Nat.le_of_mul_le_mul_right (c := scale) ?_ positive)
  have a : lost * 10000 * scale ≤ units * (((q - p) + (p - q)) * 10000) := by
    rw [Nat.mul_right_comm, ← Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ loss
  have b : fee * 10000 * scale ≤ units * (q * liq) := by
    refine Nat.le_trans (Nat.mul_le_mul_right _ fee10) ?_
    rw [Nat.mul_right_comm, ← Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ at_
  have c : units * (((q - p) + (p - q)) * 10000) + units * (q * liq) ≤ notional * mm * scale := by
    rw [← Nat.mul_add]
    refine Nat.le_trans (Nat.mul_le_mul_left _ near) ?_
    rw [← Nat.mul_assoc, Nat.mul_right_comm notional]
    exact Nat.mul_le_mul_right _ ceil
  rw [Nat.add_mul, Nat.add_mul]
  omega

theorem outlasts (m : Rec.Market) (limits : List Nat)
    (fits : up limits * (10000 + m.liqFeeBps.toNat) ≤ (10000 + m.mmBps.toNat) * 10000 ^ limits.length) :
    Outlasts m limits := by
  intro p q loss units fee taken paid
  obtain ⟨below, sum⟩ := below_top limits p q loss p taken (Nat.le_refl p)
  have higher : units * q / POS_SCALE.toNat * m.liqFeeBps.toNat / 10000 ≤
      units * top limits p / POS_SCALE.toNat * m.liqFeeBps.toNat / 10000 :=
    Nat.div_le_div_right (Nat.mul_le_mul_right _ (Nat.div_le_div_right (Nat.mul_le_mul_left _ below)))
  have at_top : units * ((top limits p - p) + (p - top limits p)) / POS_SCALE.toNat + fee ≤
      (units * p + POS_SCALE.toNat - 1) / POS_SCALE.toNat * m.mmBps.toNat / 10000 :=
    money (by decide) (price (top_path limits p) fits) (Nat.le_trans paid higher)
  refine Nat.le_trans (Nat.add_le_add_right ?_ _) at_top
  exact Nat.div_le_div_right (Nat.mul_le_mul_left _ (by omega))

/-! ### The worst that any updates in a window can do -/

private theorem length_le_sum : ∀ l : List Nat, (∀ x ∈ l, 0 < x) → l.length ≤ l.sum
  | [], _ => Nat.zero_le _
  | x :: xs, h => by
    have := h x (List.mem_cons_self ..)
    have := length_le_sum xs fun y m => h y (List.mem_cons_of_mem _ m)
    simp only [List.length_cons, List.sum_cons]
    omega

/-- With `k` slots left, the most that updates can raise the price, times `10000 ^ k`: in each slot either half a move,
    or two slots for a full one. The pair is the value for `k` and for `k + 1`. -/
def worst (full half : Nat) : Nat → Nat × Nat
  | 0 => (1, 10000 + half)
  | k + 1 =>
    ((worst full half k).2,
      max ((worst full half k).2 * (10000 + half)) ((worst full half k).1 * (10000 + full) * 10000))

private theorem grows (full half : Nat) (k : Nat) : ∀ extra,
    (worst full half k).1 * 10000 ^ extra ≤ (worst full half (k + extra)).1
  | 0 => by simp
  | extra + 1 => by
    have one : (worst full half (k + extra)).1 * 10000 ≤ (worst full half (k + extra + 1)).1 := by
      change _ ≤ (worst full half (k + extra)).2
      cases k + extra with
      | zero =>
        change 1 * 10000 ≤ 10000 + half
        omega
      | succ j =>
        refine Nat.le_trans (Nat.mul_le_mul_left _ (Nat.le_add_right 10000 half)) ?_
        exact Nat.le_max_left ..
    rw [Nat.pow_succ, ← Nat.mul_assoc]
    exact Nat.le_trans (Nat.mul_le_mul_right _ (grows full half k extra)) one

private theorem gaps_le (full half : Nat) (lim : Nat → Nat) (next : lim 1 = half) (later : ∀ g, 2 ≤ g → lim g = full) :
    ∀ (gaps : List Nat), (∀ g ∈ gaps, 0 < g) → ∀ k, gaps.sum ≤ k →
      up (gaps.map lim) * 10000 ^ (k - gaps.length) ≤ (worst full half k).1
  | [], _, k, _ => by
    have := grows full half 0 k
    simpa [up, worst] using this
  | g :: gaps, positive, k, fits => by
    have gpos : 0 < g := positive g (List.mem_cons_self ..)
    have others : ∀ x ∈ gaps, 0 < x := fun x h => positive x (List.mem_cons_of_mem _ h)
    have sum : g + gaps.sum ≤ k := by simpa using fits
    have len := length_le_sum gaps others
    have split : up ((g :: gaps).map lim) = (10000 + lim g) * up (gaps.map lim) := rfl
    by_cases one : g = 1
    · obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
      have rest := gaps_le full half lim next later gaps others j (by omega)
      have exp : j + 1 - (g :: gaps).length = j - gaps.length := by
        simp only [List.length_cons]
        omega
      rw [split, exp, one, next, Nat.mul_assoc]
      refine Nat.le_trans (Nat.mul_le_mul_left _ rest) ?_
      rw [Nat.mul_comm]
      change _ ≤ (worst full half j).2
      cases j with
      | zero =>
        change 1 * (10000 + half) ≤ 10000 + half
        omega
      | succ i => exact Nat.le_max_left ..
    · obtain ⟨j, rfl⟩ : ∃ j, k = j + 2 := ⟨k - 2, by omega⟩
      have rest := gaps_le full half lim next later gaps others (j + 2 - g) (by omega)
      have pad : (worst full half (j + 2 - g)).1 * 10000 ^ (g - 2) ≤ (worst full half j).1 := by
        have := grows full half (j + 2 - g) (g - 2)
        rwa [show j + 2 - g + (g - 2) = j from by omega] at this
      have exp : j + 2 - (g :: gaps).length = (j + 2 - g - gaps.length) + (g - 2) + 1 := by
        simp only [List.length_cons]
        omega
      have all : up (gaps.map lim) * 10000 ^ (j + 2 - g - gaps.length) * 10000 ^ (g - 2) ≤ (worst full half j).1 :=
        Nat.le_trans (Nat.mul_le_mul_right _ rest) pad
      have shape : (10000 + full) * up (gaps.map lim) * 10000 ^ (j + 2 - g - gaps.length + (g - 2) + 1) =
          up (gaps.map lim) * 10000 ^ (j + 2 - g - gaps.length) * 10000 ^ (g - 2) * (10000 + full) * 10000 := by
        rw [Nat.pow_succ, Nat.pow_add]
        ac_rfl
      rw [split, exp, later g (by omega), shape]
      refine Nat.le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ all)) ?_
      exact Nat.le_max_right ..
  termination_by gaps => gaps.length

/-- What a window needs: the worst that it can do, and the fee, fit into the margin. -/
theorem covers_of_worst (m : Rec.Market) (slots : Nat)
    (fits : (10000 + m.maxMoveBps.toNat) * (worst m.maxMoveBps.toNat (limit m 1) (slots - 1)).1 *
      (10000 + m.liqFeeBps.toNat) ≤ (10000 + m.mmBps.toNat) * 10000 ^ slots) : Covers m slots := by
  intro gaps positive inside
  apply outlasts
  obtain ⟨k, rfl⟩ : ∃ k, slots = k + 1 := ⟨slots - 1, by omega⟩
  have bound := gaps_le m.maxMoveBps.toNat (limit m 1) (limit m) rfl
    (fun g two => by unfold limit; rw [ite_eq_right (by omega)]) gaps positive k (by omega)
  have short : gaps.length ≤ k := by
    have := length_le_sum gaps positive
    omega
  have split : up (m.maxMoveBps.toNat :: gaps.map (limit m)) =
      (10000 + m.maxMoveBps.toNat) * up (gaps.map (limit m)) := rfl
  refine Nat.le_of_mul_le_mul_right (c := 10000 ^ (k - gaps.length)) ?_ (Nat.pow_pos (by decide))
  have pow : 10000 ^ (m.maxMoveBps.toNat :: gaps.map (limit m)).length * 10000 ^ (k - gaps.length) =
      10000 ^ (k + 1) := by
    rw [← Nat.pow_add]
    congr 1
    simp only [List.length_cons, List.length_map]
    omega
  rw [split, Nat.mul_assoc (10000 + m.mmBps.toNat), pow]
  refine Nat.le_trans ?_ fits
  have := Nat.mul_le_mul_right (10000 + m.liqFeeBps.toNat)
    (Nat.mul_le_mul_left (10000 + m.maxMoveBps.toNat) bound)
  refine Nat.le_trans (Nat.le_of_eq ?_) this
  ac_rfl

/-! ### A simple condition for any number of slots -/

/-- A price that rose by `k` moves of `move / base`, taken back by `k` moves at once, has not grown. -/
private theorem undone (base move : Nat) : ∀ k, (base + move) ^ k * (base - k * move) ≤ base ^ (k + 1) := by
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    have one : (base + move) * (base - (k + 1) * move) ≤ (base - k * move) * base := by
      rw [Nat.add_mul k, Nat.one_mul]
      by_cases over : base ≤ k * move + move
      · rw [Nat.sub_eq_zero_of_le over]
        omega
      obtain ⟨rest, eq⟩ : ∃ rest, base = k * move + move + rest := ⟨base - (k * move + move), by omega⟩
      have left : base - (k * move + move) = rest := by omega
      have right : base - k * move = rest + move := by omega
      rw [left, right, Nat.add_mul, Nat.add_mul, Nat.mul_comm rest base]
      have : move * rest ≤ move * base := Nat.mul_le_mul_left _ (by omega)
      omega
    calc (base + move) ^ (k + 1) * (base - (k + 1) * move)
        = (base + move) ^ k * ((base + move) * (base - (k + 1) * move)) := by rw [Nat.pow_succ, Nat.mul_assoc]
      _ ≤ (base + move) ^ k * ((base - k * move) * base) := Nat.mul_le_mul_left _ one
      _ = (base + move) ^ k * (base - k * move) * base := (Nat.mul_assoc ..).symm
      _ ≤ base ^ (k + 1) * base := Nat.mul_le_mul_right _ ih
      _ = base ^ (k + 1 + 1) := (Nat.pow_succ ..).symm

private theorem within (base move n room : Nat) (positive : 0 < base)
    (fits : n * move * (10000 + room) ≤ room * base) : (base + move) ^ n * 10000 ≤ (10000 + room) * base ^ n := by
  have back : base * 10000 ≤ (base - n * move) * (10000 + room) := by
    rw [Nat.sub_mul, Nat.mul_add base 10000 room]
    have : room * base = base * room := Nat.mul_comm ..
    omega
  have all : (base + move) ^ n * 10000 * base ≤ (10000 + room) * base ^ n * base := by
    calc (base + move) ^ n * 10000 * base
        = (base + move) ^ n * (base * 10000) := by rw [Nat.mul_assoc, Nat.mul_comm 10000]
      _ ≤ (base + move) ^ n * ((base - n * move) * (10000 + room)) := Nat.mul_le_mul_left _ back
      _ = (base + move) ^ n * (base - n * move) * (10000 + room) := (Nat.mul_assoc ..).symm
      _ ≤ base ^ (n + 1) * (10000 + room) := Nat.mul_le_mul_right _ (undone base move n)
      _ = (10000 + room) * base ^ n * base := by rw [Nat.pow_succ, Nat.mul_comm, Nat.mul_assoc]
  exact Nat.le_of_mul_le_mul_right all positive

/-- Half moves bound the worst: a full move is not more than two moves of exactly half the size. -/
private theorem worst_le (full half : Nat) (small : 2 * half ≤ full) : ∀ k,
    (worst full half k).1 * 2 ^ k ≤ (20000 + full) ^ k ∧ (worst full half k).2 * 2 ^ (k + 1) ≤ (20000 + full) ^ (k + 1)
  | 0 => by
    refine ⟨by simp [worst], ?_⟩
    change (10000 + half) * 2 ^ 1 ≤ (20000 + full) ^ 1
    rw [Nat.pow_one, Nat.pow_one]
    omega
  | k + 1 => by
    obtain ⟨a, b⟩ := worst_le full half small k
    refine ⟨b, ?_⟩
    change max _ _ * 2 ^ (k + 1 + 1) ≤ _
    rw [Nat.max_def]
    split
    · have two : (10000 + full) * 10000 * (2 * 2) ≤ (20000 + full) * (20000 + full) := by
        rw [Nat.add_mul 20000, Nat.mul_add 20000, Nat.mul_add full]
        omega
      calc (worst full half k).1 * (10000 + full) * 10000 * 2 ^ (k + 1 + 1)
          = (worst full half k).1 * 2 ^ k * ((10000 + full) * 10000 * (2 * 2)) := by
            rw [Nat.pow_succ, Nat.pow_succ]
            ac_rfl
        _ ≤ (20000 + full) ^ k * ((20000 + full) * (20000 + full)) := Nat.mul_le_mul a two
        _ = (20000 + full) ^ (k + 1 + 1) := by rw [Nat.pow_succ, Nat.pow_succ, Nat.mul_assoc]
    · have one : (10000 + half) * 2 ≤ 20000 + full := by omega
      calc (worst full half k).2 * (10000 + half) * 2 ^ (k + 1 + 1)
          = (worst full half k).2 * 2 ^ (k + 1) * ((10000 + half) * 2) := by
            rw [Nat.pow_succ 2 (k + 1)]
            ac_rfl
        _ ≤ (20000 + full) ^ (k + 1) * (20000 + full) := Nat.mul_le_mul b one
        _ = (20000 + full) ^ (k + 1 + 1) := (Nat.pow_succ ..).symm

private theorem covers_simple (m : Rec.Market) (slots room : Nat) (rounds : m.maxMoveBps.toNat ≠ 1)
    (fee : (10000 + room) * (10000 + m.liqFeeBps.toNat) ≤ (10000 + m.mmBps.toNat) * 10000)
    (fits : (slots + 1) * m.maxMoveBps.toNat * (10000 + room) ≤ room * 20000) : Covers m slots := by
  cases slots with
  | zero => exact fun _ _ inside => absurd inside (Nat.not_lt_zero _)
  | succ k =>
    apply covers_of_worst
    rw [Nat.add_sub_cancel]
    have half : 2 * limit m 1 ≤ m.maxMoveBps.toNat := by
      unfold limit
      split <;> omega
    have bound := (worst_le m.maxMoveBps.toNat (limit m 1) half k).1
    generalize (worst m.maxMoveBps.toNat (limit m 1) k).1 = w at bound ⊢
    generalize m.maxMoveBps.toNat = full at fits bound ⊢
    have first : (10000 + full) * (2 * 2) * 10000 ≤ (20000 + full) * (20000 + full) := by
      rw [Nat.add_mul 20000, Nat.mul_add 20000, Nat.mul_add full]
      omega
    have simple := within 20000 full (k + 1 + 1) room (by decide) fits
    have pow : (20000 : Nat) ^ (k + 1 + 1) = 10000 ^ (k + 1 + 1) * 2 ^ (k + 1 + 1) := by rw [← Nat.mul_pow]
    have two : (2 : Nat) ^ (k + 1 + 1) = 2 ^ k * (2 * 2) := by rw [Nat.pow_succ, Nat.pow_succ, Nat.mul_assoc]
    have price : (10000 + full) * w * 10000 ≤ (10000 + room) * 10000 ^ (k + 1) := by
      refine Nat.le_of_mul_le_mul_right (c := 2 ^ (k + 1 + 1) * 10000) ?_
        (Nat.mul_pos (Nat.pow_pos (by decide)) (by decide))
      have left : (10000 + full) * w * 10000 * (2 ^ (k + 1 + 1) * 10000) ≤
          (20000 + full) ^ (k + 1 + 1) * 10000 := by
        have both := Nat.mul_le_mul bound first
        have shape : (10000 + full) * w * 10000 * (2 ^ (k + 1 + 1) * 10000) =
            w * 2 ^ k * ((10000 + full) * (2 * 2) * 10000) * 10000 := by
          rw [two]
          ac_rfl
        have power : (20000 + full) ^ k * ((20000 + full) * (20000 + full)) = (20000 + full) ^ (k + 1 + 1) := by
          rw [Nat.pow_succ, Nat.pow_succ, Nat.mul_assoc]
        rw [shape, ← power]
        exact Nat.mul_le_mul_right _ both
      refine Nat.le_trans left (Nat.le_trans simple (Nat.le_of_eq ?_))
      rw [pow, Nat.pow_succ 10000 (k + 1)]
      ac_rfl
    refine Nat.le_of_mul_le_mul_right (c := 10000) ?_ (by decide)
    calc (10000 + full) * w * (10000 + m.liqFeeBps.toNat) * 10000
        = (10000 + full) * w * 10000 * (10000 + m.liqFeeBps.toNat) := Nat.mul_right_comm ..
      _ ≤ (10000 + room) * 10000 ^ (k + 1) * (10000 + m.liqFeeBps.toNat) := Nat.mul_le_mul_right _ price
      _ = (10000 + room) * (10000 + m.liqFeeBps.toNat) * 10000 ^ (k + 1) := Nat.mul_right_comm ..
      _ ≤ (10000 + m.mmBps.toNat) * 10000 * 10000 ^ (k + 1) := Nat.mul_le_mul_right _ fee
      _ = (10000 + m.mmBps.toNat) * 10000 ^ (k + 1) * 10000 := Nat.mul_right_comm ..

/-! ### 4d whole -/

private theorem window (m : Rec.Market) (slots move : Nat) (margin : m.mmBps = 1000) (fee : m.liqFeeBps = 50)
    (is : m.maxMoveBps.toNat = move)
    (exact : (10000 + move) * (worst move (move / 2) (slots - 1)).1 * 10050 ≤ 11000 * 10000 ^ slots)
    (rounds : 1 < move) : Covers m slots := by
  apply covers_of_worst
  have half : limit m 1 = move / 2 := by
    unfold limit
    rw [is, ite_eq_left ⟨rfl, rounds⟩]
  rw [is, half, margin, fee]
  exact exact

theorem marginCoversMoves : MarginCoversMoves := by
  intro m
  refine ⟨fun ⟨small, rule⟩ => ?_, covers_simple m, fun margin fee => ?_⟩
  · let move := m.maxMoveBps.toNat
    let liq := m.liqFeeBps.toNat
    let mm := m.mmBps.toNat
    let swing := 5 * move + (move * move * 12 + 9999) / 10000
    have rule : swing + (liq + (liq * swing + 9999) / 10000) ≤ mm := by
      have square : ∀ x : Nat, 12 * x ^ 2 = x * x * 12 := fun x => by rw [Nat.pow_two, Nat.mul_comm]
      have up : ∀ x, Audit.divUp x 10000 = (x + 9999) / 10000 := fun x => by
        unfold Audit.divUp
        split <;> omega
      simp only [Audit.CoversFiveMoves, up, square] at rule
      simp only [swing, move, liq, mm]
      omega
    have five := (rates move swing 0 small (by omega)).1
    have three := (rates move mm liq small rule).2
    refine ⟨outlasts m _ ?_, three⟩
    have factor : up (List.replicate 5 move) = (10000 + move) ^ 5 := by
      simp only [up, List.map_replicate, List.prod_replicate_nat]
    rw [factor, List.length_replicate]
    have fees : (10000 + swing) * (10000 + liq) ≤ (10000 + mm) * 10000 := by
      have up_ : liq * swing ≤ 10000 * ((liq * swing + 9999) / 10000) := by omega
      have sum : swing + liq + (liq * swing + 9999) / 10000 ≤ mm := by omega
      have scaled := Nat.mul_le_mul_left 10000 sum
      have e : (10000 + swing) * (10000 + liq) = 10000 * 10000 + 10000 * liq + 10000 * swing + liq * swing := by
        rw [Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.mul_comm swing 10000, Nat.mul_comm swing liq]
        omega
      have f : (10000 + mm) * 10000 = 10000 * 10000 + 10000 * mm := by rw [Nat.add_mul, Nat.mul_comm mm]
      rw [Nat.mul_add, Nat.mul_add] at scaled
      omega
    calc (10000 + move) ^ 5 * (10000 + liq)
        ≤ (10000 + swing) * 10000 ^ 4 * (10000 + liq) := Nat.mul_le_mul_right _ five
      _ = (10000 + swing) * (10000 + liq) * 10000 ^ 4 := Nat.mul_right_comm ..
      _ ≤ (10000 + mm) * 10000 * 10000 ^ 4 := Nat.mul_le_mul_right _ fees
      _ = (10000 + mm) * 10000 ^ 5 := by rw [Nat.pow_succ 10000 4, Nat.mul_assoc, Nat.mul_comm 10000]
  · have tight := MarginTight.not_covers m margin fee
    refine ⟨fun is => ⟨?_, tight.1 is⟩, fun is => ⟨?_, tight.2.1 is⟩, fun is => ⟨?_, tight.2.2.1 is⟩,
      fun is => ⟨?_, tight.2.2.2 is⟩⟩
    · exact window m 71 25 margin fee (by rw [is]; rfl) (by decide +kernel) (by decide)
    · exact window m 89 20 margin fee (by rw [is]; rfl) (by decide +kernel) (by decide)
    · exact window m 149 12 margin fee (by rw [is]; rfl) (by decide +kernel) (by decide)
    · exact window m 224 8 margin fee (by rw [is]; rfl) (by decide +kernel) (by decide)

end Percolator.Core.Proofs.Margin
