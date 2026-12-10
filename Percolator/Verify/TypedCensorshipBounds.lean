import Percolator.Verify.TypedKernelSpecs
import Percolator.Verify.TypedOracleAdapterSpecs
import Percolator.Verify.TypedAdlSafety
import LeanSVM.Verify.UInt64ArithAuto
open LeanSVM.AccountView (dataPtr)

namespace Percolator.Verify.TypedCensorshipBounds

open LeanSVM LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Verify.MathAuto Percolator

/-! ## A.1  Model of the compiled speed limit -/

def D : Nat := 10000
theorem D_pos : 0 < D := by decide

def effMove (m cur last : Nat) : Nat := if cur = last + 1 ∧ 1 < m then m / 2 else m
def absd (p q : Nat) : Nat := if q ≥ p then q - p else p - q
def Within (p q e : Nat) : Prop := absd p q ≤ p * e / D

private theorem stepRatio {p q e : Nat} (h : Within p q e) : p * (D - e) ≤ q * D ∧ q * D ≤ p * (D + e) := by
  have bound := (Nat.le_div_iff_mul_le D_pos).mp h
  unfold absd at bound
  rw [Nat.mul_sub, Nat.mul_add]
  split at bound <;> rw [Nat.sub_mul] at bound
  · have := Nat.mul_le_mul_right D (show p ≤ q by omega)
    omega
  · have := Nat.mul_le_mul_right D (show q ≤ p by omega)
    omega

inductive Reach (m E : Nat) : Nat → Nat → Nat → Prop
  | done (s p : Nat) : Reach m E s p p
  | step (s s' p p' q : Nat) : s < s' → s' ≤ E → Within p p' (effMove m s' s) → Reach m E s' p' q → Reach m E s p q

def LegalWindow (m last t K p q : Nat) : Prop :=
  q = p ∨ ∃ s₀ p₁, t ≤ s₀ ∧ s₀ < t + K ∧ Within p p₁ (effMove m s₀ last) ∧ Reach m (t + K - 1) s₀ p₁ q

def hMove (m : Nat) : Nat := effMove m 1 0
theorem effMove_dt1 (m s : Nat) : effMove m (s + 1) s = hMove m := by simp [hMove, effMove]
theorem effMove_ge2 (m s s' : Nat) (h : s + 2 ≤ s') : effMove m s' s = m := by
  simp [effMove, show s' ≠ s + 1 by omega]

def pairN (m : Nat) : Nat → Nat × Nat
  | 0 => (1, D + hMove m)
  | r + 1 => ((pairN m r).2, max ((pairN m r).2 * (D + hMove m)) ((pairN m r).1 * (D + m) * D))
def Nb (m r : Nat) : Nat := (pairN m r).1

def pairL (m : Nat) : Nat → Nat × Nat
  | 0 => (1, D - hMove m)
  | r + 1 => ((pairL m r).2, min ((pairL m r).2 * (D - hMove m)) ((pairL m r).1 * (D - m) * D))
def Lo (m r : Nat) : Nat := (pairL m r).1

private theorem Nb_step1 (m : Nat) : ∀ r, Nb m r * (D + hMove m) ≤ Nb m (r + 1)
  | 0 => Nat.le_of_eq (Nat.one_mul _)
  | _+1 => Nat.le_max_left ..
private theorem Lo_step1 (m : Nat) : ∀ r, Lo m (r + 1) ≤ Lo m r * (D - hMove m)
  | 0 => Nat.le_of_eq (Nat.one_mul _).symm
  | _+1 => Nat.min_le_left ..

private theorem padding (m a : Nat) : ∀ k,
    Lo m (a+k) ≤ Lo m a * D^k ∧ Nb m a * D^k ≤ Nb m (a+k)
  | 0 => by simp
  | k+1 => by
    obtain ⟨lo, hi⟩ := padding m a k
    rw [Nat.pow_succ, ← Nat.mul_assoc, ← Nat.mul_assoc]
    exact ⟨Nat.le_trans (Lo_step1 m _) (Nat.mul_le_mul lo (Nat.sub_le ..)),
      Nat.le_trans (Nat.mul_le_mul hi (Nat.le_add_right ..)) (Nb_step1 m _)⟩

/-- Compose price-ratio inequalities without dividing by a price. -/
private theorem composeRatio {a b c x y z w : Nat} (ab : a * x ≤ b * y) (bc : b * z ≤ c * w) :
    a * (x * z) ≤ c * (y * w) := by
  have h := Nat.mul_le_mul_right z ab
  have k := Nat.mul_le_mul_right y bc
  simp only [Nat.mul_comm, Nat.mul_left_comm] at *
  omega

private def Band (m r p q : Nat) := p * Lo m r ≤ q * D^r ∧ q * D^r ≤ p * Nb m r

private theorem padBand {m r p q : Nat} (b : Band m r p q) (k : Nat) : Band m (r+k) p q := by
  unfold Band
  rw [Nat.pow_add, ← Nat.mul_assoc]
  constructor
  · exact Nat.le_trans (Nat.mul_le_mul_left _ (padding m r k).1) (by
      simpa [Nat.mul_assoc] using Nat.mul_le_mul_right (D^k) b.1)
  · exact Nat.le_trans (Nat.mul_le_mul_right _ b.2) (by
      simpa [Nat.mul_assoc] using Nat.mul_le_mul_left p (padding m r k).2)

private theorem reachBand {m E s p q : Nat} (run : Reach m E s p q) {r : Nat} (hr : E = s+r) : Band m r p q := by
  induction run generalizing r with
  | done s p =>
    simpa only [Nat.zero_add] using padBand (m := m) (r := 0) (p := p) (q := p) (by simp [Band, Lo, Nb, pairL, pairN]) r
  | step s s' p p' q _ _ hw _ ih =>
    generalize hn : E - s' = n
    have rest := ih (r := n) (by omega)
    by_cases one : s' = s+1
    · rw [one, effMove_dt1] at hw
      obtain rfl : r = n+1 := by omega
      have lo := composeRatio (stepRatio hw).1 rest.1
      have hi := composeRatio rest.2 (stepRatio hw).2
      exact ⟨Nat.le_trans (Nat.mul_le_mul_left p (Lo_step1 m n)) (by simpa [Nat.pow_succ, Nat.mul_comm] using lo),
        Nat.le_trans (by simpa only [Nat.pow_succ] using hi) (Nat.mul_le_mul_left p (Nb_step1 m n))⟩
    · rw [effMove_ge2 m s s' (by omega)] at hw
      generalize hk : r-n-2 = k
      have len : r = n+k+2 := by omega
      have padded := padBand rest k
      rw [len]
      have lo := Nat.mul_le_mul_right D (composeRatio (stepRatio hw).1 padded.1)
      have hi := Nat.mul_le_mul_right D (composeRatio padded.2 (stepRatio hw).2)
      constructor
      · exact Nat.le_trans (Nat.mul_le_mul_left p (Nat.min_le_right ..)) (by
          simpa [Lo, Nat.pow_succ, Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] using lo)
      · exact Nat.le_trans (by simpa [Nb, Nat.pow_succ, Nat.mul_assoc] using hi)
          (Nat.mul_le_mul_left p (Nat.le_max_right ..))

private theorem windowBand {m last t K p q : Nat} (hl : last+2 ≤ t) (hK : 1 ≤ K) (hw : LegalWindow m last t K p q) :
    p * ((D-m) * Lo m (K-1)) ≤ q * D^K ∧ q * D^K ≤ p * ((D+m) * Nb m (K-1)) := by
  obtain ⟨k, rfl⟩ : ∃ k, K = k+1 := ⟨K-1, by omega⟩
  simp only [Nat.add_sub_cancel, Nat.pow_succ]
  obtain ⟨start, price, _, _, first, rest⟩ := Or.elim (Or.symm hw) id (fun same => by
    subst q
    exact ⟨t, p, Nat.le_refl _, by omega, by simp [Within, absd], Reach.done t p⟩)
  rw [effMove_ge2 m last start (by omega)] at first
  have band := reachBand rest (r := t+k-start) (by omega)
  have step := padBand band (k-(t+k-start))
  rw [show t+k-start+(k-(t+k-start)) = k by omega] at step
  exact ⟨by simpa only [Nat.mul_comm D] using composeRatio (stepRatio first).1 step.1,
    by simpa only [Nat.mul_comm (Nb m k)] using composeRatio step.2 (stepRatio first).2⟩

open Percolator.Verify.TypedAdlSafety (ceilDivN le_ceilDivN_mul)

theorem ratio_preserved_close (a b oi rm qq rr : Nat) (hoi : 0 < oi)
    (h0 : a * rm ≤ b * oi) (hc : oi * rr ≤ qq * rm) : a * rr ≤ b * qq := by
  refine Nat.le_of_mul_le_mul_right (c := oi) ?_ hoi
  have left := Nat.mul_le_mul_left a hc
  have right := Nat.mul_le_mul_left qq h0
  simp only [Nat.mul_comm, Nat.mul_left_comm] at *
  omega

theorem surv_arith {PS qty p q eq₀ liqFee mm liq X R Lw : Nat}
    (hPS : 0 < PS) (hX : 0 < X) (hmm : mm ≤ D) (hliq : liq ≤ D) (hUpW : q * X ≤ p * R) (hDnW : p * Lw ≤ q * X)
    (hUp : R * (D + liq) ≤ X * (D + mm)) (hDn : X * (D - mm) ≤ Lw * (D - liq))
    (hMm : ceilDivN (qty * p) PS * mm / D ≤ eq₀) (hFee : liqFee ≤ (qty * q / PS * liq) / D) :
    qty * absd p q / PS + liqFee ≤ eq₀ := by
  have price : absd p q * D + q * liq ≤ p * mm := by
    unfold absd
    split
    · have le := Nat.mul_le_mul_right D (show p ≤ q by omega)
      have up : (D+liq) * q ≤ (D+mm) * p := ratio_preserved_close _ _ _ _ _ _ hX
        (by simpa only [Nat.mul_comm] using hUp) (by simpa only [Nat.mul_comm] using hUpW)
      simp only [Nat.add_mul] at up
      rw [Nat.sub_mul]
      simp only [Nat.mul_comm] at up le ⊢
      omega
    · have dn := ratio_preserved_close _ _ _ _ _ _ hX hDnW (by simpa only [Nat.mul_comm Lw] using hDn)
      have le := Nat.mul_le_mul_right D (show q ≤ p by omega)
      have hp := Nat.mul_le_mul_left p hmm
      have hq := Nat.mul_le_mul_left q hliq
      simp only [Nat.sub_mul, Nat.mul_sub] at *
      omega
  have loss := Nat.mul_le_mul_right D (Nat.div_mul_le_self (qty * absd p q) PS)
  have fee := Nat.mul_le_mul_right PS ((Nat.le_div_iff_mul_le D_pos).mp hFee)
  have gross := Nat.mul_le_mul_right liq (Nat.div_mul_le_self (qty*q) PS)
  have cap := Nat.mul_le_mul_left qty price
  have ceil := Nat.mul_le_mul_right mm (le_ceilDivN_mul (x := qty*p) hPS)
  refine Nat.le_trans ?_ hMm
  apply (Nat.le_div_iff_mul_le D_pos).mpr
  refine Nat.le_of_mul_le_mul_right (c := PS) ?_ hPS
  simp only [Nat.mul_add, Nat.mul_comm, Nat.mul_left_comm] at *
  omega

theorem window_survival {m last t K p q qty PS eq₀ liqFee mm liq : Nat}
    (hm : m ≤ D) (hPS : 0 < PS) (hmm : mm ≤ D) (hliq : liq ≤ D) (hl : last + 2 ≤ t) (hK : 1 ≤ K)
    (hW : LegalWindow m last t K p q) (hUp : (D + m) * Nb m (K - 1) * (D + liq) ≤ D ^ K * (D + mm))
    (hDn : D ^ K * (D - mm) ≤ (D - m) * Lo m (K - 1) * (D - liq))
    (hMm : ceilDivN (qty * p) PS * mm / D ≤ eq₀) (hFee : liqFee ≤ (qty * q / PS * liq) / D) :
    qty * absd p q / PS + liqFee ≤ eq₀ :=
  let _ := hm
  surv_arith (R := (D + m) * Nb m (K - 1)) (Lw := (D - m) * Lo m (K - 1)) hPS
    (Nat.pow_pos D_pos) hmm hliq (windowBand hl hK hW).2 (windowBand hl hK hW).1 hUp hDn hMm hFee

private theorem safeSchedule (m K : Nat)
    (bounds : m ≤ D ∧ 1 ≤ K ∧ (D + m) * Nb m (K - 1) * (D + 50) ≤ D^K * (D + 1000) ∧
      D^K * (D - 1000) ≤ (D - m) * Lo m (K - 1) * (D - 50))
    {last t p q qty PS eq₀ liqFee : Nat} (hPS : 0 < PS) (hl : last + 2 ≤ t) (hW : LegalWindow m last t K p q)
    (hMm : ceilDivN (qty*p) PS * 1000 / D ≤ eq₀) (hFee : liqFee ≤ (qty*q / PS * 50) / D) :
    qty * absd p q / PS + liqFee ≤ eq₀ :=
  window_survival bounds.1 hPS (by decide) (by decide) hl bounds.2.1 hW bounds.2.2.1 bounds.2.2.2 hMm hFee

theorem censorship_schedule_m25_exact : type_of% (@safeSchedule 25 71 (by decide +kernel)) :=
  @safeSchedule 25 71 (by decide +kernel)
theorem censorship_schedule_m20_exact : type_of% (@safeSchedule 20 89 (by decide +kernel)) :=
  @safeSchedule 20 89 (by decide +kernel)
theorem censorship_schedule_m12_exact : type_of% (@safeSchedule 12 149 (by decide +kernel)) :=
  @safeSchedule 12 149 (by decide +kernel)
theorem censorship_schedule_m8_exact : type_of% (@safeSchedule 8 224 (by decide +kernel)) :=
  @safeSchedule 8 224 (by decide +kernel)

theorem dp_eq_closed_form : Nb 25 70 = ((D + 25) * D) ^ 35 ∧ Nb 25 71 = ((D + 25) * D) ^ 35 * (D + 12) ∧
    Nb 20 88 = (D + 10) ^ 88 ∧ Nb 12 148 = (D + 6) ^ 148 ∧ Nb 8 223 = (D + 4) ^ 223 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

/-! ## A.6  Tightness: an explicit legal schedule breaking `K + 1` -/

def climbE (m g : Nat) : Nat := effMove m g 0
def climb (m : Nat) : List Nat → Nat → Nat
  | [], p => p | g :: gs, p => climb m gs (p + p * climbE m g / D)

theorem reach_climb (m E : Nat) : ∀ (gs : List Nat) (s p : Nat), (∀ g ∈ gs, 1 ≤ g) →
    s + gs.sum ≤ E → Reach m E s p (climb m gs p)
  | [], s, p, _, _ => Reach.done s p
  | g :: gs, s, p, hg, hs => by
    have hg1 := hg g (List.mem_cons_self ..)
    have hsum : (g :: gs).sum = g + gs.sum := List.sum_cons
    refine Reach.step s (s + g) p (p + p * climbE m g / D) _ (by omega) (by omega) ?_
      (reach_climb m E gs (s + g) _ (fun x hx => hg x (List.mem_cons_of_mem _ hx)) (by omega))
    simp [climbE, effMove, Within, absd]

theorem window_of_climb {m last t K p : Nat} (gs : List Nat) (hgs : ∀ g ∈ gs, 1 ≤ g)
    (hsum : gs.sum + 1 ≤ K) (hl : last + 2 ≤ t) : LegalWindow m last t K p (climb m (2 :: gs) p) := by
  refine Or.inr ⟨t, p + p * climbE m 2 / D, Nat.le_refl _, by omega, ?_,
    reach_climb m (t + K - 1) gs t _ hgs (by omega)⟩
  have : ¬ (t = last + 1 ∧ 1 < m) := by omega
  simp [climbE, effMove, this, Within, absd]

private theorem breaksWindow (m K : Nat) (gs : List Nat)
    (valid : ∀ a ∈ gs, 1 ≤ a := by
      simp only [List.mem_append, List.mem_replicate, List.mem_singleton]
      omega)
    (fits : gs.sum + 1 ≤ K := by decide +kernel)
    (loss : ceilDivN (1 * 100000000000) 1 * 1000 / D <
      1 * absd 100000000000 (climb m (2 :: gs) 100000000000) / 1 +
      (1 * climb m (2 :: gs) 100000000000 / 1 * 50) / D := by decide +kernel) :
    LegalWindow m 0 2 K 100000000000 (climb m (2 :: gs) 100000000000) ∧
    ceilDivN (1 * 100000000000) 1 * 1000 / D < 1 * absd 100000000000 (climb m (2 :: gs) 100000000000) / 1 +
      (1 * climb m (2 :: gs) 100000000000 / 1 * 50) / D :=
  ⟨window_of_climb _ valid fits (by decide), loss⟩

theorem censorship_schedule_m25_tight : type_of% (breaksWindow 25 72 (List.replicate 35 2 ++ [1])) :=
  breaksWindow 25 72 (List.replicate 35 2 ++ [1])
theorem censorship_schedule_m20_tight : type_of% (breaksWindow 20 90 (List.replicate 89 1)) :=
  breaksWindow 20 90 (List.replicate 89 1)
theorem censorship_schedule_m12_tight : type_of% (breaksWindow 12 150 (List.replicate 149 1)) :=
  breaksWindow 12 150 (List.replicate 149 1)
theorem censorship_schedule_m8_tight : type_of% (breaksWindow 8 225 (List.replicate 224 1)) :=
  breaksWindow 8 225 (List.replicate 224 1)

/-! ## A.7  Link to the compiled `Core.SimpleOps.handleUpdateOracle` -/

theorem effU64_toNat (slot l m eff : UInt64) (hlt : l < slot)
    (hEff : eff = if (slot == l + 1) = true ∧ m > 1 then m >>> 1 else m) :
    eff.toNat = effMove m.toNat slot.toNat l.toNat := by
  have inc := LoopAuto.idx_succ_toNat hlt
  simp only [hEff, effMove, beq_iff_eq, ← UInt64.toNat_inj, UInt64.lt_iff_toNat_lt, inc,
    UInt64.reduceToNat, UInt64ArithAuto.toNat_ite, UInt64ArithAuto.toNat_shiftRight]

open Percolator.TypedAccounts in
theorem compiled_handleUpdateOracle_effMaxMove_matches
    (input : Ptr) (s s' : SvmState)
    (hLo : 400 ≤ s.stackSp.toNat) (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat) (hNe : s.stackSp - 40 ≠ 0)
    (h : Core.SimpleOps.handleUpdateOracle input s = .ok () s') :
    ∃ mkt oracleAuth ix progId,
      Lifecycle.UpdateOracleAccs.unpack input s = .ok (mkt, oracleAuth, ix, progId) s ∧
      (SpanValid (dataPtr mkt) Market.size → (Market.read s (dataPtr mkt)).lastOracleSlot.toNat < s.slot.toNat ∧
        (Market.read s' (dataPtr mkt)).lastOracleSlot = s.slot ∧ (¬ ((Market.read s (dataPtr mkt)).oiLong = 0 ∧
            (Market.read s (dataPtr mkt)).oiShort = 0 ∧ (Market.read s (dataPtr mkt)).rawBasisLong = 0 ∧
            (Market.read s (dataPtr mkt)).rawBasisShort = 0) → Within (Market.read s (dataPtr mkt)).markPrice.toNat
            (Market.read s' (dataPtr mkt)).markPrice.toNat
            (effMove (Market.read s (dataPtr mkt)).maxMoveBps.toNat s.slot.toNat
              (Market.read s (dataPtr mkt)).lastOracleSlot.toNat))) := by
  obtain ⟨mkt, oracleAuth, ix, progId, hUnpack, _, _, hspec⟩ :=
    TypedOracleAdapterSpecs.core_op4_oracle_auth_and_clamp input s s' hLo hHi hNe h
  refine ⟨mkt, oracleAuth, ix, progId, hUnpack, fun hv => ?_⟩
  obtain ⟨_, _, hLast, hGt, hMark, _, _, _, hEff, hClamp, -⟩ := hspec hv
  refine ⟨UInt64.lt_iff_toNat_lt.mp hGt, hLast, fun hne => ?_⟩
  rw [Within, ← effU64_toNat _ _ _ _ hGt hEff, hMark]
  change MathSpecs.natAbsDiff _ _ ≤ _
  rw [← UInt64ArithAuto.raw_absDiff]
  exact hClamp.resolve_left hne

/-! ## B.1  `ADL_MIN` preservation on opens -/

open Percolator.TypedAccounts in
theorem compiled_handleUpdateOracle_is_reach_step
    (input : Ptr) (s s' : SvmState)
    (hLo : 400 ≤ s.stackSp.toNat) (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat) (hNe : s.stackSp - 40 ≠ 0)
    (h : Core.SimpleOps.handleUpdateOracle input s = .ok () s') (E q : Nat) :
    ∃ mkt oracleAuth ix progId,
      Lifecycle.UpdateOracleAccs.unpack input s = .ok (mkt, oracleAuth, ix, progId) s ∧
      (SpanValid (dataPtr mkt) Market.size → s.slot.toNat ≤ E →
        (¬ ((Market.read s (dataPtr mkt)).oiLong = 0 ∧
            (Market.read s (dataPtr mkt)).oiShort = 0 ∧
            (Market.read s (dataPtr mkt)).rawBasisLong = 0 ∧
            (Market.read s (dataPtr mkt)).rawBasisShort = 0)) →
        Reach (Market.read s (dataPtr mkt)).maxMoveBps.toNat E s.slot.toNat
          (Market.read s' (dataPtr mkt)).markPrice.toNat q →
        Reach (Market.read s (dataPtr mkt)).maxMoveBps.toNat E
          (Market.read s (dataPtr mkt)).lastOracleSlot.toNat
          (Market.read s (dataPtr mkt)).markPrice.toNat q) := by
  obtain ⟨mkt, oracleAuth, ix, progId, hUnpack, hm⟩ :=
    compiled_handleUpdateOracle_effMaxMove_matches input s s' hLo hHi hNe h
  exact ⟨mkt, oracleAuth, ix, progId, hUnpack, fun hv hE hne hr =>
    Reach.step _ _ _ _ _ (hm hv).1 hE ((hm hv).2.2 hne) hr⟩

theorem ratio_preserved_open (a b oi raw qty r : Nat) (hoi : 0 < oi)
    (h0 : a * raw ≤ b * oi) (hr : r * oi ≤ qty * raw) : a * (raw + r) ≤ b * (oi + qty) := by
  have step := ratio_preserved_close a b oi raw qty r hoi h0 (Nat.mul_comm oi r ▸ hr)
  simpa only [Nat.mul_add] using Nat.add_le_add h0 step

theorem postAdl_open_preserves_adl_min {qty oi raw add : UInt64} {s s' : SvmState}
    (hSp : StackRoom s 8) (h : Core.Kernels.postAdlRawAddU64 qty oi raw s = .ok add s') :
    (raw = 0 → add.toNat = qty.toNat) ∧ (raw ≠ 0 → 0 < oi.toNat ∧ oi.toNat ≤ raw.toNat ∧ qty.toNat ≤ add.toNat ∧
      oi.toNat * (raw.toNat + add.toNat) ≤ (oi.toNat + qty.toNat) * raw.toNat ∧
      (ADL_MIN.toNat ≤ ADL_ONE.toNat * oi.toNat / raw.toNat →
        ADL_MIN.toNat ≤ ADL_ONE.toNat * (oi.toNat + qty.toNat) / (raw.toNat + add.toNat))) := by
  obtain ⟨hv, hpos, -⟩ := Core.Kernels.Specs.postAdlRawAddU64_spec hSp h
  refine ⟨fun h0 => by simp [hv, h0], fun hne => ?_⟩
  obtain ⟨hoi, hle⟩ := hpos hne
  have hq := Nat.div_mul_le_self (qty.toNat * raw.toNat) oi.toNat
  have aux := Nat.mul_le_mul_left qty.toNat hle
  rw [ite_eq_right hne] at hv
  have ⟨larger, prod⟩ : qty.toNat ≤ add.toNat ∧ add.toNat * oi.toNat ≤ qty.toNat * raw.toNat := by
    rw [hv]
    split
    · exact ⟨Nat.le_refl _, aux⟩
    · refine ⟨Nat.le_max_left .., ?_⟩
      rw [Nat.max_def]
      split <;> assumption
  have ratio : oi.toNat * (raw.toNat + add.toNat) ≤ (oi.toNat + qty.toNat) * raw.toNat := by
    simpa [Nat.mul_add, Nat.add_mul, Nat.mul_comm oi.toNat add.toNat] using
      Nat.add_le_add_left prod (oi.toNat * raw.toNat)
  exact ⟨hoi, hle, larger, ratio, fun hadl => (Nat.le_div_iff_mul_le (by omega)).mpr
    (ratio_preserved_close _ _ _ _ _ _ hoi ((Nat.le_div_iff_mul_le (by omega)).mp hadl) ratio)⟩

theorem sideCapAndRedU64_spec {oi rMkt rLeg qty red : UInt64} {s s' : SvmState}
    (hSp : StackRoom s 16) (h : Core.Kernels.sideCapAndRedU64 oi rMkt rLeg qty s = .ok red s') :
    qty.toNat ≤ oi.toNat ∧ 0 < rMkt.toNat ∧ 0 < red.toNat ∧ red.toNat ≤ rLeg.toNat ∧
    red.toNat ≤ rMkt.toNat ∧ qty.toNat * rMkt.toNat ≤ red.toNat * oi.toNat := by
  unfold Core.Kernels.sideCapAndRedU64 at h
  svm_symexec +split h using [Core.Kernels.proportionalRawRedU64]
  all_goals
    simp only [beq_iff_eq] at hret
    rw [← hret] at hreq_2
    refine ⟨le_iff_toNat.mp hreq.1.1, lt_iff_toNat.mp hreq.2, lt_iff_toNat.mp hreq_2.1.1,
      le_iff_toNat.mp hreq_2.1.2, le_iff_toNat.mp hreq_2.2, ?_⟩
  all_goals try
    subst hc
    apply Nat.mul_le_mul_right
    grind only [UInt64.lt_iff_toNat_lt, UInt64.le_iff_toNat_le]
  all_goals
    have bound : qty.toNat * rMkt.toNat ≤ rLeg.toNat * oi.toNat := (Nat.le_div_iff_mul_le hmulDiv_1).mp (by
      rw [← hmulDiv_2]
      split at hreq_1 <;> simp_all [lt_iff_toNat, le_iff_toNat]
      all_goals omega)
    first
      | simpa [hret] using bound
      | have ceil := le_ceilDiv_mul (qty.toNat * rMkt.toNat) oi.toNat hmulDiv_1_1
        rw [ceilDiv_eq, ← hmulDiv_2_1] at ceil
        have big : red = rLeg ∨ a.toNat ≤ red.toNat := by
          grind only [UInt64.lt_iff_toNat_lt, UInt64.le_iff_toNat_le]
        rcases big with rfl | le
        · exact bound
        · exact Nat.le_trans ceil (Nat.mul_le_mul_right _ le)

theorem postAdl_close_preserves_adl_min {oi raw rLeg qty red : UInt64} {s s' : SvmState}
    (hSp : StackRoom s 16) (h : Core.Kernels.sideCapAndRedU64 oi raw rLeg qty s = .ok red s') :
    oi.toNat * (raw.toNat - red.toNat) ≤ (oi.toNat - qty.toNat) * raw.toNat ∧
    (0 < raw.toNat - red.toNat → ADL_MIN.toNat ≤ ADL_ONE.toNat * oi.toNat / raw.toNat →
      ADL_MIN.toNat ≤ ADL_ONE.toNat * (oi.toNat - qty.toNat) / (raw.toNat - red.toNat)) := by
  obtain ⟨hqo, hraw, -, -, hrr, hmul⟩ := sideCapAndRedU64_spec hSp h
  have hc : oi.toNat * (raw.toNat - red.toNat) ≤ (oi.toNat - qty.toNat) * raw.toNat := by
    rw [Nat.mul_sub, Nat.sub_mul, Nat.mul_comm oi.toNat red.toNat]
    omega
  refine ⟨hc, fun hpos hadl => ?_⟩
  have h0 := (Nat.le_div_iff_mul_le hraw).mp hadl
  have hoi : 0 < oi.toNat := Nat.pos_of_ne_zero fun h1 => by
    simp [h1, ADL_MIN] at h0
    omega
  exact (Nat.le_div_iff_mul_le hpos).mpr (ratio_preserved_close _ _ _ _ _ _ hoi h0 hc)

open Percolator.Verify.TypedAdlSafety (effQtyCeilNat rawB_le_thousand_eff raw_le_thousand_oi_of_adl_min) in
theorem active_funding_overcharge_bounded {oi raw fundE6 dK r : UInt64} {s s' : SvmState}
    (hSp : StackRoom s 8) (hdK : dK.toNat = fundE6.toNat * K_SCALE.toNat)
    (h : Math.mulDiv64Ceil oi dK raw s = .ok r s')
    (hraw : 0 < raw.toNat) (hadl : ADL_MIN.toNat ≤ ADL_ONE.toNat * oi.toNat / raw.toNat)
    (hf : 1 ≤ fundE6.toNat) (rawB : Nat) :
    oi.toNat * dK.toNat ≤ r.toNat * raw.toNat ∧ r.toNat ≤ oi.toNat * dK.toNat / raw.toNat + 1 ∧
    10 * fundE6.toNat ≤ oi.toNat * dK.toNat / raw.toNat ∧ 10 * r.toNat ≤ 11 * (oi.toNat * dK.toNat / raw.toNat) ∧
    rawB * (r.toNat - oi.toNat * dK.toNat / raw.toNat) ≤ rawB ∧
    rawB * (r.toNat - oi.toNat * dK.toNat / raw.toNat) / (POS_SCALE.toNat * K_SCALE.toNat)
      ≤ effQtyCeilNat rawB oi.toNat raw.toNat / 10000000 := by
  obtain ⟨_, _, _, hge, hc2, hc1, _⟩ := UInt64ArithAuto.mulDiv64Ceil_nat hSp.1 h
  have hr1000 := raw_le_thousand_oi_of_adl_min _ _ hraw hadl
  have hK : K_SCALE.toNat = 10000 := rfl
  have hPS : POS_SCALE.toNat = 1000000 := rfl
  have hid : 10 * fundE6.toNat ≤ oi.toNat * dK.toNat / raw.toNat := (Nat.le_div_iff_mul_le hraw).mpr (calc
    10 * fundE6.toNat * raw.toNat ≤ 10 * fundE6.toNat * (1000 * oi.toNat) := Nat.mul_le_mul_left _ hr1000
    _ = oi.toNat * dK.toNat := by
      rw [hdK, hK]
      ac_rfl)
  have hB : rawB * (r.toNat - oi.toNat * dK.toNat / raw.toNat) ≤ rawB := by
    simpa using Nat.mul_le_mul_left rawB (by omega : r.toNat - oi.toNat * dK.toNat / raw.toNat ≤ 1)
  refine ⟨hc1, hc2, hid, by omega, hB, ?_⟩
  rw [hPS, hK, show (1000000 * 10000 : Nat) = 1000 * 10000000 by decide,
    ← Nat.mul_div_mul_left (effQtyCeilNat rawB oi.toNat raw.toNat) 10000000 (by decide : 0 < 1000)]
  exact Nat.div_le_div_right (Nat.le_trans hB (rawB_le_thousand_eff rawB oi.toNat raw.toNat hraw hr1000))

end Percolator.Verify.TypedCensorshipBounds
