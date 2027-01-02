import LeanSVM.Verify.HandlerMeets
import LeanSVM.Verify.TransactionHandlerWorks
import Percolator.Core.Audit.Positions
import Percolator.Core.Impl.NewMoney

/-!
# New money of a cross-margin buffer, and handlers that read the hour of the clock
-/
set_option autoImplicit false

namespace Percolator.Core.Proofs.NewMoney
open LeanSVM LeanSVM.Verify LeanSVM.Verify.ConstructiveChainAuto LeanSVM.Verify.VerifiedHandler
open Percolator Percolator.Core.Impl Percolator.Core.Audit.Positions

/-- The three words of a market. -/
def of (m : Rec.Market) : NewMoney := ⟨m.newMoney, m.newNow, m.newWindow⟩

/-- The market with these three words. -/
def put (m : Rec.Market) (n : NewMoney) : Rec.Market :=
  { m with newMoney := n.money, newNow := n.now, newWindow := n.window }

/-- The page's `rolled` is the program's. -/
theorem rolled_eq (m : Rec.Market) (hour : UInt64) : rolled m hour = put m ((of m).rolled hour) := by
  have kept : (if m.newNow < m.newMoney then m.newNow else m.newMoney) = min m.newNow m.newMoney := by
    change _ = if m.newNow ≤ m.newMoney then m.newNow else m.newMoney
    by_cases less : m.newNow < m.newMoney
    · rw [ite_eq_left less, ite_eq_left (UInt64.le_of_lt less)]
    · rw [ite_eq_right less]
      split
      · next most => exact UInt64.le_antisymm (UInt64.not_lt.mp less) most
      · rfl
  unfold rolled put of NewMoney.rolled choose
  simp only [decide_eq_true_eq, kept]
  by_cases late : hour ≤ m.newWindow
  · have not : ¬ m.newWindow < hour := UInt64.not_lt.mpr late
    simp [late, not]
  · have less : m.newWindow < hour := UInt64.not_le.mp late
    have ne : (hour == m.newWindow) = false := beq_eq_false_iff_ne.mpr fun same => late (same ▸ UInt64.le_refl _)
    by_cases next : hour = m.newWindow + 1
    · subst next
      simp [late, less, ne]
    · simp [late, less, ne, next]

/-- Moving the hour on leaves everything that is not a word for new money. -/
theorem rolled_keeps (m : Rec.Market) (hour : UInt64) :
    (rolled m hour).status = m.status ∧ (rolled m hour).totalPosPnl = m.totalPosPnl ∧
      (rolled m hour).crossMarginBuffer = m.crossMarginBuffer ∧
      (rolled m hour).crossMarginLent = m.crossMarginLent := by
  rw [rolled_eq]
  exact ⟨rfl, rfl, rfl, rfl⟩

/-- A later hour lowers nothing that the market can pay: no more stays new than was new. -/
theorem funds_rolled (m : Rec.Market) (hour : UInt64) : funds m ≤ funds (rolled m hour) := by
  have less : (rolled m hour).newMoney.toNat ≤ m.newMoney.toNat := by
    unfold rolled
    split
    · exact Nat.le_refl _
    split
    · change (min m.newNow m.newMoney).toNat ≤ m.newMoney.toNat
      change (if m.newNow ≤ m.newMoney then m.newNow else m.newMoney).toNat ≤ m.newMoney.toNat
      split
      · next less => exact UInt64.le_iff_toNat_le.mp less
      · exact Nat.le_refl _
    · exact Nat.zero_le _
  have keeps := rolled_keeps m hour
  have bps : (rolled m hour).maxFrontBps = m.maxFrontBps ∧ (rolled m hour).realizedPool = m.realizedPool := by
    rw [rolled_eq]
    exact ⟨rfl, rfl⟩
  unfold funds counted inBuffer
  rw [keeps.2.2.1, keeps.2.2.2, bps.1, bps.2]
  have counts := Nat.sub_le_sub_left less (min (m.crossMarginBuffer.toNat + m.crossMarginLent.toNat) most)
  have share := Nat.div_le_div_right (c := BPS_DEN.toNat) (Nat.mul_le_mul_right m.maxFrontBps.toNat counts)
  omega

section Timed
variable {entryPoint : Ptr → SolanaM Unit} {op : UInt8} {n : Nat} (d : Attempt entryPoint op n)
  {k : Nat} {len : UInt64} {α β : Type} (h : Handler.ClockNow → Handler k (Fin n) len α β)
  {dupErr tooMany : UInt64}
  (routed : Attempt.Routes entryPoint op
    (CheckedDispatch.exactly n (Handler.entryTimed h Handler.getClockNow dupErr) tooMany))
include routed

/-- A successful call of a timed handler is one of `entry`, for the handler at the clock of the chain. -/
theorem ran_timed (ok : d.ok) (fits : n < 2 ^ 64 := by decide) : d.metas.length = n ∧
    RanCalling (Handler.entry (fun slot => h ⟨slot, d.c.unixTimestamp⟩) getClockSlot dupErr) d.c d.metas d.sg d.ix
      d.pid d.committed d.calls := by
  obtain ⟨count, ran⟩ := RanCalling.exactly d.fits (d.ran_routed routed ok) fits
  exact ⟨count, Handler.untimed h d.fits ran fits⟩

theorem met_timed (safe : (h ⟨d.c.slot, d.c.unixTimestamp⟩).toUpdateN.Safe)
    (bound : (h ⟨d.c.slot, d.c.unixTimestamp⟩).toUpdateN.Bounded) (ok : d.ok) (fits : n < 2 ^ 64 := by decide) :
    d.Meets (h ⟨d.c.slot, d.c.unixTimestamp⟩) := by
  obtain ⟨count, ran⟩ := ran_timed d h routed ok fits
  obtain ⟨_, v, new, b, _, _, _, sat, read, computed, _, slots, _⟩ :=
    Handler.ran (fun slot => h ⟨slot, d.c.unixTimestamp⟩) safe bound d.fits ran fits
  refine ⟨count, d.distinct_of_apart count fun i j ne same => ne ?_, sat, v, new, read, computed⟩
  have ni := (slots i).1
  have nj := (slots j).1
  exact Fin.ext (txAccSpecs_nonDup_unique d.c d.metas d.sg (prefixIndex n d.enough i).isLt
    (prefixIndex n d.enough j).isLt (b.hNonDup _ ni) (b.hNonDup _ nj) same)

theorem meets_timed (safe : (h ⟨d.c.slot, d.c.unixTimestamp⟩).toUpdateN.Safe)
    (bound : (h ⟨d.c.slot, d.c.unixTimestamp⟩).toUpdateN.Bounded)
    (quiet : ∀ v new p, (h ⟨d.c.slot, d.c.unixTimestamp⟩).after v d.c.slot new p = Pure.pure ())
    (apart : ∀ p ∈ (h ⟨d.c.slot, d.c.unixTimestamp⟩).distinct, p.1 ≠ p.2) (long : len.toNat ≤ d.ix.size)
    (met : d.Meets (h ⟨d.c.slot, d.c.unixTimestamp⟩)) (fits : n < 2 ^ 64 := by decide) : d.ok := by
  obtain ⟨count, distinct, sat, v, new, read, computed⟩ := met
  have prefixUnique : ((d.metas.take n).map TxAccMeta.key).Nodup := by
    rw [List.take_of_length_le (Nat.le_of_eq count)]
    exact distinct
  let now : UInt64 → Handler k (Fin n) len α β := fun slot => h ⟨slot, d.c.unixTimestamp⟩
  let dep : Deployment :=
    { progId := d.pid, entrypoint := Handler.entry now getClockSlot dupErr, isOffCurve := fun _ => False,
      isProgPda := fun _ => False, userSigns := fun _ => True, pdaSigns := fun _ => True }
  have works := Handler.works now safe bound (dupErr := dupErr) dep (ms := d.metas) (sg := d.sg) (ix := d.ix)
    (cpi := d.cpi) (linked := d.linked) (returns := d.returns) d.policy d.unlinked rfl
    (fun _ _ => Or.inl ⟨trivial, fun f => f⟩) d.fits d.enough prefixUnique long sat
    (fun p listed => d.apart_of_distinct count distinct (apart p listed)) read computed
    (fun s at_ => ⟨s, by rw [show (now d.c.slot).after v d.c.slot new _ = _ from quiet v new _]; rfl,
      at_.synced.1.endAccepted⟩)
  obtain ⟨_, _, _, post, _, _, _, run, -, -, -, -, -, accepted⟩ := works
  refine ⟨post, ?_, accepted⟩
  rw [d.at_start routed, CheckedDispatch.exactly_run (st := d.start) d.fits rfl fits, ite_eq_right (by omega),
    ite_eq_right (by omega)]
  exact (Handler.entryTimed_start h dupErr d.cpi d.linked d.returns d.fits d.enough prefixUnique).trans run

end Timed

end Percolator.Core.Proofs.NewMoney
