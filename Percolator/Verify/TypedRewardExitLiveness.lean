import Percolator.RewardModule
import LeanSVM.Verify.Hygiene

/-!
Reward epoch exit: pot conservation, claim solvency, receipt frame.

Model-level over naturals. `BidOff` has no `claimed` byte: `handleClaimQuote` recomputes
`floor(Q * b / (B + Bvirt))`, then zeroes the receipt and stamps `MAGIC_CLOSED`, so `done` models
that closed receipt. `StartEpoch` is the initial state, with the quote vault holding exactly the pot.
Multiple fresh receipts per bidder are permitted (matching `handleSubmitBid`). Integer floor rounding
dust `quotePaid - Σ floor(Q * b_i / (B + Bvirt))` stays in the vault without blocking any claim.
-/
namespace Percolator.Verify.TypedRewardExitLiveness
open Percolator Percolator.RewardModule

/-- A `BidReceipt`: bidder, committed amount `b_i`, and whether it is closed. -/
structure Rec where
  bidder : Nat
  amt : Nat
  done : Bool

/-- Epoch pot, virtual bids, total bids, `quotePaid`, `claimedQuote`, quote vault, `settled`, receipts. -/
structure St where
  pot : Nat
  virt : Nat
  tot : Nat
  paid : Nat
  claimed : Nat
  vault : Nat
  settled : Bool
  recs : List Rec

def St.init (Q V : Nat) : St := ⟨Q, V, 0, 0, 0, Q, false, []⟩

/-- Uniform clearing payout for a receipt of `a` bid atoms. -/
def St.pay (s : St) (a : Nat) : Nat := batchPayoutNat s.pot a s.tot s.virt

/-- Pay a receipt out of the vault and replace the receipt list. -/
def St.close (s : St) (a : Nat) (rs : List Rec) : St :=
  { s with claimed := s.claimed + s.pay a, vault := s.vault - s.pay a, recs := rs }

/-- Payout still owed by one receipt. -/
def Rec.owed (pot tot virt : Nat) (r : Rec) : Nat := if r.done then 0 else batchPayoutNat pot r.amt tot virt

/-- Handler arithmetic of `handleClaimQuote` (guard `bidAmt > 0 && totBids > 0`). -/
def claimPay (Q b B V : Nat) : Nat := if 0 < b ∧ 0 < B then Q * b / (B + V) else 0

theorem claimPay_eq (Q b B V : Nat) (h : b ≤ B) : claimPay Q b B V = batchPayoutNat Q b B V := by
  unfold claimPay batchPayoutNat
  by_cases hb : b = 0
  · simp [hb]
  · have : B + V ≠ 0 := by omega
    simp only [this, ↓reduceIte, show 0 < b by omega, show 0 < B by omega, and_self]

/-- One transaction signed by `sg`: `SubmitBid` (new or top-up), `SettleEpoch`, `ClaimQuote`. -/
inductive Step (sg : List Nat) : St → St → Prop
  | bidNew (s : St) (k x : Nat) (_ : k ∈ sg) (_ : s.settled = false) :
      Step sg s { s with tot := s.tot + x, recs := ⟨k, x, false⟩ :: s.recs }
  | bidTop (s : St) (pre post : List Rec) (k a x : Nat) (_ : k ∈ sg) (_ : s.settled = false)
      (_ : s.recs = pre ++ ⟨k, a, false⟩ :: post) :
      Step sg s { s with tot := s.tot + x, recs := pre ++ ⟨k, a + x, false⟩ :: post }
  | settle (s : St) (_ : s.settled = false) :
      Step sg s { s with settled := true, paid := epochQuotePaidNat s.pot s.tot s.virt }
  | claim (s : St) (pre post : List Rec) (k a : Nat) (_ : k ∈ sg) (_ : s.settled = true)
      (_ : s.recs = pre ++ ⟨k, a, false⟩ :: post) :
      Step sg s (s.close a (pre ++ ⟨k, a, true⟩ :: post))

inductive Reach : St → Prop
  | init (Q V : Nat) : Reach (St.init Q V)
  | step {sg : List Nat} {s t : St} : Reach s → Step sg s t → Reach t

private theorem le_sum_of_mem {x : Nat} {l : List Nat} (h : x ∈ l) : x ≤ l.sum := by
  induction l with
  | nil => cases h
  | cons y l ih =>
    rcases List.mem_cons.mp h with rfl | h
    · simp
    · have := ih h
      simp only [List.sum_cons]
      omega

private def Inv (s : St) : Prop :=
  s.vault + s.claimed = s.pot ∧ s.claimed ≤ s.paid ∧ s.paid ≤ s.pot ∧ s.tot = (s.recs.map Rec.amt).sum ∧
  (s.settled = false → s.paid = 0 ∧ s.claimed = 0 ∧ ∀ r ∈ s.recs, r.done = false) ∧
  (s.settled = true → s.claimed + (s.recs.map (Rec.owed s.pot s.tot s.virt)).sum ≤ s.paid)

private theorem inv_reach {s : St} (h : Reach s) : Inv s := by
  induction h with
  | init Q V => simp [Inv, St.init]
  | @step sg s t _ st ih =>
    obtain ⟨c, hcp, hpp, ht, hu, hs⟩ := ih
    cases st with
    | bidNew k x _ op =>
      obtain ⟨a, b, d⟩ := hu op
      exact ⟨c, hcp, hpp, by simp [ht, Nat.add_comm], fun _ => ⟨a, b, by simpa using d⟩, by simp_all⟩
    | bidTop pre post k a x _ op sp =>
      obtain ⟨a', b, d⟩ := hu op
      refine ⟨c, hcp, hpp, ?_, fun _ => ⟨a', b, ?_⟩, by simp_all⟩
      · simp only [sp, List.map_append, List.map_cons, List.sum_append, List.sum_cons] at ht ⊢
        omega
      · simp only [sp, List.mem_append, List.mem_cons] at d ⊢
        rintro r (h | rfl | h)
        · exact d r (Or.inl h)
        · rfl
        · exact d r (Or.inr (Or.inr h))
    | settle op =>
      obtain ⟨hp, hc, hd⟩ := hu op
      have key := (batch_solvency_all_bidders_claimable s.pot s.virt (s.recs.map Rec.amt)).1
      have eq : (s.recs.map (Rec.owed s.pot s.tot s.virt)).sum = ((s.recs.map Rec.amt).map
          (fun b => batchPayoutNat s.pot b (s.recs.map Rec.amt).sum s.virt)).sum := by
        rw [List.map_map, ← ht]
        congr 1
        apply List.map_congr_left
        intro r hr
        simp [Rec.owed, hd r hr]
      rw [← ht] at key eq
      dsimp only [Inv]
      refine ⟨by omega, by omega, (epochQuotePaid_le_pot _ _ _).1, by simp [ht], by simp, fun _ => ?_⟩
      change s.claimed + (s.recs.map (Rec.owed s.pot s.tot s.virt)).sum ≤ epochQuotePaidNat s.pot s.tot s.virt
      omega
    | claim pre post k a _ st sp =>
      have hs := hs st
      dsimp only [Inv, St.close, St.pay] at hs ⊢
      simp only [sp, List.map_append, List.map_cons, List.sum_append, List.sum_cons,
        Rec.owed, Bool.false_eq_true, ↓reduceIte] at hs
      refine ⟨by omega, by omega, hpp, by simp_all, by simp_all, fun _ => ?_⟩
      simp only [List.map_append, List.map_cons, List.sum_append, List.sum_cons, Rec.owed, ↓reduceIte]
      omega

/-- Exact epoch accounting: the vault holds the pot minus claims, i.e. pending claims plus rollover. -/
theorem reward_epoch_conserved {s : St} (h : Reach s) :
    s.vault + s.claimed = s.pot ∧ s.claimed ≤ s.pot ∧
      (s.settled = true → s.vault = (s.paid - s.claimed) + (s.pot - s.paid)) := by
  obtain ⟨c, h1, h2, _, _, _⟩ := inv_reach h
  exact ⟨c, by omega, fun _ => by omega⟩

/-- Claim solvency: the vault backs every unclaimed receipt's floor payout, and all of them together.
    Any floor-division rounding remainder (`paid - claimed - Σ owed`) stays in the vault without
    blocking claims. -/
theorem reward_claims_solvent {s : St} (h : Reach s) (st : s.settled = true) :
    (s.recs.map (Rec.owed s.pot s.tot s.virt)).sum ≤ s.vault ∧
      s.claimed + (s.recs.map (Rec.owed s.pot s.tot s.virt)).sum ≤ s.paid ∧
      ∀ r ∈ s.recs, r.owed s.pot s.tot s.virt ≤ s.vault := by
  obtain ⟨c, h1, h2, _, _, hs⟩ := inv_reach h
  have hs := hs st
  have each (r : Rec) (hr : r ∈ s.recs) :
      r.owed s.pot s.tot s.virt ≤ (s.recs.map (Rec.owed s.pot s.tot s.virt)).sum :=
    le_sum_of_mem (List.mem_map_of_mem hr)
  exact ⟨by omega, hs, fun r hr => Nat.le_trans (each r hr) (by omega)⟩

/-- Every unclaimed receipt of its signing bidder can claim: the handler's `claimedQuote <= quotePaid`
    and vault-balance guards hold, and the claim step lands in a reachable state. -/
theorem reward_claim_enabled {s : St} (h : Reach s) (st : s.settled = true) (pre post : List Rec) (k a : Nat)
    (sp : s.recs = pre ++ ⟨k, a, false⟩ :: post) :
    s.claimed + s.pay a ≤ s.paid ∧ s.pay a ≤ s.vault ∧
      ∃ t, Reach t ∧ Step [k] s t ∧ t.claimed = s.claimed + s.pay a := by
  obtain ⟨c, h1, h2, _, _, hs⟩ := inv_reach h
  have hs := hs st
  simp only [sp, List.map_append, List.map_cons, List.sum_append, List.sum_cons, Rec.owed,
    Bool.false_eq_true, ↓reduceIte] at hs
  have e : s.pay a = batchPayoutNat s.pot a s.tot s.virt := rfl
  exact ⟨by omega, by omega, _, h.step (Step.claim s pre post k a (List.mem_singleton_self k) st sp),
    Step.claim s pre post k a (List.mem_singleton_self k) st sp, rfl⟩

/-- A transaction not signed by `b` leaves every receipt of `b` exactly as it was. -/
theorem reward_receipt_frame {sg : List Nat} {s t : St} (st : Step sg s t) (b : Nat) (nb : b ∉ sg) (r : Rec)
    (hb : r.bidder = b) (hr : r ∈ s.recs) : r ∈ t.recs := by
  cases st with
  | bidNew k x _ _ => exact List.mem_cons_of_mem _ hr
  | bidTop pre post k a x hk _ sp =>
    rw [sp] at hr
    simp only [List.mem_append, List.mem_cons] at hr ⊢
    rcases hr with hr | rfl | hr
    · exact Or.inl hr
    · exact absurd (hb ▸ hk) nb
    · exact Or.inr (Or.inr hr)
  | settle => exact hr
  | claim pre post k a hk _ sp =>
    rw [sp] at hr
    show r ∈ pre ++ ⟨k, a, true⟩ :: post
    simp only [List.mem_append, List.mem_cons] at hr ⊢
    rcases hr with hr | rfl | hr
    · exact Or.inl hr
    · exact absurd (hb ▸ hk) nb
    · exact Or.inr (Or.inr hr)

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedRewardExitLiveness."

end Percolator.Verify.TypedRewardExitLiveness
