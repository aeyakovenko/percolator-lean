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

/-- Epoch + global 3-bucket state tracking cumulative closed bid weight `claimedBids` and
    `pending`/`rollover` buckets across `handleClaimQuote`'s final-receipt dust sweep. -/
structure SweepSt where
  pot : Nat
  virt : Nat
  tot : Nat
  paid : Nat
  claimed : Nat
  claimedBids : Nat
  pending : Nat
  rollover : Nat
  vault : Nat
  settled : Bool
  recs : List Rec

def SweepSt.init (Q V prevPending prevRollover prevVault : Nat) : SweepSt :=
  ⟨Q, V, 0, 0, 0, 0, prevPending, prevRollover, prevVault + Q, false, []⟩

def SweepSt.pay (s : SweepSt) (a : Nat) : Nat := batchPayoutNat s.pot a s.tot s.virt

def SweepSt.close (s : SweepSt) (a : Nat) (rs : List Rec) : SweepSt :=
  let payout := s.pay a
  let claimed1 := s.claimed + payout
  let claimedBids1 := s.claimedBids + a
  let pending1 := s.pending - payout
  let isFinal := 0 < s.tot ∧ claimedBids1 = s.tot
  let dust := if isFinal then s.paid - claimed1 else 0
  { s with
    claimed := if isFinal then s.paid else claimed1
    claimedBids := claimedBids1
    pending := pending1 - dust
    rollover := s.rollover + dust
    vault := s.vault - payout
    recs := rs }

inductive SweepStep (sg : List Nat) : SweepSt → SweepSt → Prop
  | bidNew (s : SweepSt) (k x : Nat) (_ : k ∈ sg) (_ : s.settled = false) (_ : 0 < x) :
      SweepStep sg s { s with tot := s.tot + x, recs := ⟨k, x, false⟩ :: s.recs }
  | bidTop (s : SweepSt) (pre post : List Rec) (k a x : Nat) (_ : k ∈ sg) (_ : s.settled = false)
      (_ : 0 < x) (_ : s.recs = pre ++ ⟨k, a, false⟩ :: post) :
      SweepStep sg s { s with tot := s.tot + x, recs := pre ++ ⟨k, a + x, false⟩ :: post }
  | settle (s : SweepSt) (_ : s.settled = false) :
      SweepStep sg s { s with
        settled := true
        paid := epochQuotePaidNat s.pot s.tot s.virt
        pending := s.pending + epochQuotePaidNat s.pot s.tot s.virt
        rollover := s.rollover + (s.pot - epochQuotePaidNat s.pot s.tot s.virt) }
  | claim (s : SweepSt) (pre post : List Rec) (k a : Nat) (_ : k ∈ sg) (_ : s.settled = true)
      (_ : s.recs = pre ++ ⟨k, a, false⟩ :: post) :
      SweepStep sg s (s.close a (pre ++ ⟨k, a, true⟩ :: post))

inductive SweepReach : SweepSt → Prop
  | init (Q V prevPending prevRollover prevVault : Nat) :
      SweepReach (SweepSt.init Q V prevPending prevRollover prevVault)
  | step {sg : List Nat} {s t : SweepSt} : SweepReach s → SweepStep sg s t → SweepReach t

private def doneAmt (r : Rec) : Nat := if r.done then r.amt else 0

private def SweepInv (s : SweepSt) : Prop :=
  s.paid ≤ s.pot ∧ s.claimed ≤ s.paid ∧ s.paid - s.claimed ≤ s.pending ∧
  s.tot = (s.recs.map Rec.amt).sum ∧
  s.claimedBids = (s.recs.map doneAmt).sum ∧
  (∀ r ∈ s.recs, 0 < r.amt) ∧
  (s.settled = false → s.paid = 0 ∧ s.claimed = 0 ∧ s.claimedBids = 0 ∧
    ∀ r ∈ s.recs, r.done = false) ∧
  (s.settled = true →
    (s.recs.map (Rec.owed s.pot s.tot s.virt)).sum ≤ s.paid - s.claimed ∧
    (0 < s.tot ∧ s.claimedBids = s.tot → s.claimed = s.paid))

private theorem map_doneAmt_le_amt (rs : List Rec) :
    (rs.map doneAmt).sum ≤ (rs.map Rec.amt).sum := by
  induction rs with
  | nil => simp
  | cons r tl ih =>
    simp only [List.map_cons, List.sum_cons, doneAmt]
    cases r.done
    · simp
      omega
    · simp
      omega

private theorem all_done_of_sum_eq (rs : List Rec) (hpos : ∀ r ∈ rs, 0 < r.amt)
    (heq : (rs.map doneAmt).sum = (rs.map Rec.amt).sum) :
    ∀ r ∈ rs, r.done = true := by
  induction rs with
  | nil =>
    intro r hr
    cases hr
  | cons r tl ih =>
    have h1 : doneAmt r ≤ r.amt := by
      unfold doneAmt
      cases r.done
      · simp
      · simp
    have h2 := map_doneAmt_le_amt tl
    simp only [List.map_cons, List.sum_cons] at heq
    have hlt := hpos r List.mem_cons_self
    have htl := ih (fun x hx => hpos x (List.mem_cons_of_mem _ hx)) (by omega)
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · unfold doneAmt at h1 h2 heq
      cases hd : x.done
      · simp [hd] at heq
        omega
      · rfl
    · exact htl x hx

private theorem sum_owed_zero_of_all_done (Q B V : Nat) (rs : List Rec)
    (hall : ∀ r ∈ rs, r.done = true) :
    (rs.map (Rec.owed Q B V)).sum = 0 := by
  induction rs with
  | nil => rfl
  | cons r tl ih =>
    simp only [List.map_cons, List.sum_cons]
    have hr : Rec.owed Q B V r = 0 := by simp [Rec.owed, hall r List.mem_cons_self]
    rw [hr, ih (fun x hx => hall x (List.mem_cons_of_mem _ hx))]

private theorem sweepInv_reach {s : SweepSt} (h : SweepReach s) : SweepInv s := by
  induction h with
  | init Q V prevPending prevRollover prevVault =>
    simp [SweepInv, SweepSt.init]
  | @step sg s t _ st ih =>
    obtain ⟨hpp, hcp, hpd, ht, hcb, hpos, hu, hs⟩ := ih
    cases st with
    | bidNew k x _ op hx =>
      obtain ⟨hp, hc, hcb0, hd⟩ := hu op
      refine ⟨hpp, hcp, hpd, by simp [ht, Nat.add_comm], by simp [hcb, doneAmt], ?_, ?_, ?_⟩
      · intro r hr
        rcases List.mem_cons.mp hr with rfl | hr
        · exact hx
        · exact hpos r hr
      · intro _
        refine ⟨hp, hc, hcb0, fun r hr => ?_⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · rfl
        · exact hd r hr
      · intro hs'
        simp [op] at hs'
    | bidTop pre post k a x _ op hx sp =>
      obtain ⟨hp, hc, hcb0, hd⟩ := hu op
      have ha : 0 < a := hpos ⟨k, a, false⟩ (by simp [sp])
      refine ⟨hpp, hcp, hpd, ?_, ?_, ?_, ?_, ?_⟩
      · simp only [sp, List.map_append, List.map_cons, List.sum_append, List.sum_cons] at ht ⊢
        omega
      · simp only [sp, List.map_append, List.map_cons, List.sum_append, List.sum_cons, doneAmt] at hcb ⊢
        exact hcb
      · intro r hr
        simp only [List.mem_append, List.mem_cons] at hr
        rcases hr with hr | rfl | hr
        · exact hpos r (by simp [sp, hr])
        · simp only
          omega
        · exact hpos r (by simp [sp, hr])
      · intro _
        refine ⟨hp, hc, hcb0, fun r hr => ?_⟩
        simp only [List.mem_append, List.mem_cons] at hr
        rcases hr with hr | rfl | hr
        · exact hd r (by simp [sp, hr])
        · rfl
        · exact hd r (by simp [sp, hr])
      · intro hs'
        simp [op] at hs'
    | settle op =>
      obtain ⟨hp, hc, hcb0, hd⟩ := hu op
      have key := (batch_solvency_all_bidders_claimable s.pot s.virt (s.recs.map Rec.amt)).1
      have eq : (s.recs.map (Rec.owed s.pot s.tot s.virt)).sum = ((s.recs.map Rec.amt).map
          (fun b => batchPayoutNat s.pot b (s.recs.map Rec.amt).sum s.virt)).sum := by
        rw [List.map_map, ← ht]
        congr 1
        apply List.map_congr_left
        intro r hr
        simp [Rec.owed, hd r hr]
      rw [← ht] at key eq
      have hle := (epochQuotePaid_le_pot s.pot s.tot s.virt).1
      dsimp only [SweepInv]
      refine ⟨hle, by omega, by omega, ht, hcb, hpos, by simp, fun _ => ⟨by omega, fun hf => ?_⟩⟩
      exfalso
      omega
    | claim pre post k a _ st sp =>
      obtain ⟨howed, hfin⟩ := hs st
      have ha : 0 < a := hpos ⟨k, a, false⟩ (by simp [sp])
      have htotPos : 0 < s.tot := by
        have := le_sum_of_mem (x := a) (l := s.recs.map Rec.amt) (by simp [sp])
        omega
      have htot' : (pre ++ ⟨k, a, true⟩ :: post).map Rec.amt = s.recs.map Rec.amt := by
        simp [sp]
      have hcb' : ((pre ++ ⟨k, a, true⟩ :: post).map doneAmt).sum = s.claimedBids + a := by
        rw [hcb, sp]
        simp only [List.map_append, List.map_cons, List.sum_append, List.sum_cons, doneAmt,
          Bool.false_eq_true, ↓reduceIte]
        omega
      have owedSplit : (s.recs.map (Rec.owed s.pot s.tot s.virt)).sum =
          s.pay a + ((pre ++ ⟨k, a, true⟩ :: post).map (Rec.owed s.pot s.tot s.virt)).sum := by
        rw [sp]
        simp only [List.map_append, List.map_cons, List.sum_append, List.sum_cons, Rec.owed,
          Bool.false_eq_true, ↓reduceIte, SweepSt.pay]
        omega
      have hpayLe : s.pay a ≤ s.paid - s.claimed := by omega
      have hpos' : ∀ r ∈ pre ++ ⟨k, a, true⟩ :: post, 0 < r.amt := by
        intro r hr
        simp only [List.mem_append, List.mem_cons] at hr
        rcases hr with hr | rfl | hr
        · exact hpos r (by simp [sp, hr])
        · exact ha
        · exact hpos r (by simp [sp, hr])
      dsimp only [SweepInv, SweepSt.close] at hpp hcp hpd ht hcb hs ⊢
      by_cases hf : 0 < s.tot ∧ s.claimedBids + a = s.tot
      · have hall : ∀ r ∈ pre ++ ⟨k, a, true⟩ :: post, r.done = true :=
          all_done_of_sum_eq _ hpos' (by
            rw [hcb', htot', ← ht]
            exact hf.2)
        have hzero : ((pre ++ ⟨k, a, true⟩ :: post).map (Rec.owed s.pot s.tot s.virt)).sum = 0 :=
          sum_owed_zero_of_all_done s.pot s.tot s.virt _ hall
        have hite : (if 0 < s.tot ∧ s.claimedBids + a = s.tot then s.paid - (s.claimed + s.pay a) else 0) =
            s.paid - (s.claimed + s.pay a) := ite_eq_left hf
        rw [ite_eq_left hf, hite]
        refine ⟨hpp, Nat.le_refl _, by simp [Nat.sub_self], by rw [htot', ht], hcb'.symm, hpos',
          by simp [st], fun _ => ?_⟩
        rw [hzero]
        exact ⟨Nat.zero_le _, fun _ => rfl⟩
      · have hite : (if 0 < s.tot ∧ s.claimedBids + a = s.tot then s.paid - (s.claimed + s.pay a) else 0) = 0 :=
          ite_eq_right hf
        rw [ite_eq_right hf, hite]
        refine ⟨hpp, by omega, by omega, by rw [htot', ht], hcb'.symm, hpos', by simp [st], fun _ => ⟨by omega, ?_⟩⟩
        intro hne
        exact absurd hne hf

/-- Exact non-wrapping 3-bucket `Nat` conservation across every `ClaimQuote` step (with or
    without final-receipt dust sweep): `pending' + rollover' + payout = pending + rollover`. -/
theorem reward_dust_sweep_three_bucket_conserved {sg : List Nat} {s t : SweepSt}
    (hr : SweepReach s) (hst : SweepStep sg s t) :
    (∀ pre post k a, s.recs = pre ++ ⟨k, a, false⟩ :: post → s.settled = true →
      let t' := s.close a (pre ++ ⟨k, a, true⟩ :: post)
      t'.pending + t'.rollover + s.pay a = s.pending + s.rollover) ∧
    (s.settled = false → t.settled = true →
      t.pending + t.rollover = s.pending + s.rollover + s.pot) := by
  obtain ⟨hpp, hcp, hpd, _, _, _, _, _⟩ := sweepInv_reach hr
  refine ⟨fun pre post k a sp st => ?_, fun hop hst' => ?_⟩
  · dsimp only [SweepSt.close]
    obtain ⟨howed, _⟩ := (sweepInv_reach hr).2.2.2.2.2.2.2 st
    have owedSplit : (s.recs.map (Rec.owed s.pot s.tot s.virt)).sum =
        s.pay a + ((pre ++ ⟨k, a, true⟩ :: post).map (Rec.owed s.pot s.tot s.virt)).sum := by
      rw [sp]
      simp only [List.map_append, List.map_cons, List.sum_append, List.sum_cons, Rec.owed,
        Bool.false_eq_true, ↓reduceIte, SweepSt.pay]
      omega
    by_cases hf : 0 < s.tot ∧ s.claimedBids + a = s.tot
    · rw [ite_eq_left hf]
      omega
    · rw [ite_eq_right hf]
      omega
  · cases hst with
    | bidNew _ _ _ _ => simp [hop] at hst'
    | bidTop _ _ _ _ _ _ _ _ => simp [hop] at hst'
    | settle =>
      dsimp only
      have := (epochQuotePaid_le_pot s.pot s.tot s.virt).2
      omega
    | claim _ _ _ _ _ st => simp [hop] at st

/-- At final receipt closure (`tot > 0 ∧ claimedBids = tot`), remaining unclaimed dust is `0`:
    `claimed = paid`, and all receipts in `recs` are closed. -/
theorem reward_dust_sweep_zero_dust_at_completion {s : SweepSt} (hr : SweepReach s)
    (st : s.settled = true) (hpos : 0 < s.tot) (hfin : s.claimedBids = s.tot) :
    s.claimed = s.paid ∧ ∀ r ∈ s.recs, r.done = true := by
  obtain ⟨_, _, _, ht, hcb, hp, _, hs⟩ := sweepInv_reach hr
  exact ⟨(hs st).2 ⟨hpos, hfin⟩, all_done_of_sum_eq s.recs hp (by rw [← hcb, ← ht, hfin])⟩

/-- A resolved market's sub-minimum final drain runs with `virtBids = 0`, so any positive bid
    (`B > 0`) clears 100% of `Q` (`quotePaid = Q`, `rollover = 0`) on the first batch. -/
theorem reward_resolved_submin_zero_virt_clears (Q B : Nat) (hB : 0 < B) :
    epochQuotePaidNat Q B 0 = Q ∧ epochRolloverNat Q B 0 = 0 := by
  unfold epochRolloverNat epochQuotePaidNat batchPayoutNat
  rw [ite_eq_right (fun h => absurd h (by omega)), Nat.add_zero, Nat.mul_div_cancel Q hB]
  exact ⟨rfl, Nat.sub_self Q⟩

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedRewardExitLiveness."

end Percolator.Verify.TypedRewardExitLiveness
