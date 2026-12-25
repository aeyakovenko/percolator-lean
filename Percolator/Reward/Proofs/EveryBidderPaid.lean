import Percolator.Reward.Proofs.EveryBidderPaidSettle

/-! # Everybody who bid is paid (3): all of them

The sentences are in `Audit/EveryBidderPaid.lean`. -/
set_option autoImplicit false

namespace Percolator.Reward.Proofs.EveryBidderPaid
open LeanSVM LeanSVM.Verify LeanSVM.Verify.ConstructiveChainAuto
open Percolator.Reward Percolator.Reward.Audit Percolator.Reward.Audit.History
open Percolator.Reward.Audit.EveryBidderPaid

/-! ### All of them -/

theorem claims {pid cfg authority : Pubkey} {c : Chain} {all : Bidders} {floor : Nat} (ready : Good pid cfg authority floor c)
    (order : InOrder c cfg authority all)
    (open_ : ∀ b ∈ all, OpenBid c pid cfg b.1 ∧ (epochAt c (bidAt c b.1).epochAcc).settled = 1) :
    ∃ c', Claims pid cfg c all c' ∧ c'.slot = c.slot ∧ AllPaid c c' cfg all := by
  suffices run : ∃ c', Claims pid cfg c all c' ∧ c'.slot = c.slot ∧ Moved c c' cfg all by
    obtain ⟨c', done, slot, moved⟩ := run
    have account : ∀ b ∈ all, share c b.1 ≠ 0 → tokens c' b.2 = tokens c b.2 + paidTo c all b.2 := by
      intro b member owed
      have can := (order.receive b member owed).1
      have nodup := order.differ b member
      refine moved.token _ (fun h => ?_) (fun h => ?_) (fun x other h => ?_)
      · rw [h] at nodup
        simp at nodup
      · rw [h] at nodup
        simp at nodup
      · have own := (open_ x other).1.1.1.2.1
        rw [← h, can.token.1.1] at own
        exact ready.before.program own.symm
    refine ⟨c', done, slot, account, moved.vault, moved.owes, moved.gone, fun b member => ?_, moved.others⟩
    exact moved.rent _ fun x other h => order.people b member (h ▸ List.mem_map_of_mem other)
  induction all generalizing c with
  | nil =>
    refine ⟨c, .done c, rfl, rfl, rfl, rfl, by simp, ?_, ?_, fun _ _ _ _ _ => rfl⟩
    · simp [paidTo]
    · simp [rentOf]
  | cons b rest ih =>
    obtain ⟨r, to⟩ := b
    have first : (r, to) ∈ (r, to) :: rest := List.mem_cons_self
    obtain ⟨d, rfl, mine, here, which, into, signs, ok⟩ :=
      claim_works ready order (open_ _ first).1 (open_ _ first).2
    obtain ⟨good', slot, step, order', rest_⟩ := claim_leaves d ok mine here which into signs ready order open_
    obtain ⟨c', done, slot', more⟩ := ih good' order' fun b member =>
      ⟨(rest_ b member).1, (rest_ b member).2.2.2.2⟩
    refine ⟨c', .step d mine here which into signs ok done, slot'.trans slot, ?_⟩
    have shares : (rest.map fun b => share d.after b.1) = rest.map fun b => share d.c b.1 :=
      List.map_congr_left fun b member => (rest_ b member).2.2.2.1
    have paid : ∀ k, paidTo d.after rest k = paidTo d.c rest k :=
      paidTo_congr fun b member => (rest_ b member).2.2.2.1
    have rents : ∀ k, rentOf d.after rest k = rentOf d.c rest k :=
      rentOf_congr (fun x h => by unfold bidder; rw [(rest_ x h).2.1]) fun x h => (rest_ x h).2.2.1
    have vaultKey := step.quoteVault
    refine ⟨more.quoteVault.trans vaultKey, ?_, ?_, fun b member => ?_, fun k notCfg notV notR => ?_,
      fun k notR => ?_, fun k notCfg notV notR notTo => ?_⟩
    · have now := more.vault
      have was := step.vault
      rw [shares] at now
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at was ⊢
      omega
    · have now := more.owes
      have was := step.owes
      rw [shares] at now
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at was ⊢
      omega
    · rcases List.mem_cons.mp member with rfl | member
      · have gone := step.gone _ (List.mem_cons_self)
        have none : lamports c' r = lamports d.after r + rentOf d.after rest r :=
          more.rent r fun x other h => (List.nodup_cons.mp order.once).1 (List.mem_map.mpr ⟨x, other, h.symm⟩)
        have nothing : rentOf d.after rest r = 0 := by
          rw [rents]
          unfold rentOf
          rw [List.filter_eq_nil_iff.mpr fun x other h => order.people x (.tail _ other)
            (by rw [of_decide_eq_true h]; exact List.mem_cons_self)]
          rfl
        unfold lamports at none
        rw [gone, nothing] at none
        exact UInt64.toNat_inj.mp none
      · exact more.gone b member
    · have now := more.token k notCfg (vaultKey ▸ notV) fun b member => notR b (.tail _ member)
      rw [now, step.token k notCfg notV fun b member => notR b (List.mem_singleton.mp member ▸ first), paid,
        paidTo_cons d.c (r, to) rest, Nat.add_assoc]
    · rw [more.rent k fun b member => notR b (.tail _ member),
        step.rent k fun b member => notR b (List.mem_singleton.mp member ▸ first), rents,
        rentOf_cons d.c (r, to) rest, Nat.add_assoc]
    · have now : c'.acctOrEmpty k = d.after.acctOrEmpty k := by
        refine more.others k notCfg (vaultKey ▸ notV) (fun b member => ?_) fun b member owed => ?_
        · unfold bidder
          rw [(rest_ b member).2.1]
          exact notR b (.tail _ member)
        · rw [(rest_ b member).2.2.2.1] at owed
          exact notTo b (.tail _ member) owed
      rw [now]
      exact step.others k notCfg notV (fun b member => notR b (List.mem_singleton.mp member ▸ first))
        fun b member => notTo b (List.mem_singleton.mp member ▸ first)

theorem everyShareIsPaid : EveryShareIsPaid :=
  fun _ _ _ _ _ backed addresses reward alone signer quote order open_ =>
    have ⟨_, ready⟩ := good backed addresses reward alone signer quote
    claims ready order open_

theorem everyBidderIsPaid : EveryBidderIsPaid := by
  intro dep c cfg authority all backed addresses reward alone signer quote bids order open_ running over
  obtain ⟨s, atC, pid, config, unsigned, ok, slot, ⟨_, good'⟩, order', vault, each⟩ :=
    settles backed addresses reward alone signer quote bids order open_ running over
  have settled : ∀ b ∈ all, (epochAt s.after (bidAt s.after b.1).epochAcc).settled = 1 := fun b member => by
    rw [(each b member).2.1]
    exact (each b member).2.2.1
  have shares : ∀ b ∈ all, share s.after b.1 = share c b.1 := fun b member => (each b member).2.2.2.1
  obtain ⟨c', done, slot', paid⟩ := claims good' order' fun b member => ⟨(each b member).1, settled b member⟩
  refine ⟨s, c', atC, pid, config, unsigned, ok, fun b member => ⟨(each b member).2.2.1, shares b member⟩, done,
    slot'.trans slot, paid, fun b member owed => ?_, ?_⟩
  · have same := paidTo_congr shares b.2
    rw [paid.arrives b member (shares b member ▸ owed), (each b member).2.2.2.2 owed, same]
  · have same : (all.map fun b => share s.after b.1) = all.map fun b => share c b.1 := List.map_congr_left shares
    rw [← same, paid.vault]
    exact vault

end Percolator.Reward.Proofs.EveryBidderPaid

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Reward.Proofs.EveryBidderPaid."
