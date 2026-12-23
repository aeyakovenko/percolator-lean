import Percolator.Incentives.Proofs.IncentivesLedger

/-! Every step keeps the invariant of `IncentivesLedger` (percolator-lean#275). -/

set_option autoImplicit false

namespace Percolator.Incentives.Ledger

/-! ## Every step keeps it -/

/-- Entries with different keys, each at most a different entry of `T`. -/
theorem total_match {α β κ : Type} [DecidableEq κ] (ka : α → κ) (kb : β → κ) (f : α → Nat) (g : β → Nat)
    (L : List α) : ∀ T : List β, (L.map ka).Nodup → (T.map kb).Nodup →
      (∀ a ∈ L, ∃ b ∈ T, kb b = ka a ∧ f a ≤ g b) → total f L ≤ total g T := by
  induction L with
  | nil => exact fun _ _ _ _ => Nat.zero_le _
  | cons a L ih =>
    intro T nodupL nodupT each
    rw [List.map_cons, List.nodup_cons] at nodupL
    obtain ⟨b, mb, same, le⟩ := each a List.mem_cons_self
    have rest := ih (T.filter fun c => kb c ≠ kb b) nodupL.2 (nodup_filter_map _ _ nodupT) fun x mx => by
      obtain ⟨y, my, eq_, le_⟩ := each x (List.mem_cons_of_mem _ mx)
      refine ⟨y, List.mem_filter.mpr ⟨my, decide_eq_true fun h => ?_⟩, eq_, le_⟩
      rw [eq_, same] at h
      exact nodupL.1 (h ▸ List.mem_map_of_mem mx)
    have := total_drop kb g nodupT mb
    simp only [total]
    omega

theorem total_mul {α : Type} (c : Nat) (f : α → Nat) (l : List α) : total (fun a => c * f a) l = c * total f l := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [total, ih, Nat.mul_add]

/-- A step that changes only weights, the rate and the reserve. -/
theorem Inv.weights {s : State} (h : Inv s) (targets : List Target) (rate : Pair) (reserve : Nat)
    (keys : (targets.map (·.key)).Nodup)
    (room : total (fun t => t.weight.reserved) targets ≤ reserve ∧ reserve ≤ FULL)
    (rateOk : rate.reserved ≤ FULL) (sameRate : rate.inForce s.now = s.rate.inForce s.now)
    (kept : ∀ t ∈ s.targets, 0 < t.weight.inForce s.now →
      ∃ u ∈ targets, u.key = t.key ∧ u.weight.inForce s.now = t.weight.inForce s.now) :
    Inv { s with targets := targets, rate := rate, reserve := reserve } := by
  refine ⟨keys, room, rateOk, h.poolKeys, h.receipts, h.pooled, fun p m => ?_, h.schedule, h.building,
    h.markerKeys, h.marked⟩
  have old := h.pool p m
  refine ⟨old.past, old.scores, old.shares, old.cap, old.late, fun running => ?_⟩
  obtain ⟨t, mt, key, live, within⟩ := old.current running
  obtain ⟨u, mu, ukey, weight⟩ := kept t mt live
  refine ⟨u, mu, ukey.trans key, ?_, ?_⟩
  · change 0 < u.weight.inForce s.now
    rw [weight]
    exact live
  · change p.cap ≤ s.config.schedule s.now * rate.inForce s.now / FULL * u.weight.inForce s.now / FULL
    rw [sameRate, weight]
    exact within

/-- Keys that are all different name one entry. -/
theorem eq_of_key {α κ : Type} (key : α → κ) {l : List α} (nodup : (l.map key).Nodup) {a b : α} (ma : a ∈ l)
    (mb : b ∈ l) (same : key b = key a) : b = a := by
  induction l with
  | nil => cases ma
  | cons c l ih =>
    rw [List.map_cons, List.nodup_cons] at nodup
    rcases List.mem_cons.mp ma with e | ma' <;> rcases List.mem_cons.mp mb with e' | mb'
    · rw [e, e']
    · exact absurd (List.mem_map.mpr ⟨b, mb', by rw [same, e]⟩) nodup.1
    · exact absurd (List.mem_map.mpr ⟨a, ma', by rw [← same, e']⟩) nodup.1
    · exact ih nodup.2 ma' mb'

/-- Replacing one target, keeping its weight in force. -/
theorem Inv.setTarget {s : State} (h : Inv s) (t : Target) (weight : Pair) (reserve : Nat) (here : t ∈ s.targets)
    (same : weight.inForce s.now = t.weight.inForce s.now) (ok : reserve ≤ FULL)
    (moved : reserve + t.weight.reserved = s.reserve + weight.reserved) :
    Inv { s with targets := Ledger.setTarget s.targets ⟨t.key, weight⟩, reserve := reserve } := by
  refine h.weights _ s.rate reserve ?_ ⟨?_, ok⟩ h.rate rfl fun u mu _ => ?_
  · unfold Ledger.setTarget
    rw [List.map_cons, List.nodup_cons]
    refine ⟨fun m => ?_, nodup_filter_map _ _ h.keys⟩
    obtain ⟨u, mu, key⟩ := List.mem_map.mp m
    exact of_decide_eq_true (List.mem_filter.mp mu).2 key
  · have drop : total (fun t => t.weight.reserved) (s.targets.filter fun u => u.key ≠ t.key) + t.weight.reserved =
        total (fun t => t.weight.reserved) s.targets := total_drop (·.key) _ h.keys here
    have := h.reserve.1
    simp only [Ledger.setTarget, total]
    omega
  · by_cases k : u.key = t.key
    · rw [eq_of_key (·.key) h.keys here mu k]
      exact ⟨_, List.mem_cons_self, rfl, same⟩
    · exact ⟨u, List.mem_cons_of_mem _ (List.mem_filter.mpr ⟨mu, decide_eq_true k⟩), rfl, rfl⟩

theorem Inv.newTarget {s : State} (h : Inv s) (t : Target) (fresh : Fresh s t.key)
    (ok : s.reserve + t.weight.reserved ≤ FULL) :
    Inv { s with targets := t :: s.targets, reserve := s.reserve + t.weight.reserved } := by
  refine h.weights _ s.rate _ ?_ ⟨?_, ok⟩ h.rate rfl fun u mu _ => ⟨u, List.mem_cons_of_mem _ mu, rfl, rfl⟩
  · rw [List.map_cons, List.nodup_cons]
    refine ⟨fun m => ?_, h.keys⟩
    obtain ⟨u, mu, key⟩ := List.mem_map.mp m
    exact fresh u mu key
  · have := h.reserve.1
    simp only [total]
    omega

/-- Dropping and changing checkpoints never breaks a pool, as long as its unclaimed score does not grow. -/
theorem PoolOk.fewer {s s' : State} {p : Pool} (ok : PoolOk s p) (slot : s'.slot = s.slot)
    (config : s'.config = s.config) (rate : s'.rate = s.rate) (targets : s'.targets = s.targets)
    (less : s'.unclaimed p ≤ s.unclaimed p) : PoolOk s' p := by
  have now : s'.now = s.now := by
    unfold State.now
    rw [slot, config]
  refine ⟨now ▸ ok.past, Nat.le_trans less ok.scores, ?_, ok.cap, by rw [slot, config]; exact ok.late, ?_⟩
  · exact Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ less) _) ok.shares
  · have budget : s'.budget = s.budget := by
      unfold State.budget
      rw [now, config, rate]
    rw [now, budget, targets]
    exact ok.current

theorem capOf_set (l : List Pool) (nodup : (l.map Pool.key).Nodup) (p p' : Pool) (here : p ∈ l)
    (key : p'.key = p.key) (cap : p'.cap = p.cap) (e : Nat) :
    total (·.cap) ((setPool l p').filter fun q => q.epoch = e) = total (·.cap) (l.filter fun q => q.epoch = e) := by
  have epoch : p'.epoch = p.epoch := (Prod.mk.inj key).2
  have swap : (l.filter fun q => q.key ≠ p'.key).filter (fun q => q.epoch = e) =
      (l.filter fun q => q.epoch = e).filter fun q => q.key ≠ p.key := by
    simp only [List.filter_filter, key, Bool.and_comm]
  unfold setPool
  by_cases at_ : p'.epoch = e
  · rw [List.filter_cons_of_pos (by simpa using at_), total, swap, cap, Nat.add_comm]
    exact total_drop Pool.key _ (nodup_filter_map _ _ nodup)
      (List.mem_filter.mpr ⟨here, decide_eq_true (epoch ▸ at_)⟩)
  · rw [List.filter_cons_of_neg (by simpa using at_), swap, List.filter_eq_self.mpr]
    intro q mq
    refine decide_eq_true fun h => at_ ?_
    rw [epoch, ← (Prod.mk.inj h).2]
    exact of_decide_eq_true (List.mem_filter.mp mq).2

theorem setPool_keys (l : List Pool) (nodup : (l.map Pool.key).Nodup) (p : Pool) :
    ((setPool l p).map Pool.key).Nodup := by
  unfold setPool
  rw [List.map_cons, List.nodup_cons]
  refine ⟨fun m => ?_, nodup_filter_map _ _ nodup⟩
  obtain ⟨q, mq, key⟩ := List.mem_map.mp m
  exact of_decide_eq_true (List.mem_filter.mp mq).2 key

theorem setPool_has (l : List Pool) (p : Pool) (same : ∀ q ∈ l, q.key = p.key → q.cap = p.cap) (q : Pool)
    (m : q ∈ l) : ∃ r ∈ setPool l p, r.target = q.target ∧ r.epoch = q.epoch ∧ r.cap = q.cap := by
  by_cases k : q.key = p.key
  · exact ⟨p, List.mem_cons_self, (Prod.mk.inj k).1.symm, (Prod.mk.inj k).2.symm, (same q m k).symm⟩
  · exact ⟨q, List.mem_cons_of_mem _ (List.mem_filter.mpr ⟨m, decide_eq_true k⟩), rfl, rfl, rfl⟩

theorem setCheckpoint_receipts (l : List Checkpoint) (nodup : (l.map (·.receipt)).Nodup) (k : Checkpoint) :
    ((setCheckpoint l k).map (·.receipt)).Nodup := by
  unfold setCheckpoint
  rw [List.map_cons, List.nodup_cons]
  refine ⟨fun m => ?_, nodup_filter_map _ _ nodup⟩
  obtain ⟨j, mj, same⟩ := List.mem_map.mp m
  exact of_decide_eq_true (List.mem_filter.mp mj).2 same

/-- The unclaimed score of pool `q` after the checkpoint `k` of one receipt is replaced. -/
theorem unclaimed_set (l : List Checkpoint) (k : Checkpoint) (q : Pool) :
    total (·.score) ((setCheckpoint l k).filter fun j =>
        j.target = q.target ∧ j.epoch = q.epoch ∧ j.claimed = false) =
      (if k.target = q.target ∧ k.epoch = q.epoch ∧ k.claimed = false then k.score else 0) +
      total (·.score) ((l.filter fun j => j.target = q.target ∧ j.epoch = q.epoch ∧ j.claimed = false).filter
        fun j => j.receipt ≠ k.receipt) := by
  have swap : (l.filter fun j => j.receipt ≠ k.receipt).filter (fun j =>
        j.target = q.target ∧ j.epoch = q.epoch ∧ j.claimed = false) =
      (l.filter fun j => j.target = q.target ∧ j.epoch = q.epoch ∧ j.claimed = false).filter
        fun j => j.receipt ≠ k.receipt := by
    simp only [List.filter_filter, Bool.and_comm]
  unfold setCheckpoint
  by_cases c : k.target = q.target ∧ k.epoch = q.epoch ∧ k.claimed = false
  · rw [List.filter_cons_of_pos (by simpa using c), total, swap, ite_eq_left c]
  · rw [List.filter_cons_of_neg (by simpa using c), swap, ite_eq_right c, Nat.zero_add]

/-- A claim fits under its pool's cap: nobody who scored is refused for it. -/
theorem claim_fits {s : State} (h : Inv s) (p : Pool) (k : Checkpoint) (pool : p ∈ s.pools)
    (here : k ∈ s.checkpoints) (target : k.target = p.target) (epoch : k.epoch = p.epoch)
    (first : k.claimed = false) (some_ : 0 < k.score) :
    0 < p.total ∧ k.score ≤ s.unclaimed p ∧ p.minted + k.score * p.cap / p.total ≤ p.cap := by
  have ok := h.pool p pool
  have counted : k.score ≤ s.unclaimed p :=
    total_mem (·.score) (List.mem_filter.mpr ⟨here, decide_eq_true ⟨target, epoch, first⟩⟩)
  have positive : 0 < p.total := Nat.lt_of_lt_of_le some_ (Nat.le_trans counted ok.scores)
  refine ⟨positive, counted, Nat.le_of_mul_le_mul_right ?_ positive⟩
  have floor := Nat.div_mul_le_self (k.score * p.cap) p.total
  have part := Nat.mul_le_mul_right p.cap counted
  have := ok.shares
  rw [Nat.add_mul, Nat.mul_comm p.cap p.total]
  omega

/-- What every apply does to the markers. -/
theorem Inv.mark {s : State} (h : Inv s) (proposal votingEnd : Nat) (on : s.started = true)
    (once : s.Applicable proposal votingEnd) : Inv (s.mark proposal votingEnd) := by
  refine ⟨h.keys, h.reserve, h.rate, h.poolKeys, h.receipts, h.pooled, fun p m => ?_, h.schedule,
    fun off => absurd (on.symm.trans off) (by decide), ?_, fun r m => ?_⟩
  · have old := h.pool p m
    exact ⟨old.past, old.scores, old.shares, old.cap, old.late, old.current⟩
  · change ((_ :: s.markers).map (·.proposal)).Nodup
    rw [List.map_cons, List.nodup_cons]
    refine ⟨fun m => ?_, h.markerKeys⟩
    obtain ⟨n, mn, same⟩ := List.mem_map.mp m
    exact once.1 n mn same
  · rcases List.mem_cons.mp m with rfl | m
    · exact .inl List.mem_cons_self
    · exact (h.marked r m).imp_left (List.mem_cons_of_mem _)

theorem keeps {s s' : State} (h : Inv s) (step : Step s s') : Inv s' := by
  cases step with
  | time slot later =>
    have mono : s.now ≤ ({ s with slot := slot } : State).now :=
      Nat.div_le_div_right (Nat.sub_le_sub_right later _)
    refine ⟨h.keys, h.reserve, h.rate, h.poolKeys, h.receipts, h.pooled, fun p m => ?_, h.schedule, h.building,
      h.markerKeys, fun r m => (h.marked r m).imp_right fun gone => Nat.le_trans gone later⟩
    have old := h.pool p m
    refine ⟨Nat.le_trans old.past mono, old.scores, old.shares, old.cap,
      fun minted => Nat.le_trans (old.late minted) later, fun running => ?_⟩
    have same : ({ s with slot := slot } : State).now = s.now :=
      Nat.le_antisymm (running ▸ old.past) mono
    unfold State.budget
    rw [same]
    exact old.current (running.trans same)
  | addFirst key weight last building fresh room =>
    obtain ⟨noPools, noChecks⟩ := h.building building
    refine ⟨?_, ⟨?_, room⟩, h.rate, h.poolKeys, h.receipts, ?_, ?_, ?_, fun _ => ⟨noPools, noChecks⟩,
      h.markerKeys, h.marked⟩
    · rw [List.map_cons, List.nodup_cons]
      refine ⟨fun m => ?_, h.keys⟩
      obtain ⟨u, mu, same⟩ := List.mem_map.mp m
      exact fresh u mu same
    · have := h.reserve.1
      have new : Pair.reserved ⟨weight, 0, 0⟩ = weight := by simp [Pair.reserved]
      simp only [total, new]
      omega
    · intro k m
      simp [noChecks] at m
    · intro p m
      simp [noPools] at m
    · intro e
      simp [State.capOf, noPools, total]
  | applyRate v proposal votingEnd on delay once ok =>
    replace h := h.mark proposal votingEnd on once
    have old := h.rate
    have force := Nat.le_trans (s.rate.inForce_le s.now) old
    refine h.weights s.targets _ s.reserve h.keys h.reserve ?_ ?_ fun t m _ => ⟨t, m, rfl, rfl⟩
    · unfold Pair.reserved
      split <;> assumption
    · have future : ¬ s.now + s.config.delay ≤ s.now := by omega
      change Pair.inForce ⟨_, v, _⟩ s.now = _
      unfold Pair.inForce
      rw [ite_eq_right fun c => future c.2]
      rfl
  | applyWeight t v reserve proposal votingEnd on delay once here ok moved =>
    replace h := h.mark proposal votingEnd on once
    refine h.setTarget t _ reserve here ?_ ok moved
    have future : ¬ s.now + s.config.delay ≤ s.now := by omega
    unfold Pair.inForce
    rw [ite_eq_right fun c => future c.2]
    rfl
  | applyNew key v proposal votingEnd on delay once fresh ok =>
    replace h := h.mark proposal votingEnd on once
    have held : Pair.reserved ⟨0, v, s.now + s.config.delay⟩ = v := by
      have set_ : s.now + s.config.delay ≠ 0 := by omega
      unfold Pair.reserved
      split
      · rfl
      · rename_i no
        exact (Nat.eq_zero_of_not_pos fun pos => no ⟨set_, pos⟩).symm
    have := h.newTarget ⟨key, 0, v, s.now + s.config.delay⟩ fresh (by rw [held]; exact ok)
    rwa [held] at this
  | closeApplied m here late =>
    refine ⟨h.keys, h.reserve, h.rate, h.poolKeys, h.receipts, h.pooled, fun p mp => ?_, h.schedule, h.building,
      nodup_filter_map _ _ h.markerKeys, fun r mr => ?_⟩
    · have old := h.pool p mp
      exact ⟨old.past, old.scores, old.shares, old.cap, old.late, old.current⟩
    · rcases h.marked r mr with kept | gone
      · by_cases same : r.1 = m.proposal
        · have is : m = ⟨r.1, s.config.deadline r.2⟩ := eq_of_key (·.proposal) h.markerKeys kept here same.symm
          rw [is] at late
          exact .inr late
        · exact .inl (List.mem_filter.mpr ⟨kept, decide_eq_true same⟩)
      · exact .inr gone
  | vetoRate on pending =>
    have old : s.rate.active ≤ FULL := by
      have := h.rate
      unfold Pair.reserved at this
      split at this
      · rename_i up
        exact Nat.le_of_lt (Nat.lt_of_lt_of_le up.2 this)
      · exact this
    refine h.weights s.targets _ s.reserve h.keys h.reserve ?_ ?_ fun t m _ => ⟨t, m, rfl, rfl⟩
    · simpa [Pair.reserved] using old
    · have future : ¬ s.rate.activate ≤ s.now := by omega
      change Pair.inForce ⟨_, 0, 0⟩ s.now = _
      unfold Pair.inForce
      rw [ite_eq_right fun c => c.1 rfl, ite_eq_right fun c => future c.2]
  | vetoWeight t reserve on here pending moved =>
    have held : Pair.reserved ⟨t.weight.active, 0, 0⟩ = t.weight.active := by simp [Pair.reserved]
    have bound : t.weight.active ≤ t.weight.reserved := by
      unfold Pair.reserved
      split
      · rename_i up
        exact Nat.le_of_lt up.2
      · exact Nat.le_refl _
    refine h.setTarget t _ reserve here ?_ (by have := h.reserve.2; omega) (by rw [held]; exact moved)
    have future : ¬ t.weight.activate ≤ s.now := by omega
    unfold Pair.inForce
    rw [ite_eq_right fun c => c.1 rfl, ite_eq_right fun c => future c.2]
  | vetoNew t reserve on here pending never moved =>
    have drop : total (fun t => t.weight.reserved) (s.targets.filter fun u => u.key ≠ t.key) + t.weight.reserved =
        total (fun t => t.weight.reserved) s.targets := total_drop (·.key) _ h.keys here
    have room := h.reserve
    refine h.weights _ s.rate reserve (nodup_filter_map _ _ h.keys) ⟨by omega, by omega⟩ h.rate rfl
      fun u mu live => ?_
    by_cases k : u.key = t.key
    · rw [eq_of_key (·.key) h.keys here mu k] at live
      have future : ¬ t.weight.activate ≤ s.now := by omega
      unfold Pair.inForce at live
      rw [ite_eq_right fun c => future c.2, never] at live
      cases live
    · exact ⟨u, List.mem_filter.mpr ⟨mu, decide_eq_true k⟩, rfl, rfl⟩
  | openPool t on here unused live =>
    let new : Pool := ⟨t.key, s.now, s.budget * t.weight.inForce s.now / FULL, 0, 0⟩
    have empty : s.unclaimed new = 0 := by
      unfold State.unclaimed
      rw [List.filter_eq_nil_iff.mpr]
      · rfl
      intro k m c
      obtain ⟨target, epoch, _⟩ := of_decide_eq_true c
      obtain ⟨p, mp, pt, pe, _⟩ := h.pooled k m
      exact unused p mp (Prod.ext (pt.trans target) (pe.trans epoch))
    have keys : ((new :: s.pools).map Pool.key).Nodup := by
      rw [List.map_cons, List.nodup_cons]
      refine ⟨fun m => ?_, h.poolKeys⟩
      obtain ⟨p, mp, same⟩ := List.mem_map.mp m
      exact unused p mp same
    have pools : ∀ p ∈ new :: s.pools,
        PoolOk { s with pools := new :: s.pools } p := by
      intro p m
      rcases List.mem_cons.mp m with e | m
      · subst e
        refine ⟨Nat.le_refl _, ?_, ?_, Nat.zero_le _, fun c => absurd c (Nat.lt_irrefl 0),
          fun _ => ⟨t, here, rfl, live, Nat.le_refl _⟩⟩
        · exact Nat.le_of_eq empty
        · change 0 * 0 + s.unclaimed new * new.cap ≤ 0 * new.cap
          simp [empty]
      · have old := h.pool p m
        exact ⟨old.past, old.scores, old.shares, old.cap, old.late, old.current⟩
    refine ⟨h.keys, h.reserve, h.rate, keys, h.receipts, fun k m => ?_, pools, fun e => ?_,
      fun off => by simp [on] at off, h.markerKeys, h.marked⟩
    · obtain ⟨p, mp, rest⟩ := h.pooled k m
      exact ⟨p, List.mem_cons_of_mem _ mp, rest⟩
    · change total (·.cap) ((new :: s.pools).filter fun p => p.epoch = e) ≤ s.config.schedule e
      by_cases running : s.now = e
      · subst running
        have shares : total (fun p => FULL * p.cap) ((new :: s.pools).filter fun p => p.epoch = s.now) ≤
            total (fun t => s.budget * t.weight.inForce s.now) s.targets := by
          refine total_match (·.target) (·.key) _ _ _ _ ?_ h.keys fun p m => ?_
          · have same : ((new :: s.pools).filter fun p => p.epoch = s.now).map (·.target) =
                (((new :: s.pools).filter fun p => p.epoch = s.now).map Pool.key).map Prod.fst := by
              simp [Pool.key, Function.comp_def]
            rw [same, List.Nodup, List.pairwise_map]
            refine (nodup_filter_map Pool.key (fun p => p.epoch = s.now) keys).imp_of_mem ?_
            intro a b ma mb apart sameTarget
            obtain ⟨p, mp, rfl⟩ := List.mem_map.mp ma
            obtain ⟨q, mq, rfl⟩ := List.mem_map.mp mb
            have ep := of_decide_eq_true (List.mem_filter.mp mp).2
            have eq_ := of_decide_eq_true (List.mem_filter.mp mq).2
            exact apart (Prod.ext sameTarget (ep.trans eq_.symm))
          · obtain ⟨mp, epoch⟩ := List.mem_filter.mp m
            obtain ⟨u, mu, key, _, within⟩ := (pools p mp).current (of_decide_eq_true epoch)
            exact ⟨u, mu, key, Nat.le_trans (Nat.mul_le_mul_left _ within) (Nat.mul_div_le _ _)⟩
        have weights : total (fun t => t.weight.inForce s.now) s.targets ≤ FULL :=
          Nat.le_trans (total_le _ _ fun t _ => t.weight.inForce_le _) (Nat.le_trans h.reserve.1 h.reserve.2)
        rw [total_mul, total_mul] at shares
        have sum := Nat.le_of_mul_le_mul_left
          (Nat.le_trans shares (Nat.le_trans (Nat.mul_le_mul_left _ weights) (Nat.le_of_eq (Nat.mul_comm _ _))))
          (by decide : 0 < FULL)
        refine Nat.le_trans sum (Nat.div_le_of_le_mul ?_)
        rw [Nat.mul_comm FULL]
        exact Nat.mul_le_mul_left _ (Nat.le_trans (s.rate.inForce_le _) h.rate)
      · rw [List.filter_cons_of_neg (by simpa [new] using running)]
        exact h.schedule e
  | submit p receipt added old on pool early capped found =>
    let base := carried old p.epoch
    let k' : Checkpoint := ⟨receipt, p.target, p.epoch, base + added, false⟩
    let p' : Pool := { p with total := p.total + added }
    have okp := h.pool p pool
    have noMint : p.minted = 0 :=
      Nat.eq_zero_of_not_pos fun pos => absurd (okp.late pos) (Nat.not_le.mpr early)
    have grown : total (·.score) ((setCheckpoint s.checkpoints k').filter fun j =>
        j.target = p.target ∧ j.epoch = p.epoch ∧ j.claimed = false) ≤ s.unclaimed p + added := by
      rw [unclaimed_set, ite_eq_left ⟨rfl, rfl, rfl⟩]
      change base + added + _ ≤ _
      suffices base + total (·.score) ((s.checkpoints.filter fun j =>
          j.target = p.target ∧ j.epoch = p.epoch ∧ j.claimed = false).filter fun j => j.receipt ≠ receipt) ≤
          s.unclaimed p by
        change base + added + total (·.score) ((s.checkpoints.filter fun j =>
          j.target = p.target ∧ j.epoch = p.epoch ∧ j.claimed = false).filter fun j => j.receipt ≠ receipt) ≤ _
        omega
      have less := total_filter_le (fun j : Checkpoint => j.score) (fun j => decide (j.receipt ≠ receipt))
        (s.checkpoints.filter fun j => j.target = p.target ∧ j.epoch = p.epoch ∧ j.claimed = false)
      cases old with
      | none =>
        change 0 + _ ≤ _
        rw [Nat.zero_add]
        exact less
      | some k =>
        obtain ⟨mk, receipt_, target, _, fresh⟩ := found
        by_cases same : k.epoch = p.epoch
        · have m : k ∈ s.checkpoints.filter fun j =>
              j.target = p.target ∧ j.epoch = p.epoch ∧ j.claimed = false :=
            List.mem_filter.mpr ⟨mk, decide_eq_true ⟨target, same, fresh same⟩⟩
          have drop := total_drop (·.receipt) (·.score) (nodup_filter_map _ _ h.receipts) m
          rw [receipt_] at drop
          have eq_ : base = k.score := ite_eq_left same
          unfold State.unclaimed
          omega
        · have eq_ : base = 0 := ite_eq_right same
          rw [eq_, Nat.zero_add]
          exact less
    have other : ∀ q ∈ s.pools, q.key ≠ p.key →
        total (·.score) ((setCheckpoint s.checkpoints k').filter fun j =>
          j.target = q.target ∧ j.epoch = q.epoch ∧ j.claimed = false) ≤ s.unclaimed q := by
      intro q _ apart
      rw [unclaimed_set, ite_eq_right fun c => apart (Prod.ext c.1.symm c.2.1.symm), Nat.zero_add]
      exact total_filter_le (fun j : Checkpoint => j.score) _ _
    refine ⟨h.keys, h.reserve, h.rate, setPool_keys _ h.poolKeys _, setCheckpoint_receipts _ h.receipts _,
      fun k m => ?_, fun q m => ?_, fun e => ?_, fun off => by simp [on] at off, h.markerKeys, h.marked⟩
    · rcases List.mem_cons.mp m with e | m
      · subst e
        exact ⟨p', List.mem_cons_self, rfl, rfl, capped⟩
      · obtain ⟨q, mq, qt, qe, qc⟩ := h.pooled k (List.mem_filter.mp m).1
        obtain ⟨r, mr, rt, re, rc⟩ := setPool_has s.pools p' (fun x mx same => by
          rw [eq_of_key Pool.key h.poolKeys pool mx same]) q mq
        exact ⟨r, mr, rt.trans qt, re.trans qe, rc ▸ qc⟩
    · rcases List.mem_cons.mp m with e | m
      · subst e
        refine ⟨okp.past, Nat.le_trans grown (Nat.add_le_add_right okp.scores _), ?_, okp.cap, okp.late,
          okp.current⟩
        change p.minted * (p.total + added) + _ * p.cap ≤ (p.total + added) * p.cap
        rw [noMint, Nat.zero_mul, Nat.zero_add]
        exact Nat.mul_le_mul_right _ (Nat.le_trans grown (Nat.add_le_add_right okp.scores _))
      · obtain ⟨mq, apart⟩ := List.mem_filter.mp m
        exact (h.pool q mq).fewer (s' := { s with pools := setPool s.pools p', checkpoints := _ }) rfl rfl rfl rfl
          (other q mq (of_decide_eq_true apart))
    · change total (·.cap) ((setPool s.pools p').filter fun q => q.epoch = e) ≤ _
      rw [capOf_set s.pools h.poolKeys p p' pool rfl rfl]
      exact h.schedule e
  | claim p k on pool here target epoch late first some_ =>
    let k' : Checkpoint := { k with claimed := true }
    let p' : Pool := { p with minted := p.minted + k.score * p.cap / p.total }
    have okp := h.pool p pool
    obtain ⟨positive, counted, fits⟩ := claim_fits h p k pool here target epoch first some_
    let after : State := { s with checkpoints := setCheckpoint s.checkpoints k' }
    have less : ∀ q : Pool, after.unclaimed q ≤ s.unclaimed q := by
      intro q
      change total (·.score) ((setCheckpoint s.checkpoints k').filter _) ≤ _
      rw [unclaimed_set, ite_eq_right fun c => Bool.noConfusion c.2.2, Nat.zero_add]
      exact total_filter_le (fun j : Checkpoint => j.score) _ _
    have left : after.unclaimed p + k.score = s.unclaimed p := by
      change total (·.score) ((setCheckpoint s.checkpoints k').filter _) + k.score = _
      rw [unclaimed_set, ite_eq_right fun c => Bool.noConfusion c.2.2, Nat.zero_add]
      have m : k ∈ s.checkpoints.filter fun j => j.target = p.target ∧ j.epoch = p.epoch ∧ j.claimed = false :=
        List.mem_filter.mpr ⟨here, decide_eq_true ⟨target, epoch, first⟩⟩
      exact total_drop (·.receipt) (·.score) (nodup_filter_map _ _ h.receipts) m
    refine ⟨h.keys, h.reserve, h.rate, setPool_keys _ h.poolKeys _, setCheckpoint_receipts _ h.receipts _,
      fun j m => ?_, fun q m => ?_, fun e => ?_, fun off => by simp [on] at off, h.markerKeys, h.marked⟩
    · have pooled : ∃ q ∈ s.pools, q.target = j.target ∧ q.epoch = j.epoch ∧ 0 < q.cap := by
        rcases List.mem_cons.mp m with e | m
        · subst e
          exact h.pooled k here
        · exact h.pooled j (List.mem_filter.mp m).1
      obtain ⟨q, mq, qt, qe, qc⟩ := pooled
      obtain ⟨r, mr, rt, re, rc⟩ := setPool_has s.pools p' (fun x mx same => by
        rw [eq_of_key Pool.key h.poolKeys pool mx same]) q mq
      exact ⟨r, mr, rt.trans qt, re.trans qe, rc ▸ qc⟩
    · rcases List.mem_cons.mp m with e | m
      · subst e
        refine ⟨okp.past, ?_, ?_, fits, fun _ => late, okp.current⟩
        · exact Nat.le_trans (less p) okp.scores
        · change (p.minted + k.score * p.cap / p.total) * p.total + after.unclaimed p * p.cap ≤ p.total * p.cap
          have floor := Nat.div_mul_le_self (k.score * p.cap) p.total
          have split := congrArg (· * p.cap) left
          simp only [Nat.add_mul] at split ⊢
          have := okp.shares
          omega
      · obtain ⟨mq, _⟩ := List.mem_filter.mp m
        exact (h.pool q mq).fewer (s' := { s with pools := setPool s.pools p', checkpoints := _ }) rfl rfl rfl rfl
          (less q)
    · change total (·.cap) ((setPool s.pools p').filter fun q => q.epoch = e) ≤ _
      rw [capOf_set s.pools h.poolKeys p p' pool rfl rfl]
      exact h.schedule e
  | close k on here late =>
    have less : ∀ q : Pool, ({ s with checkpoints := s.checkpoints.filter fun j => j.receipt ≠ k.receipt } :
        State).unclaimed q ≤ s.unclaimed q := by
      intro q
      have swap : (s.checkpoints.filter fun j => j.receipt ≠ k.receipt).filter (fun j =>
            j.target = q.target ∧ j.epoch = q.epoch ∧ j.claimed = false) =
          (s.checkpoints.filter fun j => j.target = q.target ∧ j.epoch = q.epoch ∧ j.claimed = false).filter
            fun j => j.receipt ≠ k.receipt := by
        simp only [List.filter_filter, Bool.and_comm]
      unfold State.unclaimed
      rw [swap]
      exact total_filter_le (fun j : Checkpoint => j.score) _ _
    exact ⟨h.keys, h.reserve, h.rate, h.poolKeys, nodup_filter_map _ _ h.receipts,
      fun j m => h.pooled j (List.mem_filter.mp m).1,
      fun q m => (h.pool q m).fewer rfl rfl rfl rfl (less q), h.schedule, fun off => by simp [on] at off,
        h.markerKeys, h.marked⟩

/-- What a claim asks of the pool and the claimer cannot change: a scored pool has a cap, and one the schedule can
give. With `claim_fits`, whoever scored can claim. -/
theorem scored_cap {s : State} (h : Inv s) (p : Pool) (k : Checkpoint) (pool : p ∈ s.pools)
    (here : k ∈ s.checkpoints) (target : k.target = p.target) (epoch : k.epoch = p.epoch) :
    0 < p.cap ∧ p.cap ≤ s.config.terminal := by
  obtain ⟨q, mq, qt, qe, qc⟩ := h.pooled k here
  have same : q = p := eq_of_key Pool.key h.poolKeys pool mq (Prod.ext (qt.trans target) (qe.trans epoch))
  refine ⟨same ▸ qc, Nat.le_trans ?_ (Nat.le_trans (h.schedule p.epoch) (s.config.within _))⟩
  have m : p ∈ s.pools.filter fun q => q.epoch = p.epoch := List.mem_filter.mpr ⟨pool, decide_eq_true rfl⟩
  exact total_mem (·.cap) m

/-- All claims of one epoch, over all targets, are within the schedule. -/
theorem minted_within_schedule {s : State} (h : Inv s) (e : Nat) :
    total (·.minted) (s.pools.filter fun p => p.epoch = e) ≤ s.config.schedule e :=
  Nat.le_trans (total_le _ _ fun p m => (h.pool p (List.mem_filter.mp m).1).cap) (h.schedule e)

/-! ## Nothing changes the running epoch -/

/-- The weight in force for `key` in an epoch; `0` without a target. -/
def State.weightOf (s : State) (key epoch : Nat) : Nat :=
  total (fun t => if t.key = key then t.weight.inForce epoch else 0) s.targets

theorem weight_set {s : State} (h : Inv s) (t : Target) (w : Pair) (here : t ∈ s.targets) (e key : Nat)
    (same : w.inForce e = t.weight.inForce e) :
    total (fun u => if u.key = key then u.weight.inForce e else 0) (setTarget s.targets ⟨t.key, w⟩) =
      s.weightOf key e := by
  have drop := total_drop (·.key) (fun u => if u.key = key then u.weight.inForce e else 0) h.keys here
  unfold State.weightOf
  simp only [setTarget, total, same]
  omega

/-- Once a distributor runs, no step changes the rate or a weight in force for the running epoch. -/
theorem in_force_fixed {s s' : State} (h : Inv s) (step : Step s s') (on : s.started = true) :
    s'.rate.inForce s.now = s.rate.inForce s.now ∧ ∀ key, s'.weightOf key s.now = s.weightOf key s.now := by
  have future : 1 ≤ s.config.delay → ¬ s.now + s.config.delay ≤ s.now := by omega
  cases step with
  | addFirst _ _ _ building => simp [on] at building
  | applyRate v _ _ _ delay _ ok =>
    refine ⟨?_, fun _ => rfl⟩
    change Pair.inForce ⟨_, v, _⟩ s.now = _
    unfold Pair.inForce
    rw [ite_eq_right fun c => future delay c.2]
  | applyWeight t v reserve _ _ _ delay _ here =>
    refine ⟨rfl, fun key => weight_set h t _ here s.now key ?_⟩
    unfold Pair.inForce
    rw [ite_eq_right fun c => future delay c.2]
  | applyNew new v _ _ _ delay =>
    refine ⟨rfl, fun key => ?_⟩
    have none_ : Pair.inForce ⟨0, v, s.now + s.config.delay⟩ s.now = 0 := by
      unfold Pair.inForce
      rw [ite_eq_right fun c => future delay c.2]
    change (if new = key then Pair.inForce ⟨0, v, s.now + s.config.delay⟩ s.now else 0) + s.weightOf key s.now = _
    rw [none_, ite_self, Nat.zero_add]
  | vetoRate _ pending =>
    refine ⟨?_, fun _ => rfl⟩
    have later : ¬ s.rate.activate ≤ s.now := by omega
    change Pair.inForce ⟨_, 0, 0⟩ s.now = _
    unfold Pair.inForce
    rw [ite_eq_right fun c => c.1 rfl, ite_eq_right fun c => later c.2]
  | vetoWeight t reserve _ here pending =>
    refine ⟨rfl, fun key => weight_set h t _ here s.now key ?_⟩
    have later : ¬ t.weight.activate ≤ s.now := by omega
    unfold Pair.inForce
    rw [ite_eq_right fun c => c.1 rfl, ite_eq_right fun c => later c.2]
  | vetoNew t reserve _ here pending never =>
    refine ⟨rfl, fun key => ?_⟩
    have later : ¬ t.weight.activate ≤ s.now := by omega
    have none_ : t.weight.inForce s.now = 0 := by
      unfold Pair.inForce
      rw [ite_eq_right fun c => later c.2, never]
    have drop := total_drop (·.key) (fun u => if u.key = key then u.weight.inForce s.now else 0) h.keys here
    simp only [none_, ite_self, Nat.add_zero] at drop
    exact drop
  | time => exact ⟨rfl, fun _ => rfl⟩
  | closeApplied => exact ⟨rfl, fun _ => rfl⟩
  | openPool => exact ⟨rfl, fun _ => rfl⟩
  | submit => exact ⟨rfl, fun _ => rfl⟩
  | claim => exact ⟨rfl, fun _ => rfl⟩
  | close => exact ⟨rfl, fun _ => rfl⟩

/-- Any run of instructions and passing time. -/
inductive Steps : State → State → Prop where
  | refl (s : State) : Steps s s
  | tail {a b c : State} : Steps a b → Step b c → Steps a c

theorem running {s s' : State} (step : Step s s') (on : s.started = true) :
    s'.started = true ∧ s'.config = s.config ∧ s.slot ≤ s'.slot := by
  cases step with
  | addFirst _ _ _ building => simp [on] at building
  | time _ later => exact ⟨on, rfl, later⟩
  | _ => exact ⟨on, rfl, Nat.le_refl _⟩

/-- While an epoch runs, its rate and every weight in force stay what they were at any earlier moment of it. -/
theorem in_force_for_epoch {s s' : State} (h : Inv s) (on : s.started = true) (run : Steps s s')
    (same : s'.now = s.now) :
    s'.rate.inForce s.now = s.rate.inForce s.now ∧ ∀ key, s'.weightOf key s.now = s.weightOf key s.now := by
  have along : ∀ {t}, Steps s t → Inv t ∧ t.started = true ∧ t.config = s.config ∧ s.slot ≤ t.slot := by
    intro t r
    induction r with
    | refl => exact ⟨h, on, rfl, Nat.le_refl _⟩
    | tail _ step ih =>
      obtain ⟨inv, on_, config, later⟩ := ih
      obtain ⟨on', config', later'⟩ := running step on_
      exact ⟨keeps inv step, on', config'.trans config, Nat.le_trans later later'⟩
  have mono : ∀ {a b : State}, a.config = b.config → a.slot ≤ b.slot → a.now ≤ b.now := by
    intro a b config later
    unfold State.now
    rw [config]
    exact Nat.div_le_div_right (Nat.sub_le_sub_right later _)
  induction run with
  | refl => exact ⟨rfl, fun _ => rfl⟩
  | @tail b c before step ih =>
    obtain ⟨inv, on_, config, later⟩ := along before
    obtain ⟨_, config', later'⟩ := running step on_
    have atB : b.now = s.now :=
      Nat.le_antisymm (same ▸ mono config'.symm later') (mono config.symm later)
    have one := in_force_fixed inv step on_
    have two := ih atB
    rw [atB] at one
    exact ⟨one.1.trans two.1, fun key => (one.2 key).trans (two.2 key)⟩

/-! ## Once per proposal -/

theorem remembered {s s' : State} (run : Steps s s') {r : Nat × Nat} (m : r ∈ s.applied) :
    r ∈ s'.applied ∧ s'.config.delay = s.config.delay ∧ s'.config.length = s.config.length := by
  induction run with
  | refl => exact ⟨m, rfl, rfl⟩
  | tail _ step ih =>
    obtain ⟨there, delay, length⟩ := ih
    cases step with
    | applyRate => exact ⟨List.mem_cons_of_mem _ there, delay, length⟩
    | applyWeight => exact ⟨List.mem_cons_of_mem _ there, delay, length⟩
    | applyNew => exact ⟨List.mem_cons_of_mem _ there, delay, length⟩
    | _ => exact ⟨there, delay, length⟩

theorem keeps_along {s s' : State} (h : Inv s) (run : Steps s s') : Inv s' := by
  induction run with
  | refl => exact h
  | tail _ step ih => exact keeps ih step

/-- Every step that applies a proposal asks the same, whether it sets the rate or a weight (`Apply`) or adds a target
(`AddTarget`). With `applies_once`, no two such steps take the same proposal, of either kind of pair. -/
theorem applying {s s' : State} (step : Step s s') (changed : s'.applied ≠ s.applied) :
    ∃ proposal votingEnd, s.Applicable proposal votingEnd ∧ s'.applied = (proposal, votingEnd) :: s.applied := by
  cases step with
  | applyRate _ proposal votingEnd _ _ once => exact ⟨proposal, votingEnd, once, rfl⟩
  | applyWeight _ _ _ proposal votingEnd _ _ once => exact ⟨proposal, votingEnd, once, rfl⟩
  | applyNew _ _ proposal votingEnd _ _ once => exact ⟨proposal, votingEnd, once, rfl⟩
  | _ => exact absurd rfl changed

/-- Once applied, a proposal with the same `votingEndSlot` is never applicable again: its marker is still there, or it
has expired. -/
theorem applies_once {s s' : State} (h : Inv s) {proposal votingEnd : Nat} (m : (proposal, votingEnd) ∈ s.applied)
    (run : Steps s s') : ¬ s'.Applicable proposal votingEnd := by
  intro again
  rcases (keeps_along h run).marked _ (remembered run m).1 with kept | gone
  · exact again.1 _ kept rfl
  · exact Nat.lt_irrefl _ (Nat.lt_of_lt_of_le again.2 gone)

end Percolator.Incentives.Ledger

/-- info: 'Percolator.Incentives.Ledger.keeps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Percolator.Incentives.Ledger.keeps

/-- info: 'Percolator.Incentives.Ledger.applies_once' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Percolator.Incentives.Ledger.applies_once
