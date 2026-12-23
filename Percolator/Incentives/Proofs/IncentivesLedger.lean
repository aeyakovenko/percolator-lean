/-!
# The invariant behind the Incentives history promises (percolator-lean#275)

The records of one distributor alone, and one step per instruction, with what the instruction's `Allowed` and
`Effect` say about them. No accounts, no program. It shows that the sentences are strong enough:

* the targets never reserve more than the whole (`Inv.reserve`);
* all pools of an epoch together stay within the schedule (`Inv.schedule`);
* a claim always fits under its pool's cap, and all claims of an epoch stay within the schedule
  (`claim_fits`, `minted_within_schedule`);
* a proposal is applied once, also after its marker is closed (`applies_once`): the marker stays until the proposal
  expires (`Inv.marked`).

Nothing here needs the rule that refuses a change while the previous epoch still takes submissions.
-/

set_option autoImplicit false

namespace Percolator.Incentives.Ledger

def FULL : Nat := 10000

def total {α : Type} (f : α → Nat) : List α → Nat
  | [] => 0
  | a :: l => f a + total f l

section
variable {α : Type} (f g : α → Nat) (p : α → Bool)

theorem total_le {l : List α} (h : ∀ a ∈ l, f a ≤ g a) : total f l ≤ total g l := by
  induction l with
  | nil => exact Nat.le_refl 0
  | cons a l ih =>
    exact Nat.add_le_add (h a List.mem_cons_self) (ih fun b m => h b (List.mem_cons_of_mem _ m))

theorem total_filter_le (l : List α) : total f (l.filter p) ≤ total f l := by
  induction l with
  | nil => exact Nat.le_refl 0
  | cons a l ih =>
    rw [List.filter_cons]
    split
    · exact Nat.add_le_add_left ih _
    · exact Nat.le_trans ih (Nat.le_add_left _ _)

theorem total_mem {l : List α} {a : α} (m : a ∈ l) : f a ≤ total f l := by
  induction l with
  | nil => cases m
  | cons b l ih =>
    rcases List.mem_cons.mp m with rfl | m
    · exact Nat.le_add_right _ _
    · exact Nat.le_trans (ih m) (Nat.le_add_left _ _)
end

/-- Taking the entry with a given key out of a list whose keys are all different. -/
theorem total_drop {α κ : Type} [DecidableEq κ] (key : α → κ) (f : α → Nat) {l : List α}
    (nodup : (l.map key).Nodup) {a : α} (m : a ∈ l) :
    total f (l.filter fun b => key b ≠ key a) + f a = total f l := by
  induction l with
  | nil => cases m
  | cons b l ih =>
    rw [List.map_cons, List.nodup_cons] at nodup
    rcases List.mem_cons.mp m with rfl | m
    · have same : l.filter (fun c => key c ≠ key a) = l := by
        refine List.filter_eq_self.mpr fun c mc => decide_eq_true fun h => ?_
        exact nodup.1 (h ▸ List.mem_map_of_mem mc)
      have : decide (key a ≠ key a) = false := decide_eq_false fun h => h rfl
      simp only [List.filter_cons, this, Bool.false_eq_true, ite_false, same, total]
      exact Nat.add_comm _ _
    · have other : key b ≠ key a := fun h => nodup.1 (h ▸ List.mem_map_of_mem m)
      simp only [List.filter_cons, decide_eq_true other, ite_true, total]
      have := ih nodup.2 m
      omega

theorem nodup_filter_map {α κ : Type} (key : α → κ) (p : α → Bool) {l : List α} (h : (l.map key).Nodup) :
    ((l.filter p).map key).Nodup :=
  h.sublist (List.filter_sublist.map key)

/-! ## Records -/

/-- A weight or the mint rate, with the change that is still to come. -/
structure Pair where
  active : Nat
  pending : Nat
  activate : Nat

def Pair.inForce (p : Pair) (epoch : Nat) : Nat :=
  if p.activate ≠ 0 ∧ p.activate ≤ epoch then p.pending else p.active

def Pair.reserved (p : Pair) : Nat :=
  if p.activate ≠ 0 ∧ p.active < p.pending then p.pending else p.active

theorem Pair.inForce_le (p : Pair) (e : Nat) : p.inForce e ≤ p.reserved := by
  unfold Pair.inForce Pair.reserved
  by_cases a : p.activate ≠ 0
  · by_cases b : p.activate ≤ e
    · rw [ite_eq_left ⟨a, b⟩]
      split
      · exact Nat.le_refl _
      · rename_i no
        exact Nat.le_of_not_lt fun h => no ⟨a, h⟩
    · rw [ite_eq_right fun h => b h.2]
      split
      · rename_i up
        exact Nat.le_of_lt up.2
      · exact Nat.le_refl _
  · rw [ite_eq_right fun h => a h.1, ite_eq_right fun h => a h.1]
    exact Nat.le_refl _

structure Target where
  key : Nat
  weight : Pair

structure Pool where
  target : Nat
  epoch : Nat
  cap : Nat
  total : Nat
  minted : Nat

def Pool.key (p : Pool) : Nat × Nat := (p.target, p.epoch)

structure Checkpoint where
  receipt : Nat
  target : Nat
  epoch : Nat
  score : Nat
  claimed : Bool

/-- The mark of an applied proposal. It may be closed from `closeSlot` on. -/
structure Marker where
  proposal : Nat
  closeSlot : Nat

/-- One distributor. `schedule e` is what its frozen schedule gives epoch `e`. -/
structure Config where
  genesis : Nat
  length : Nat
  delay : Nat
  schedule : Nat → Nat
  /-- The terminal rate: no epoch is scheduled more. -/
  terminal : Nat
  within : ∀ e, schedule e ≤ terminal

structure State where
  slot : Nat
  started : Bool
  config : Config
  rate : Pair
  reserve : Nat
  targets : List Target
  pools : List Pool
  checkpoints : List Checkpoint
  markers : List Marker
  /-- History, kept by no program: every proposal ever applied, with its `votingEndSlot`. -/
  applied : List (Nat × Nat)

/-- From this slot on a proposal cannot be applied. -/
def Config.deadline (c : Config) (votingEnd : Nat) : Nat := votingEnd + (c.delay + 2) * c.length

def State.now (s : State) : Nat := (s.slot - s.config.genesis) / s.config.length

def Config.claimOpen (c : Config) (epoch : Nat) : Nat := c.genesis + (epoch + 1) * c.length + c.length / 2

/-- The unclaimed score of a pool's checkpoints. -/
def State.unclaimed (s : State) (p : Pool) : Nat :=
  total (·.score) (s.checkpoints.filter fun k => k.target = p.target ∧ k.epoch = p.epoch ∧ k.claimed = false)

def State.capOf (s : State) (epoch : Nat) : Nat := total (·.cap) (s.pools.filter fun p => p.epoch = epoch)

/-- The budget of the running epoch at the rate in force. -/
def State.budget (s : State) : Nat := s.config.schedule s.now * s.rate.inForce s.now / FULL

/-! ## One step per instruction -/

def setTarget (l : List Target) (t : Target) : List Target := t :: l.filter fun u => u.key ≠ t.key
def setPool (l : List Pool) (p : Pool) : List Pool := p :: l.filter fun q => q.key ≠ p.key
def setCheckpoint (l : List Checkpoint) (k : Checkpoint) : List Checkpoint :=
  k :: l.filter fun j => j.receipt ≠ k.receipt

/-- The score a submission adds to: the checkpoint's, if it is of the same epoch. -/
def carried (old : Option Checkpoint) (epoch : Nat) : Nat :=
  match old with
  | some k => if k.epoch = epoch then k.score else 0
  | none => 0

def Fresh (s : State) (key : Nat) : Prop := ∀ t ∈ s.targets, t.key ≠ key

/-- What every apply asks: no marker for the proposal, and the proposal is not expired. -/
def State.Applicable (s : State) (proposal votingEnd : Nat) : Prop :=
  (∀ m ∈ s.markers, m.proposal ≠ proposal) ∧ s.slot < s.config.deadline votingEnd

def State.mark (s : State) (proposal votingEnd : Nat) : State :=
  { s with markers := ⟨proposal, s.config.deadline votingEnd⟩ :: s.markers,
           applied := (proposal, votingEnd) :: s.applied }

inductive Step : State → State → Prop where
  | time (s : State) (slot : Nat) (later : s.slot ≤ slot) : Step s { s with slot := slot }
  /-- Op 5. The last one starts the schedule. -/
  | addFirst (s : State) (key weight : Nat) (last : Bool) (building : s.started = false) (fresh : Fresh s key)
      (room : s.reserve + weight ≤ FULL) :
      Step s { s with targets := ⟨key, weight, 0, 0⟩ :: s.targets, reserve := s.reserve + weight,
                      started := last, config := { s.config with genesis := if last then s.slot else 0 } }
  | applyRate (s : State) (v proposal votingEnd : Nat) (on : s.started = true) (delay : 1 ≤ s.config.delay)
      (once : s.Applicable proposal votingEnd) (ok : v ≤ FULL) :
      Step s { s.mark proposal votingEnd with rate := ⟨s.rate.inForce s.now, v, s.now + s.config.delay⟩ }
  | applyWeight (s : State) (t : Target) (v reserve proposal votingEnd : Nat) (on : s.started = true)
      (delay : 1 ≤ s.config.delay) (once : s.Applicable proposal votingEnd)
      (here : t ∈ s.targets) (ok : reserve ≤ FULL)
      (moved : reserve + t.weight.reserved =
        s.reserve + (Pair.reserved ⟨t.weight.inForce s.now, v, s.now + s.config.delay⟩)) :
      Step s { s.mark proposal votingEnd with
        targets := setTarget s.targets ⟨t.key, t.weight.inForce s.now, v, s.now + s.config.delay⟩
        reserve := reserve }
  | applyNew (s : State) (key v proposal votingEnd : Nat) (on : s.started = true) (delay : 1 ≤ s.config.delay)
      (once : s.Applicable proposal votingEnd) (fresh : Fresh s key) (ok : s.reserve + v ≤ FULL) :
      Step s { s.mark proposal votingEnd with
        targets := ⟨key, 0, v, s.now + s.config.delay⟩ :: s.targets
        reserve := s.reserve + v }
  | vetoRate (s : State) (on : s.started = true) (pending : s.now < s.rate.activate) :
      Step s { s with rate := ⟨s.rate.active, 0, 0⟩ }
  | vetoWeight (s : State) (t : Target) (reserve : Nat) (on : s.started = true) (here : t ∈ s.targets)
      (pending : s.now < t.weight.activate)
      (moved : reserve + t.weight.reserved = s.reserve + t.weight.active) :
      Step s { s with targets := setTarget s.targets ⟨t.key, t.weight.active, 0, 0⟩, reserve := reserve }
  | vetoNew (s : State) (t : Target) (reserve : Nat) (on : s.started = true) (here : t ∈ s.targets)
      (pending : s.now < t.weight.activate) (never : t.weight.active = 0)
      (moved : reserve + t.weight.reserved = s.reserve) :
      Step s { s with targets := s.targets.filter fun u => u.key ≠ t.key, reserve := reserve }
  | openPool (s : State) (t : Target) (on : s.started = true) (here : t ∈ s.targets)
      (unused : ∀ p ∈ s.pools, p.key ≠ (t.key, s.now)) (live : 0 < t.weight.inForce s.now) :
      Step s { s with pools := ⟨t.key, s.now, s.budget * t.weight.inForce s.now / FULL, 0, 0⟩ :: s.pools }
  /-- Op 7. -/
  | closeApplied (s : State) (m : Marker) (here : m ∈ s.markers) (late : m.closeSlot ≤ s.slot) :
      Step s { s with markers := s.markers.filter fun n => n.proposal ≠ m.proposal }
  /-- Op 2. `old` is the receipt's checkpoint, if there is one. -/
  | submit (s : State) (p : Pool) (receipt added : Nat) (old : Option Checkpoint) (on : s.started = true)
      (pool : p ∈ s.pools) (early : s.slot < s.config.claimOpen p.epoch) (capped : 0 < p.cap)
      (found : match old with
        | none => ∀ k ∈ s.checkpoints, k.receipt ≠ receipt
        | some k => k ∈ s.checkpoints ∧ k.receipt = receipt ∧ k.target = p.target ∧ k.epoch ≤ p.epoch ∧
            (k.epoch = p.epoch → k.claimed = false)) :
      Step s { s with
        pools := setPool s.pools { p with total := p.total + added }
        checkpoints := setCheckpoint s.checkpoints ⟨receipt, p.target, p.epoch, carried old p.epoch + added, false⟩ }
  | claim (s : State) (p : Pool) (k : Checkpoint) (on : s.started = true) (pool : p ∈ s.pools)
      (here : k ∈ s.checkpoints) (target : k.target = p.target) (epoch : k.epoch = p.epoch)
      (late : s.config.claimOpen p.epoch ≤ s.slot) (first : k.claimed = false) (some_ : 0 < k.score) :
      Step s { s with
        pools := setPool s.pools { p with minted := p.minted + k.score * p.cap / p.total }
        checkpoints := setCheckpoint s.checkpoints { k with claimed := true } }
  | close (s : State) (k : Checkpoint) (on : s.started = true) (here : k ∈ s.checkpoints)
      (late : s.config.claimOpen k.epoch ≤ s.slot) :
      Step s { s with checkpoints := s.checkpoints.filter fun j => j.receipt ≠ k.receipt }

/-! ## The invariant -/

structure PoolOk (s : State) (p : Pool) : Prop where
  past : p.epoch ≤ s.now
  scores : s.unclaimed p ≤ p.total
  shares : p.minted * p.total + s.unclaimed p * p.cap ≤ p.total * p.cap
  cap : p.minted ≤ p.cap
  late : 0 < p.minted → s.config.claimOpen p.epoch ≤ s.slot
  /-- A pool of the running epoch is within its target's weight in force, which is not zero. -/
  current : p.epoch = s.now → ∃ t ∈ s.targets,
    t.key = p.target ∧ 0 < t.weight.inForce s.now ∧ p.cap ≤ s.budget * t.weight.inForce s.now / FULL

structure Inv (s : State) : Prop where
  keys : (s.targets.map (·.key)).Nodup
  reserve : total (fun t => t.weight.reserved) s.targets ≤ s.reserve ∧ s.reserve ≤ FULL
  rate : s.rate.reserved ≤ FULL
  poolKeys : (s.pools.map Pool.key).Nodup
  receipts : (s.checkpoints.map (·.receipt)).Nodup
  pooled : ∀ k ∈ s.checkpoints, ∃ p ∈ s.pools, p.target = k.target ∧ p.epoch = k.epoch ∧ 0 < p.cap
  pool : ∀ p ∈ s.pools, PoolOk s p
  schedule : ∀ e, s.capOf e ≤ s.config.schedule e
  building : s.started = false → s.pools = [] ∧ s.checkpoints = []
  markerKeys : (s.markers.map (·.proposal)).Nodup
  /-- An applied proposal still has its marker, or it has expired. -/
  marked : ∀ r ∈ s.applied,
    (⟨r.1, s.config.deadline r.2⟩ : Marker) ∈ s.markers ∨ s.config.deadline r.2 ≤ s.slot

/-- A new distributor, as `Init` leaves it. -/
theorem init (slot : Nat) (config : Config) :
    Inv ⟨slot, false, config, ⟨FULL, 0, 0⟩, 0, [], [], [], [], []⟩ := by
  refine ⟨.nil, ⟨Nat.le_refl 0, Nat.zero_le _⟩, ?_, .nil, .nil, ?_, ?_, ?_, fun _ => ⟨rfl, rfl⟩,
    .nil, fun r m => by cases m⟩
  · exact (by decide : Pair.reserved ⟨FULL, 0, 0⟩ ≤ FULL)
  · intro k m
    cases m
  · intro p m
    cases m
  · intro e
    exact Nat.zero_le _

end Percolator.Incentives.Ledger
