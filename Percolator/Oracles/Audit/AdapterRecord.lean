import Percolator.Oracle.Impl.AdapterRecordPlan

/-!
# Percolator.Oracles.Audit.AdapterRecord

The rules of recording, about `record`. Anybody may record, at any time and in any order; these
rules are why that is harmless. The crank takes a side's price only if it was looked at in the
current slot and `live` holds.

`OlderChangesNothing`, `NewestDecides` and `BrokenIsNotLive` together say what `record` does in
every case. `StaysSound`, `MovesOnce` and `NeverBack` are what that means for people. That a
`Reading` is what the pinned feed's bytes say is the Record instruction's promise, not here.

**Accepted risk.** Whoever records chooses which publications the average sees. Skipping some makes the
average lag behind the feed. It can never take a price that the feed did not publish.
-/

set_option autoImplicit false

namespace Percolator.Oracles.Audit.AdapterRecord

open Percolator.Oracle

/-- What every side satisfies from the empty one on. -/
def Sound (s : Side) : Prop :=
  s.id ≤ s.seen ∧ (s.live = true → s.id = s.seen ∧ s.price ≠ 0)

def empty : Side := ⟨0, false, 0, 0, 0, 0, 0⟩

/-- A reading that is usable has a price. -/
def Priced (r : Reading) : Prop := r.usable = true → r.price ≠ 0

/-- **Every side stays sound**, so a live price is always the newest publication ever seen. -/
def StaysSound : Prop :=
  Sound empty ∧ ∀ s r slot, Priced r → Sound s → Sound (record s r slot)

/-- **An older publication changes nothing** but the slot of the last look. So nobody can bring back
a price that a newer publication replaced, not even one that could not be used. -/
def OlderChangesNothing : Prop :=
  ∀ s r slot, r.ok = true → r.id < s.seen → record s r slot = { s with lookedAt := slot }

/-- **The newest publication decides.** A publication at least as new as every one before it is
stored, live, with exactly its price, confidence, time and number, if it can be used. If it cannot,
its number is noted, the side is not live, and the stored publication stays. -/
def NewestDecides : Prop :=
  ∀ s r slot, r.ok = true → s.seen ≤ r.id →
    record s r slot =
      if r.usable = true then ⟨r.id, true, r.id, r.price, r.conf, r.time, slot⟩
      else { s with seen := r.id, live := false, lookedAt := slot }

/-- **A broken feed is not live,** and does not count as a publication. -/
def BrokenIsNotLive : Prop :=
  ∀ s r slot, r.ok = false → record s r slot = { s with live := false, lookedAt := slot }

/-- **Which looks move the average:** a readable publication at least as new as every one before,
usable, with a larger number than the stored one (or the first one stored). -/
def MovesWhen : Prop :=
  ∀ s r, moves s r = true ↔
    r.ok = true ∧ s.seen ≤ r.id ∧ r.usable = true ∧ (s.price = 0 ∨ s.id < r.id)

/-- **Each publication moves the average at most once.** A look that moves the average stores its
publication's number, which is larger than the stored one before. -/
def MovesOnce : Prop :=
  ∀ s r slot, moves s r = true →
    (record s r slot).id = r.id ∧ (s.price = 0 ∨ s.id < r.id)

/-- **The stored number never goes back** once something is stored. -/
def NeverBack : Prop :=
  ∀ s r slot, Sound s → s.id ≤ (record s r slot).id

/-- Every look is noted. -/
def Looked : Prop := ∀ s r slot, (record s r slot).lookedAt = slot

structure RecordPromises : Prop where
  staysSound   : StaysSound
  older        : OlderChangesNothing
  newest       : NewestDecides
  broken       : BrokenIsNotLive
  movesWhen    : MovesWhen
  movesOnce    : MovesOnce
  neverBack    : NeverBack
  looked       : Looked

end Percolator.Oracles.Audit.AdapterRecord
