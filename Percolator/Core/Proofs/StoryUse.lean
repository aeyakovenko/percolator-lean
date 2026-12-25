import Percolator.Core.Proofs.CoveredRows
import Percolator.Core.Proofs.BufferRows
import Percolator.Core.Proofs.InTime
import Percolator.Core.Proofs.InsurersRows
import Percolator.Core.Proofs.LentSteps
import Percolator.Core.Proofs.Margin
import Percolator.Core.Proofs.OwnerOnlyRows
import Percolator.Core.Proofs.ApartRows
import Percolator.Core.Proofs.GrowthRows
import Percolator.Core.Proofs.Program
import Percolator.Core.Proofs.RowTables
import Percolator.Core.Proofs.StoryBuffer
import Percolator.Core.Proofs.StoryNever
import Percolator.Core.Proofs.StoryRows

/-!
# Each sentence is used once

The sentences of the pages `Headline`, `Never`, `Exit` and `Program`, applied to the places that `StoryShown`,
`StoryNever` and `StoryBuffer` show. This file compiles only while those places satisfy every premise of the sentence
as its page has it now.
-/
set_option autoImplicit false

namespace Percolator.Core.Proofs.Story

open LeanSVM LeanSVM.Verify Percolator Percolator.Core
open Percolator.Core.Audit Percolator.Core.Audit.Positions Percolator.Core.Audit.Headline

/-! ### `Headline` -/

/-- 0 -/
example : VaultIsThere (chain old) dex ∧ VaultCovers (chain old) program dex (dexAt (chain old) dex).vaultPda :=
  (Proofs.Never.staysSane _ _ _ shown0.1 shown0.2.1).2 shown0.2.2.1

/-- 1a -/
example : True := by
  obtain ⟨⟨entry, sane, data, calls, step⟩, is, no, none, waits, covered, mem, active, open_⟩ := shown1a
  have := Covered.nobodyTakesWhatIsCovered _ _ _ _ _ _ _ ⟨entry, sane, no, data, calls, step, fun _ => none⟩ is
    waits covered _ mem active open_
  trivial

/-- 2a -/
example : True := by
  obtain ⟨⟨entry, sane, data, calls, step⟩, is, no, none, _, other, _⟩ := shown2a
  have := Untouch.untouched_holds _ _ _ _ _ _ _ ⟨entry, sane, no, data, calls, step, fun _ => none⟩ is other
  trivial

/-- 2b -/
example := let ⟨call, is, falls⟩ := shown2b
  Pays.paysOnlyItsOwn_holds _ _ _ _ _ _ _ call is falls

/-- 4a, in the history and where the buffer pays -/
example := let ⟨call, is, no, open_, _⟩ := shown4a
  (Buffer.bufferPaysOnlyPriceRisk_holds _ _ _ _ _ _ _ call is no).1 fun r => absurd r open_
example : True := by
  obtain ⟨_, _, _, _, _, _, call, is, no, open_, _⟩ := shown4a_pays
  have := (Buffer.bufferPaysOnlyPriceRisk_holds _ _ _ _ _ _ _ call is no).1 fun r => absurd r open_
  trivial

/-- 4b -/
example : (marketAt (chain bobFresh) market).insFronted = 0 :=
  let ⟨_, way, is, active, _, _, settled⟩ := shown4b
  Lent.lentInsuranceComesBack_holds _ _ _ _ way is active settled

/-- 4c -/
example := let ⟨call, is, mem, mem', market, side, _⟩ := shown4c
  Lock.lockStaysWithUnits_holds _ _ _ _ _ _ _ call is _ mem _ mem' market side

/-- 4d -/
example := (Margin.marginCoversMoves _).1 shown4d.1

/-- 4e -/
example := let ⟨call, is, _, no, open_, _⟩ := shown4e
  (Insurers.insuranceFallsOnlyByItsKey_holds _ _ _ _ _ _ _ call is fun _ => no).1 open_

/-- 4f -/
example : True := by
  obtain ⟨es, way, is, mem, settled, path, one, _⟩ := shown4f
  have := InTime.settledInTimeLosesInFull _ _ _ _ _ _ rfl way is _ mem settled path (one ▸ by decide)
  trivial

/-! ### `Never` -/

/-- 1 -/
example : True := by
  obtain ⟨_, next, signs, falls⟩ := shown1
  have := Proofs.Never.vaultFallsOnlyForSigners _ _ _ _ _ next signs falls
  trivial

/-- 2a -/
example := let ⟨way, is, path, now, same, _⟩ := shown2a_never
  Proofs.Never.rulesStay.1 _ _ _ _ _ way is path now same

/-- 2b and 2c -/
example : True := by
  obtain ⟨_, next, was, now, _⟩ := shown2c
  have := Proofs.Never.rulesStay.2.1 _ _ _ _ _ next
  have := Proofs.Never.rulesStay.2.2 _ _ _ _ _ _ next was now
  trivial

/-- 2d and 7 -/
example : True := by
  obtain ⟨_, next, is, now, more⟩ := shown7
  have := MarketEach.aMarketStaysUntilItHasEnded _ _ _ _ _ _ next is
  have := Lend.lendsOnlyUpToTheLimit _ _ _ _ _ _ next is now more
  trivial

/-- 3 -/
example : True := by
  obtain ⟨_, next, is, no, falls, _⟩ := shown3
  have := (Proofs.Never.onlyMeTakesOutAndNamesAMatcher _ _ _ _ _ _ next is no).2.2 falls
  trivial

/-- 4 -/
example : True := by
  obtain ⟨_, next, is, other, signs, mine, moved, theirs⟩ := shown4
  have := Proofs.Never.dexesAreApart _ _ _ _ _ _ _ _ next is other signs (.inl mine) moved theirs
  trivial

/-- 5 -/
example : True := by
  obtain ⟨_, next, signs, _⟩ := shown5
  have := Proofs.Never.recordsFollowTheVault _ _ _ _ _ next signs
  trivial

/-- 6 -/
example : True := by
  obtain ⟨_, next, now, grew⟩ := shown6
  have := Growth.positionsGrowOnlyWithConsent _ _ _ _ _ _ next now grew
  trivial

/-- 8 -/
example : True := by
  obtain ⟨_, next, is, now, _⟩ := shown8
  have := Lend.pricesMoveOnlyInAPriceUpdate _ _ _ _ _ _ next is now
  trivial

/-- 9 and 10 -/
example := Proofs.Never.countsAreExact _ _ dex shown0.1
example : DexOf (chain withMarket) program dex :=
  Proofs.Never.everyRecordNamesARealDex _ _ _ _ shown2a_never.1 (.inl shown2a_never.2.1)

/-! ### `Exit` and `Program` -/

example : ∃ calls c', calls ≤ 11 ∧ Exit.Unsigned program (chain old) calls c' ∧ Exit.Released c' program dex market ∧
    Exit.PaidOut (chain old) c' market [ann, bob, cleo] :=
  let ⟨dead, holders, young⟩ := shown_exit
  let ⟨calls, c', few, nobody, released, paid⟩ := MarketEach.nobodyStuckEver _ _ _ _ _ dead holders young
  ⟨calls, c', few, nobody, released, paid shown_gains.1⟩
example := let ⟨dead, holders, young⟩ := shown_exit
  MarketEach.ownExitEver _ _ _ _ ann dead (holders.2.1 ann List.mem_cons_self) (young ann List.mem_cons_self)

example : True := by
  obtain ⟨_, _, _, _, bounds, ran⟩ := shown_program
  have := Percolator.Core.onlyListed _ _ _ _ _ _ bounds ran
  trivial

end Percolator.Core.Proofs.Story

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Core.Proofs.Story."
