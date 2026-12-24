import OldEwma
import Percolator.Oracles.Proofs.EwmaHistory

/-! The old sentences about the price of a crank of the EWMA oracle and about its Init (`OldEwma.lean`), all with their
old text, from the pages `EwmaCrank` and `EwmaInit`.

- `fresh` of the result is no longer on the page. It is `fresh_iff` in `Proofs/EwmaCrankPlan.lean`.
- The page `EwmaInit` does not name the inner function `initPlan`. `accepted` and `planned` in `Proofs/EwmaInit.lean`
  say that it accepts exactly the page's `Accepted`. -/
set_option autoImplicit false

namespace DeriveEwmaPrice
open LeanSVM LeanSVM.Verify Percolator Percolator.Oracle Percolator.EwmaOracle Percolator.OracleAdapter
open Percolator.Oracles Percolator.Oracles.Audit Percolator.Oracles.Audit.EwmaCrank
open Percolator.Oracles.Proofs

/-! ### The price -/

theorem steps {x : Facts} {t p : UInt64} (goes : x.GoesTo t p) : OldEwma.EwmaCrank.Steps x t p := by
  unfold OldEwma.EwmaCrank.Steps OldEwma.EwmaCrank.toward
  unfold Facts.GoesTo at goes
  dsimp only at goes
  rw [show OldEwma.EwmaCrank.allowedNat x = x.allowed from rfl]
  split at goes
  · rename_i empty
    rw [ite_eq_left empty]
    exact goes
  rename_i held
  rw [ite_eq_right held]
  split at goes
  · rename_i le
    rw [ite_eq_left le]
    omega
  · rename_i le
    rw [ite_eq_right le]
    omega

theorem live_settling {x : Facts} (live : x.state = STATE_LIVE) : ¬ x.Settling := fun s =>
  absurd (live.symm.trans s) (by decide)

section
variable (page : EwmaCrank.Promises)
include page

theorem refusals : OldEwma.EwmaCrank.Refusals := by
  intro x o h
  obtain ⟨later, high, two, most, mark, _⟩ := (page.1 x o h).1
  exact ⟨mark.imp (fun m => ⟨m.1, m.2.1⟩) id, high, two, most, later⟩

theorem settling : OldEwma.EwmaCrank.SettlingStepsToSettledPrice := by
  intro x o s h
  obtain ⟨goes, last, done⟩ := (page.1 x o h).2.1 s
  exact ⟨steps goes, done, Bool.eq_false_iff.mpr fun f => ((EwmaCrankPlan.fresh_iff h).mp f).1 s, last⟩

theorem usable : OldEwma.EwmaCrank.UsableQuoteStepsToFeed := by
  intro x o live good h
  obtain ⟨goes, last, done⟩ := (page.1 x o h).2.2.1 (live_settling live) good
  exact ⟨last, (EwmaCrankPlan.fresh_iff h).mpr ⟨live_settling live, good⟩, done, last ▸ steps goes⟩

theorem neverStuck : OldEwma.EwmaCrank.NeverStuck := by
  intro x o h held
  obtain ⟨a, b⟩ := page.2.2.1 x o h held
  exact ⟨a, fun live => b (live_settling live)⟩

theorem noRepeat : OldEwma.EwmaCrank.FeedDownNeverRepeatsThePrice := by
  intro x o ⟨live, down⟩ h
  obtain ⟨⟨_, _, _, _, _, last⟩, _, _, gives⟩ := page.1 x o h
  obtain ⟨mark, kept, done⟩ := gives (live_settling live) down
  obtain ⟨held, some_, moves⟩ := (last.resolve_left (live_settling live)).resolve_left down
  exact ⟨held, some_, fun same => moves (mark.symm.trans (congrArg UInt64.toNat same)), kept,
    Bool.eq_false_iff.mpr fun f => down ((EwmaCrankPlan.fresh_iff h).mp f).2, done⟩

theorem drift : OldEwma.EwmaCrank.FeedDownDriftsWithPremium := by
  intro x o ⟨live, down⟩ h
  obtain ⟨⟨_, _, _, _, _, last⟩, _, _, gives⟩ := page.1 x o h
  obtain ⟨mark, _, _⟩ := gives (live_settling live) down
  obtain ⟨_, _, moves⟩ := (last.resolve_left (live_settling live)).resolve_left down
  have some_ : x.mkt.premium ≠ 0 := fun z => moves (by
    unfold Facts.drift
    dsimp only
    rw [ite_eq_left z])
  have away : x.mkt.premium ≠ PREM_ZERO := fun z => moves (by
    have none_ : Facts.push x = 0 := by
      unfold Facts.push
      dsimp only
      rw [z]
      simp
    unfold Facts.drift
    dsimp only
    rw [ite_eq_right some_, ite_eq_right (by rw [z]; exact UInt64.lt_irrefl _), none_]
    omega)
  refine ⟨some_, away, fun up => mark.trans ?_, fun low => mark.trans ?_⟩
  · unfold Facts.drift
    dsimp only
    rw [ite_eq_right some_, ite_eq_left up]
    rfl
  · unfold Facts.drift
    dsimp only
    rw [ite_eq_right some_, ite_eq_right (fun up => UInt64.lt_irrefl _ (UInt64.lt_trans low up))]
    rfl

omit page in
theorem inRange : OldEwma.EwmaCrank.MarkStaysInRange := fun _ _ _ settled feed h =>
  EwmaCrankPlan.inRange h settled feed

omit page in
theorem firstPrice : OldEwma.EwmaCrank.FirstPrice := fun _ _ none_ h => EwmaCrankPlan.firstPrice h none_

/-- All of the old page. -/
theorem crank : OldEwma.EwmaCrank.CrankPromises :=
  ⟨refusals page, settling page, usable page, neverStuck page, noRepeat page, drift page, inRange, firstPrice⟩
end

/-- The old sentence of the certified file, with its old text. -/
def CrankStepBounded : Prop :=
  ∀ i o, (crankPlan i).eval = .ok o → i.mkt.empty = false →
    o.mark.toNat ≤ i.mkt.mark.toNat + OldEwma.EwmaCrank.allowedNat i ∧
      i.mkt.mark.toNat ≤ o.mark.toNat + OldEwma.EwmaCrank.allowedNat i

theorem stepBounded : CrankStepBounded := fun _ _ h held => EwmaCrankPlan.stepBounded h held

/-! ### Init -/

theorem feeBudget : OldEwma.EwmaInit.FeeBudget := by
  intro a m d h
  obtain ⟨yes, rfl⟩ := EwmaInit.accepted h
  exact ⟨yes.funding.1, yes.fee.1, yes.fee.2.1, rfl, yes.funding.2.2,
    (EwmaInit.fee_iff yes.market.2.2.2 yes.funding.2.2 (EwmaInit.low_half _) yes.fee.2.1 yes.horizon.2).mpr yes.fee.2.2⟩

theorem limits : OldEwma.EwmaInit.Limits := by
  intro a m d h
  have yes := (EwmaInit.accepted h).1
  exact ⟨yes.conf, yes.horizon.2, fun t => ⟨(yes.terminal t).2.1, (yes.terminal t).2.2.1⟩⟩

theorem crankable : OldEwma.EwmaInit.Crankable := by
  intro a m d h
  obtain ⟨yes, rfl⟩ := EwmaInit.accepted h
  obtain ⟨price, high, two, most⟩ := yes.market
  refine ⟨price, high, two, most, (EwmaInit.handled _).mpr yes.feed, yes.horizon.1, yes.funding.2.1, yes.mode,
    fun t => ?_⟩
  obtain ⟨kind, _, _, low, order, top⟩ := yes.terminal t
  exact ⟨(EwmaInit.handled _).mpr kind, low, order, top⟩

theorem band : OldEwma.EwmaInit.Band := by
  intro a m d h
  have yes := (EwmaInit.accepted h).1
  exact ⟨yes.margins.1, yes.margins.2, yes.band.1, yes.band.2⟩

theorem ages : OldEwma.EwmaInit.Ages := fun _ _ _ h => (EwmaInit.accepted h).1.ages

theorem allowed_iff (d : EwmaInit.Init) : d.Allowed ↔ OldEwma.EwmaInit.Allowed d := by
  constructor
  · rintro ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15⟩
    exact ⟨h1, h2, h3, h4, ⟨_, EwmaInit.planned h5⟩, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15⟩
  · rintro ⟨h1, h2, h3, h4, ⟨_, h5⟩, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15⟩
    exact ⟨h1, h2, h3, h4, (EwmaInit.accepted h5).1, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15⟩

section
variable (page : EwmaInit.Promises)
include page

theorem whoCan : OldEwma.EwmaInit.WhoCan := fun d => (page.1 d).trans (allowed_iff d)

theorem effect : OldEwma.EwmaInit.Effect := by
  intro d ok
  obtain ⟨⟨bump, canonical, record⟩, rest⟩ := page.2 d ok
  exact ⟨⟨bump, _, canonical, EwmaInit.planned ((page.1 d).mp ok).choices, record⟩, rest⟩

/-- All of the old page. -/
theorem init : OldEwma.EwmaInit.InitPromises :=
  ⟨feeBudget, limits, crankable, band, ages, whoCan page, effect page⟩
end

/-! ### The old `Usable` of the page `AdapterRead` -/

def OldUsable (pyth : Bool) (lim : Limits) (time : UInt64) (price conf : Nat) : Prop :=
  AdapterRead.Priced price ∧ freshAt pyth lim.now time lim.maxAge = true ∧
    lim.maxConf ≤ 10000 ∧ conf ≤ price * lim.maxConf.toNat / 10000

theorem usable_iff (pyth : Bool) (lim : Limits) (time : UInt64) (price conf : Nat) :
    AdapterRead.Usable pyth lim time price conf ↔ OldUsable pyth lim time price conf := by
  unfold AdapterRead.Usable OldUsable
  rw [Proofs.AdapterRead.young]

end DeriveEwmaPrice

#eval LeanSVM.Verify.Hygiene.auditNamespace "DeriveEwmaPrice."
#print axioms DeriveEwmaPrice.crank
#print axioms DeriveEwmaPrice.init
#print axioms DeriveEwmaPrice.stepBounded
#print axioms DeriveEwmaPrice.usable_iff
example := DeriveEwmaPrice.crank Percolator.Oracles.Proofs.EwmaCrankReal.promises
example := DeriveEwmaPrice.init Percolator.Oracles.Proofs.EwmaInit.promises
