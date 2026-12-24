import Percolator.Core.Audit.Cranks
import Percolator.Core.Audit.OwnerOps
import Percolator.Core.Audit.Resolve
import Percolator.Core.Audit.CreateMarket
import Percolator.Core.Audit.InitDex

/-!
`PromiseCoreWaveHandlersSimple`: the `*_both` theorems (what a simple operation does to the insurance and the buffer of
every market) and `simple_auth_spec` (who had to sign), from today's page sentences alone.

The old relations and the old sweep are copied from `wip-wsteps/derive/OldRefreshClearClaim.lean` (old `InsRel`, and
`BufRel` without the counter `cumBadDebtPaid`, which is no longer stored). `ResolvedSweep` is old `BufResolvedSweepM`
for a market that winds down. The dex record has no bucket totals, so the old `DexBucketsRel` has no restatement.
-/
set_option autoImplicit false

namespace Percolator.Core.OldSimpleBoth
open LeanSVM LeanSVM.Verify Percolator Percolator.Core Percolator.Core.Audit Percolator.Core.Audit.Positions
open Percolator.Core.Audit.Resolve (handOn settled looseBuffer looseToInsurance Room)

/-! ### The old relations, over the new market record -/

/-- Old `InsRel`, field for field. -/
structure InsRel (M M' : Rec.Market) : Prop where
  st : M'.status = STATUS_RESOLVED ↔ M.status = STATUS_RESOLVED
  keys : (M'.maxFrontBps, M'.insuranceAuth) = (M.maxFrontBps, M.insuranceAuth)
  live : M.status ≠ STATUS_RESOLVED →
    M'.insurance.toNat + M'.insFronted.toNat = M.insurance.toNat + M.insFronted.toNat ∧
    ((M.insurance.toNat ≤ M'.insurance.toNat ∧ M'.insFronted.toNat ≤ M.insFronted.toNat) ∨
      M'.insFronted.toNat * BPS_DEN.toNat ≤
        (M'.insurance.toNat + M'.insFronted.toNat) * M.maxFrontBps.toNat)
  res : M.status = STATUS_RESOLVED → (M.insFronted.toNat = 0 → M'.insFronted.toNat = 0) ∧
    (M.insuranceAuth ≠ Pubkey.zero → M.insurance.toNat ≤ M'.insurance.toNat)

/-! Old `sweepResolvedDust`, the market's side of its three stages. -/

def oldResidual (M : Rec.Market) : Rec.Market :=
  if M.realizedPool > 0 then
    if M.insuranceAuth ≠ Pubkey.zero then { M with realizedPool := 0, insurance := M.insurance + M.realizedPool }
    else if M.rewardRecipient ≠ Pubkey.zero then
      { M with realizedPool := 0, rewardAccrued := M.rewardAccrued + M.realizedPool }
    else { M with realizedPool := 0, insurance := M.insurance + M.realizedPool }
  else M

def oldOrphanIns (M : Rec.Market) : Rec.Market :=
  if M.insuranceAuth = Pubkey.zero ∧ M.rewardRecipient ≠ Pubkey.zero then
    if M.insurance > 0 then
      { M with insFronted := 0, insurance := 0, rewardAccrued := M.rewardAccrued + M.insurance }
    else { M with insFronted := 0 }
  else { M with insFronted := 0 }

def oldOrphanBuf (M : Rec.Market) : Rec.Market :=
  if M.bufferAuth = Pubkey.zero ∧ M.buffer > 0 then
    if M.rewardRecipient ≠ Pubkey.zero then { M with buffer := 0, rewardAccrued := M.rewardAccrued + M.buffer }
    else if M.insuranceAuth ≠ Pubkey.zero then { M with buffer := 0, insurance := M.insurance + M.buffer }
    else M
  else M

def oldSweep (M : Rec.Market) : Rec.Market := oldOrphanBuf (oldOrphanIns (oldResidual M))

/-- Old `bufPreSweepM` of a resolved market: the claim alone, before what is left goes home. -/
def oldClaimed (M M' : Rec.Market) : Rec.Market :=
  let claimed := M.totalPosPnl.toNat - M'.totalPosPnl.toNat
  let pay := if M.resolvedDen = 0 then 0 else
    UInt64.ofNat (claimed * M.resolvedNum.toNat / M.resolvedDen.toNat)
  { M with totalPosPnl := UInt64.ofNat (M.totalPosPnl.toNat - claimed), realizedPool := M.realizedPool - pay }

/-- Old `BufResolvedSweepM`, for a market that is resolved before the call. -/
def Swept (M M' : Rec.Market) : Prop :=
  M'.status = STATUS_RESOLVED ∧ (M.insFronted.toNat = 0 → M'.insFronted.toNat = 0) ∧
  M'.buffer.toNat ≤ M.buffer.toNat ∧ M'.totalPosPnl.toNat ≤ M.totalPosPnl.toNat ∧
  M' = if (oldClaimed M M').totalPosPnl = 0 then oldSweep (oldClaimed M M') else oldClaimed M M'

/-- Old `BufRel` without the counter `cumBadDebtPaid`, which the new record does not have. -/
structure BufRel (M M' : Rec.Market) : Prop where
  st : M.status = STATUS_RESOLVED → M'.status = STATUS_RESOLVED
  mono : M'.status = M.status ∨ (M.status = STATUS_ACTIVE ∧ M'.status = STATUS_WINDDOWN) ∨
    (M.status = STATUS_WINDDOWN ∧ M'.status = STATUS_RESOLVED)
  auth : M'.bufferAuth = M.bufferAuth
  live : M'.status ≠ STATUS_RESOLVED → M'.buffer.toNat ≤ M.buffer.toNat
  res : M'.status = STATUS_RESOLVED →
    (M'.status = M.status ∧ M'.buffer = M.buffer ∧ M'.insFronted.toNat ≤ M.insFronted.toNat) ∨ Swept M M'

/-- A step that keeps the status, the keys and the four pots that the two relations are about. -/
theorem both_of_eq {M M' : Rec.Market}
    (h : (M'.status, M'.maxFrontBps, M'.insuranceAuth, M'.bufferAuth, M'.insurance, M'.insFronted, M'.buffer) =
      (M.status, M.maxFrontBps, M.insuranceAuth, M.bufferAuth, M.insurance, M.insFronted, M.buffer)) :
    InsRel M M' ∧ BufRel M M' := by
  simp only [Prod.mk.injEq] at h
  obtain ⟨e1, e2, e3, e4, e5, e6, e7⟩ := h
  refine ⟨⟨by rw [e1], by rw [e2, e3], fun _ => ?_, fun _ => ?_⟩,
    ⟨fun a => e1.trans a, .inl e1, e4, fun _ => ?_, fun _ => .inl ⟨e1, e7, ?_⟩⟩⟩
  · rw [e5, e6]
    exact ⟨rfl, .inl ⟨Nat.le_refl _, Nat.le_refl _⟩⟩
  · rw [e5, e6]
    exact ⟨id, fun _ => Nat.le_refl _⟩
  · rw [e7]
    exact Nat.le_refl _
  · rw [e6]
    exact Nat.le_refl _

/-- The old sweep and `handOn` move the same money, if the market has a home for it and has lent nothing. -/
theorem handOn_eq (m : Rec.Market) (home : m.insuranceAuth ≠ Pubkey.zero ∨ m.rewardRecipient ≠ Pubkey.zero)
    (lent : m.insFronted = 0) : handOn m = oldSweep m := by
  have zero : ∀ x : UInt64, x > 0 ∨ x = 0 := fun x => by
    by_cases positive : x > 0
    · exact .inl positive
    exact .inr (UInt64.toNat_inj.mp (by
      have := mt UInt64.lt_iff_toNat_lt.mpr positive
      simp only [UInt64.toNat_zero] at this ⊢
      omega))
  obtain pool | pool := zero m.realizedPool
  all_goals obtain buffer | buffer := zero m.buffer
  all_goals obtain insurance | insurance := zero m.insurance
  all_goals by_cases a : m.insuranceAuth = Pubkey.zero
  all_goals by_cases b : m.rewardRecipient = Pubkey.zero
  all_goals by_cases c : m.bufferAuth = Pubkey.zero
  all_goals first | exact absurd b (home.resolve_left (not_not_intro a)) | skip
  all_goals
    obtain ⟨⟩ := m
    simp_all [handOn, oldSweep, oldResidual, oldOrphanIns, oldOrphanBuf, looseBuffer, looseToInsurance]
  all_goals ac_rfl

/-- What `settled` keeps. -/
theorem settled_keeps (m : Rec.Market) : (settled m).status = m.status ∧ (settled m).maxFrontBps = m.maxFrontBps ∧
    (settled m).insuranceAuth = m.insuranceAuth ∧ (settled m).bufferAuth = m.bufferAuth ∧
    (settled m).insFronted = m.insFronted ∧ (settled m).totalPosPnl = m.totalPosPnl ∧
    (settled m).buffer.toNat ≤ m.buffer.toNat := by
  have less : (m.buffer - looseBuffer m).toNat ≤ m.buffer.toNat := by
    unfold looseBuffer
    split
    · simp
    · simp
  unfold settled handOn
  split
  · split
    · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, less⟩
    · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, less⟩
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, Nat.le_refl _⟩

/-- Both relations, of one account read as a market. -/
def Both (c c' : Chain) (k : Pubkey) : Prop :=
  InsRel (marketAt c k) (marketAt c' k) ∧ BufRel (marketAt c k) (marketAt c' k)

theorem both_same {c c' : Chain} {k : Pubkey} (same : c'.acctOrEmpty k = c.acctOrEmpty k) : Both c c' k := by
  unfold Both
  have market : marketAt c' k = marketAt c k := by simp only [marketAt, same]
  rw [market]
  exact both_of_eq rfl

theorem outside {entry : Ptr → SolanaM Unit} {op : UInt8} {n : Nat} (d : Attempt entry op n) (ok : d.ok)
    {keys : List Pubkey} (only : d.OnlyChanges keys) {k : Pubkey} (no : k ∉ keys) : Both d.c d.after k := by
  refine both_same ?_
  rw [d.after_acct ok (.inr (only k no))]
  exact only k no

/-! ### Start to wind down -/

open Percolator.Core.Audit.Cranks in
theorem startWindDown_both (only : WindDown.Works) (effect : WindDown.Effect) (d : WindDown) (ok : d.ok) :
    InsRel d.mkt.before d.mkt.after ∧ BufRel d.mkt.before d.mkt.after ∧ ∀ k, k ∉ [d.mkt.key] → Both d.c d.after k := by
  obtain ⟨after, -, -, others⟩ := effect d ok
  obtain ⟨-, -, -, -, active, -⟩ := (only d).mp ok
  refine ⟨?_, ?_, fun k no => outside d ok others no⟩
  all_goals rw [after]
  · refine ⟨?_, rfl, fun _ => ⟨rfl, .inl ⟨Nat.le_refl _, Nat.le_refl _⟩⟩, fun h => absurd (active.symm.trans h) (by decide)⟩
    show STATUS_WINDDOWN = STATUS_RESOLVED ↔ d.mkt.before.status = STATUS_RESOLVED
    rw [active]
    decide
  · refine ⟨fun h => absurd (active.symm.trans h) (by decide), .inr (.inl ⟨active, rfl⟩), rfl, fun _ => Nat.le_refl _,
      fun h => absurd (show STATUS_WINDDOWN = STATUS_RESOLVED from h) (by decide)⟩

open Percolator.Core.Audit.Cranks in
theorem startWindDown_auth (works : WindDown.Works) (d : WindDown) (ok : d.ok) :
    Cranks.MarketAt d.mkt.old d.pid ∧ d.mkt.before.status = STATUS_ACTIVE ∧
    d.mkt.before.lastOracleSlot.toNat + d.mkt.before.maxStaleness.toNat < d.c.slot.toNat := by
  obtain ⟨-, -, -, market, active, old⟩ := (works d).mp ok
  exact ⟨market, active, old⟩

/-! ### The price -/

open Percolator.Core.Audit.Cranks in
theorem updateOracle_both (effect : Price.Effect) (d : Price) (ok : d.ok) :
    InsRel d.mkt.before d.mkt.after ∧ BufRel d.mkt.before d.mkt.after ∧ ∀ k, k ∉ [d.mkt.key] → Both d.c d.after k := by
  obtain ⟨after, -, -, others⟩ := effect d ok
  have both : InsRel d.mkt.before d.mkt.after ∧ BufRel d.mkt.before d.mkt.after := by
    rw [after]
    exact both_of_eq rfl
  exact ⟨both.1, both.2, fun k no => outside d ok others no⟩

open Percolator.Core.Audit.Cranks in
theorem updateOracle_auth (works : Price.Works) (d : Price) (ok : d.ok) :
    Cranks.MarketAt d.mkt.old d.pid ∧ d.mkt.before.oracleAuth = d.oracle.key ∧ d.oracle.signed := by
  obtain ⟨-, -, -, -, signed, market, -, auth, -⟩ := (works d).mp ok
  exact ⟨market, auth, signed⟩

/-! ### Portfolios: no market changes -/

open Percolator.Core.Audit.Cranks in
theorem initPortfolio_both (effect : NewPfl.Effect) (d : NewPfl) (ok : d.ok) :
    ∀ k, k ∉ [d.pfl.key] → Both d.c d.after k :=
  fun _ no => outside d ok (effect d ok).2.2.2.2 no

open Percolator.Core.Audit.Cranks in
theorem initPortfolio_auth (works : NewPfl.Works) (d : NewPfl) (ok : d.ok) : d.owner.signed := by
  obtain ⟨-, -, -, -, -, signed, -⟩ := (works d).mp ok
  exact signed

open Percolator.Core.Audit.OwnerOps in
theorem setPortfolioMatcher_both (effect : Matcher.Effect) (d : Matcher) (ok : d.ok) :
    ∀ k, k ∉ [d.pfl.key] → Both d.c d.after k :=
  fun _ no => outside d ok (effect d ok).2.2.2.2 no

open Percolator.Core.Audit.OwnerOps in
theorem setPortfolioMatcher_auth (only : Matcher.OnlyIf) (d : Matcher) (ok : d.ok) :
    OwnerOps.PortfolioAt d.pfl.old d.pid ∧ d.pfl.before.owner = d.owner.key ∧ d.owner.signed := by
  obtain ⟨-, -, -, -, signed, portfolio, owner⟩ := only d ok
  exact ⟨portfolio, owner, signed⟩

/-! ### Close: the old Op 19 closed a portfolio or a market; a market is closed by Op 26 now -/

open Percolator.Core.Audit.OwnerOps in
theorem closePortfolio_both (effect : ClosePfl.Effect) (d : ClosePfl) (ok : d.ok) :
    ∀ k, k ∉ [d.pfl.key, d.owner.key] → Both d.c d.after k :=
  fun _ no => outside d ok (effect d ok).2.2.2 no

open Percolator.Core.Audit.OwnerOps in
theorem closePortfolio_auth (only : ClosePfl.OnlyIf) (d : ClosePfl) (ok : d.ok) :
    OwnerOps.PortfolioAt d.pfl.old d.pid ∧ d.pfl.before.owner = d.owner.key ∧ d.owner.signed := by
  obtain ⟨-, -, -, -, -, signed, portfolio, owner, -⟩ := only d ok
  exact ⟨portfolio, owner, signed⟩

open Percolator.Core.Audit.OwnerOps in
theorem closeMarket_both (effect : CloseMkt.Effect) (d : CloseMkt) (ok : d.ok) :
    ∀ k, k ∉ [d.mkt.key, d.dest.key] → Both d.c d.after k :=
  fun _ no => outside d ok (effect d ok).2.2.2 no

/-- No signature: anybody may close a resolved, empty market, and its rent goes to the account that it names. -/
theorem closeMarket_auth (only : OwnerOps.CloseMkt.OnlyIf) (d : OwnerOps.CloseMkt) (ok : d.ok) :
    OwnerOps.MarketAt d.mkt.old d.pid ∧ d.mkt.before.status = STATUS_RESOLVED ∧ d.mkt.before.rentTo = d.dest.key := by
  obtain ⟨-, -, -, -, -, market, status, rent, -⟩ := only d ok
  exact ⟨market, status, rent⟩

/-! ### A new market, a new dex: no market that was there changes -/

theorem createMarket_both (works : CreateMarket.Works) (nothing : CreateMarket.NothingElseChanges)
    (d : CreateMarket.Call) (ok : d.ok) : ∀ k, k ∉ [d.dex.key, d.market.key] → Both d.c d.after k :=
  fun _ no => outside d ok (nothing d ok).1 no

theorem createMarket_auth (works : CreateMarket.Works) (d : CreateMarket.Call) (ok : d.ok) :
    IsRecord d.dex.old d.pid Rec.Dex.size Rec.Dex.marker ∧ IsRecord d.market.old d.pid Rec.Market.size 0 ∧
    d.market.signed := by
  obtain ⟨-, -, -, -, -, signed, dex, -, unused, -⟩ := (works.1 d).mp ok
  exact ⟨dex, unused, signed⟩

theorem initDex_both (nothing : InitDex.NothingElseChanges) (d : InitDex.Call) (ok : d.ok) :
    ∀ k, k ∉ [d.dex.key, d.payer.key, d.vault.key] → Both d.c d.after k :=
  fun _ no => outside d ok (nothing d ok).1 no

theorem initDex_auth (works : InitDex.Works) (d : InitDex.Call) (ok : d.ok) : d.payer.signed ∧ d.dex.signed := by
  obtain ⟨-, -, -, -, signed, -, -, payer, -⟩ := (works d).1 ok
  exact ⟨payer, signed⟩

/-! ### Resolve -/

/-- Old `BufResolvedSweepM` of a market that winds down. -/
def ResolvedSweep (M M' : Rec.Market) : Prop :=
  M'.status = STATUS_RESOLVED ∧ M'.insFronted.toNat = 0 ∧ M'.buffer.toNat ≤ M.buffer.toNat ∧
  M'.totalPosPnl.toNat ≤ M.totalPosPnl.toNat ∧
  let fixed := { M with status := STATUS_RESOLVED, insFronted := 0,
                        resolvedNum := min M.realizedPool M.totalPosPnl, resolvedDen := M.totalPosPnl }
  M' = if fixed.totalPosPnl = 0 then oldSweep fixed else fixed

open Percolator.Core.Audit.Resolve in
/-- `limits` is what `Sane` says of every market. -/
theorem resolveMarket_both (only : ResolveCall.OnlyIf) (effect : ResolveCall.Effect) (d : ResolveCall) (ok : d.ok)
    (limits : Limits d.mkt.before) : ResolvedSweep d.mkt.before d.mkt.after ∧
    (d.mkt.before.insuranceAuth ≠ Pubkey.zero → d.mkt.before.insurance.toNat ≤ d.mkt.after.insurance.toNat) ∧
    ∀ k, k ∉ [d.mkt.key] → Both d.c d.after k := by
  obtain ⟨after, -, -, others⟩ := effect d ok
  obtain ⟨-, -, -, -, -, -, -, -, -, -, room⟩ := only d ok
  have home : d.mkt.before.insuranceAuth ≠ Pubkey.zero ∨ d.mkt.before.rewardRecipient ≠ Pubkey.zero := by
    unfold Limits at limits
    grind
  have keeps := settled_keeps d.resolved
  rw [← after] at keeps
  obtain ⟨status, -, -, -, lent, total, less⟩ := keeps
  refine ⟨⟨status, ?_, less, ?_, ?_⟩, fun keyed => ?_, fun k no => outside d ok others no⟩
  · rw [lent]
    rfl
  · rw [total]
    exact Nat.le_refl _
  · rw [after]
    unfold settled
    by_cases empty : d.resolved.totalPosPnl = 0
    · rw [if_pos empty, handOn_eq d.resolved home rfl]
      exact (if_pos empty).symm
    · rw [if_neg empty]
      exact (if_neg empty).symm
  · rw [after]
    unfold settled
    split
    · rename_i empty
      have room := room empty
      unfold Room at room
      have keyed' : d.resolved.insuranceAuth ≠ Pubkey.zero := keyed
      rw [if_pos keyed'] at room
      unfold handOn
      rw [if_pos keyed']
      show d.resolved.insurance.toNat ≤ (d.resolved.insurance + (d.resolved.realizedPool + looseToInsurance d.resolved)).toNat
      have fits := room.1
      unfold Resolve.Fits at fits
      rw [UInt64.toNat_add, UInt64.toNat_add, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
      omega
    · exact Nat.le_refl _

open Percolator.Core.Audit.Resolve in
theorem resolveMarket_auth (only : ResolveCall.OnlyIf) (d : ResolveCall) (ok : d.ok) :
    Resolve.MarketAt d.mkt.old d.pid ∧ d.mkt.before.status = STATUS_WINDDOWN ∧ d.mkt.before.oiLong = 0 ∧
    d.mkt.before.oiShort = 0 ∧ d.mkt.before.activeLegs = 0 := by
  obtain ⟨-, -, -, market, status, long, short, -, -, legs, -⟩ := only d ok
  exact ⟨market, status, long, short, legs⟩

end Percolator.Core.OldSimpleBoth
