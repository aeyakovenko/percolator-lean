import LeanSVM.Verify.PromiseHandler
import LeanSVM.Verify.TransactionDsl
import Percolator.Core.Audit.Headline
import Percolator.Core.Audit.Never
import Percolator.Core.Audit.Takeover
import Percolator.Core.Audit.TradeOp11
import Percolator.Core.Audit.TradeOp23
import Percolator.Core.Audit.WithdrawCollateral

/-! The old promises about a model of Core (`PromiseCoreConservation`, `PromiseCoreCustodyNi`, `PromiseCoreMultiDex`,
`PromiseCoreWorld`, `AdlDustBoundary`), here about the program, from the sentences of its pages alone. Every new
sentence is a hypothesis; `EntryStep` is the SDK's text of what one step is.

PromiseCoreConservation
- `core_five_bucket_conservation`, `core_solvency_from_genesis`: `users_covered`
- `core_vault_debits_restricted`: `only_signers_lower_the_vault`. Which operations pay: `wip-w143/derive/Outflow.lean`
- `core_vault_monotone_without_outflow`: `vault_never_falls`
- `core_rules_and_authorities_frozen`: `market_stays`, `market_frozen` in `wip-w143/derive/Histories.lean`
PromiseCoreCustodyNi
- `hostile_counterparty_cannot_unilaterally_modify_flat`: `flat_step`
- `other_users_cannot_reduce_flat_cash`: `flat_ever`
- `trade_requires_signature_or_opt_in`: `trade_needs_signature`, `matcher_trade_needs_consent`
- `withdrawal_requires_owner_signature`, `third_party_cannot_withdraw`: `withdrawal_needs_owner`
- `hostile_sibling_cannot_touch_locked_mm`: `other_market_keeps_lock`; to the last byte in a trade and a takeover:
  `trade_other_markets`, `takeover_other_markets`
PromiseCoreMultiDex
- `multi_dex_disjoint_isolation`, `multi_dex_ledger_isolated`, `multi_dex_market_rules_isolated`: `apart`, `apart_ever`
- `multi_dex_parallel_compose`, `two_dex_solvency_compose`: `both_covered`
- `frozen_upgrade_authority_preserved`: no promise of these programs. It restated a rule of Solana's loader. That nobody
  upgrades a deployed program is an assumption, named in AUDIT.md.
AdlDustBoundary
- `adlDust_jump_boundary`: `cut_side_margin`

What is weaker is said at each theorem. -/
set_option autoImplicit false

namespace OldFromNewCoreModel
open LeanSVM LeanSVM.Verify Percolator Percolator.Core
open Percolator.Core.Audit Percolator.Core.Audit.Positions Percolator.Core.Audit.Headline Percolator.Core.Audit.Never

/-! ### Histories -/

theorem path_append {R : Chain → TxEntry → Chain → Prop} {a b c : Chain} {es fs : List TxEntry}
    (first : HistoryPath R a es b) (second : HistoryPath R b fs c) : HistoryPath R a (es ++ fs) c := by
  induction first with
  | nil => exact second
  | entry step _ ih => exact .entry step (ih second)
  | reap _ ih => exact .reap (ih second)
  | time slot accts _ ih => exact .time slot accts (ih second)

/-- Some history leads from `c` to `c'`. -/
def Between (dep : Deployment) (c c' : Chain) : Prop := ∃ es, HistoryPath (EntryStep dep) c es c'

theorem Between.trans {dep : Deployment} {a b c : Chain} (x : Between dep a b) (y : Between dep b c) :
    Between dep a c := ⟨_, path_append x.choose_spec y.choose_spec⟩

theorem reached_next {dep : Deployment} {c c' : Chain} (reached : Reached Percolator.Core.program dep c)
    (path : Between dep c c') : Reached Percolator.Core.program dep c' := by
  obtain ⟨entry, ne, c₀, es, fresh, before⟩ := reached
  exact ⟨entry, ne, c₀, _, fresh, path_append before path.choose_spec⟩

theorem reap_either (c : Chain) (k : Pubkey) : (reapZeroLamportAccounts c).acctOrEmpty k = c.acctOrEmpty k ∨
    ((reapZeroLamportAccounts c).acctOrEmpty k).data.size = 0 := by
  unfold Chain.acctOrEmpty reapZeroLamportAccounts
  cases get : c.accts k with
  | none => simp [get]
  | some a =>
    by_cases empty : a.lamports = 0
    · exact .inr (by simp [get, empty])
    · exact .inl (by simp [get, empty])

theorem time_same {a b : Chain} (accts : b.accts = a.accts) (k : Pubkey) : b.acctOrEmpty k = a.acctOrEmpty k := by
  unfold Chain.acctOrEmpty
  rw [accts]

/-! ### The vault -/

/-- `core_solvency_from_genesis`, `core_five_bucket_conservation`: over any history the vault holds the money of all
portfolios together, and of each one. Weaker: at most what the vault holds, not the exact sum; the DEX stores no totals.
New premise: `OnlyItSigns`. -/
theorem users_covered (stays : StaysSane) {dep : Deployment} {c : Chain} {dex : Pubkey}
    (reached : Reached Percolator.Core.program dep c) (is : DexOf c dep.progId dex)
    (own : OnlyItSigns dep (dexAt c dex).vaultPda) :
    (∀ ks : List Pubkey, ks.Nodup → owedByAll c dep.progId dex ks ≤ tokens c (dexAt c dex).vaultPda) ∧
    ∀ p, PortfolioOf c dep.progId dex p → money c p ≤ tokens c (dexAt c dex).vaultPda := by
  have all := ((stays dep c dex reached is).2 own).2
  refine ⟨all, fun p mine => ?_⟩
  have one := all [p] (List.nodup_cons.mpr ⟨List.not_mem_nil, List.nodup_nil⟩)
  have other : ¬ MarketOf c dep.progId dex p := fun h => absurd (mine.2.1.symm.trans h.2.1) (by decide)
  unfold owedByAll owedBy at one
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, ite_eq_right other, ite_eq_left mine] at one
  unfold money
  omega

/-- `core_vault_debits_restricted`: a step that lowers the vault is an instruction of this program, and somebody
signed it who gives up money in a record. Weaker: it says who signed, not which operation it was. -/
theorem only_signers_lower_the_vault (falls : VaultFallsOnlyForSigners) {dep : Deployment} {dex : Pubkey} {c c' : Chain}
    {e : TxEntry} (next : Next dep dex c e c') (own : OnlyItSigns dep (vaultOf c dex))
    (less : tokens c' (vaultOf c dex) < tokens c (vaultOf c dex)) :
    ∃ metas sg data calls, e = .ours metas sg data calls ∧ ∃ k, signedAway c c' dep.progId dex sg k ≠ 0 := by
  obtain ⟨metas, sg, data, calls, is, bound⟩ := falls dep dex c c' e next own less
  refine ⟨metas, sg, data, calls, is, Classical.byContradiction fun none => ?_⟩
  have zero : ((metas.map (·.key)).eraseDups.map (signedAway c c' dep.progId dex sg)).sum = 0 :=
    List.sum_eq_zero_iff_forall_eq_nat.mpr fun x h => by
      obtain ⟨k, -, rfl⟩ := List.mem_map.mp h
      exact Classical.byContradiction fun ne => none ⟨k, ne⟩
  omega

/-- Steps and time, one after the other. `R` is what a step may do. -/
inductive Run (R : Chain → TxEntry → Chain → Prop) : Chain → Chain → Prop where
  | nil (c : Chain) : Run R c c
  | step {a b c e} (one : R a e b) (rest : Run R b c) : Run R a c
  | time {a b c} (slot : a.slot.toNat ≤ b.slot.toNat) (accts : b.accts = a.accts) (rest : Run R b c) : Run R a c

/-- A step in which nobody who signs takes anything out of this DEX. -/
def TakesNothing (dep : Deployment) (dex : Pubkey) (c : Chain) (e : TxEntry) (c' : Chain) : Prop :=
  EntryStep dep c e c' ∧
  ∀ metas sg data calls, e = .ours metas sg data calls → ∀ k, signedAway c c' dep.progId dex sg k = 0

/-- `core_vault_monotone_without_outflow`: as long as nobody who signs takes something out, the vault never falls. -/
theorem vault_never_falls (falls : VaultFallsOnlyForSigners) (dexStays : ADexStays) {dep : Deployment} {dex : Pubkey}
    {c c' : Chain} (reached : Reached Percolator.Core.program dep c) (is : DexOf c dep.progId dex)
    (own : OnlyItSigns dep (vaultOf c dex)) (run : Run (TakesNothing dep dex) c c') :
    tokens c (vaultOf c dex) ≤ tokens c' (vaultOf c dex) := by
  induction run with
  | nil => exact Nat.le_refl _
  | @step a b _ e one _ ih =>
    have next : Next dep dex a e b := ⟨reached, is, one.1⟩
    obtain ⟨isB, -, same, -⟩ := dexStays dep dex a b e next
    have vault : vaultOf b dex = vaultOf a dex := by
      unfold vaultOf
      rw [same]
    have rest := ih (reached_next reached ⟨_, .entry one.1 (.nil _)⟩) isB (vault.symm ▸ own)
    rw [vault] at rest
    refine Nat.le_trans (Nat.le_of_not_lt fun less => ?_) rest
    obtain ⟨metas, sg, data, calls, which, k, some⟩ := only_signers_lower_the_vault falls next own less
    exact some (one.2 metas sg data calls which k)
  | @time a b _ slot accts _ ih =>
    have same := time_same accts
    have rest := ih (reached_next reached ⟨_, .time slot accts (.nil _)⟩) (by
      unfold DexOf at *
      rwa [same]) (by
      unfold vaultOf dexNow at *
      rwa [same])
    unfold vaultOf dexNow tokens at *
    rwa [same, same] at rest

/-! ### A portfolio without positions, whose owner signs nothing -/

def Unsigned (c : Chain) (p : Pubkey) (e : TxEntry) : Prop :=
  ∀ metas sg data calls, e = .ours metas sg data calls → (portfolioNow c p).owner ∉ sg

/-- What the old text called flat. That it holds no margin follows (`SumsExact`). -/
def Flat (c : Chain) (p : Pubkey) : Prop := positions c p = [] ∧ (portfolioAt c p).matcherCtx = Pubkey.zero

/-- `hostile_counterparty_cannot_unilaterally_modify_flat`: whatever step happens without the owner's signature, the
portfolio stays theirs, gets no position and no matcher, and has at least its money. -/
theorem flat_step (sane : StaysSane) (untouched : Untouched) (onlyMe : OnlyMeTakesOutAndNamesAMatcher)
    {dep : Deployment} {dex p : Pubkey} {c c' : Chain} {e : TxEntry} (next : Next dep dex c e c')
    (mine : PortfolioOf c dep.progId dex p) (flat : Flat c p) (unsigned : Unsigned c p e) :
    PortfolioOf c' dep.progId dex p ∧ OnlyMoneyAndMargins (portfolioNow c p) (portfolioNow c' p) ∧ Flat c' p ∧
    money c p ≤ money c' p := by
  obtain ⟨still, same, -⟩ := onlyMe dep dex p c c' e next mine unsigned
  have matcher : (portfolioAt c' p).matcherCtx = Pubkey.zero := by
    have : (portfolioNow c' p).matcherCtx = (portfolioNow c p).matcherCtx := by rw [same]
    exact this.trans flat.2
  suffices positions c' p = positions c p ∧ money c p ≤ money c' p from
    ⟨still, same, ⟨this.1.trans flat.1, matcher⟩, this.2⟩
  obtain ⟨reached, is, step⟩ := next
  cases e with
  | ours metas sg data calls =>
    exact untouched dep dex p c c' metas sg ⟨reached.1, (sane dep c dex reached is).1, data, calls, step⟩ mine
      (unsigned _ _ _ _ rfl) flat.2 fun k held => by
        unfold marketKeys at held
        rw [flat.1] at held
        exact absurd held List.not_mem_nil
  | other other =>
    have here : ∃ a, c.accts p = some a := by
      cases get : c.accts p with
      | some a => exact ⟨a, rfl⟩
      | none =>
        have size := mine.2.1
        unfold Chain.acctOrEmpty at size
        rw [get] at size
        exact absurd (show (0 : Nat) = _ from size) (by decide)
    obtain ⟨a, get⟩ := here
    have at_ : c.acctOrEmpty p = a := by
      unfold Chain.acctOrEmpty
      rw [get]
    obtain ⟨lamports, -, after⟩ := step.other_keeps_owned get (at_ ▸ mine.1)
    have data : (c'.acctOrEmpty p).data = (c.acctOrEmpty p).data := by
      unfold Chain.acctOrEmpty
      rw [get, after]
    unfold positions money portfolioAt
    rw [data]
    exact ⟨rfl, Nat.le_refl _⟩

/-- `other_users_cannot_reduce_flat_cash`: over any history that the owner signs nothing in. `ever` is
`Proofs.Never.portfolioStays_ever`, which sentence 3 of `Never` names; here only for the removal of empty accounts. -/
theorem flat_ever (sane : StaysSane) (untouched : Untouched) (onlyMe : OnlyMeTakesOutAndNamesAMatcher)
    (real : EveryRecordNamesARealDex) {dep : Deployment} {dex p : Pubkey}
    (ever : ∀ {c c' : Chain} {es : List TxEntry}, Reached Percolator.Core.program dep c →
      PortfolioOf c dep.progId dex p → HistoryPath (EntryStep dep) c es c' →
      (∀ metas sg data calls, TxEntry.ours metas sg data calls ∈ es → (portfolioNow c p).owner ∉ sg) →
      PortfolioOf c' dep.progId dex p ∧ OnlyMoneyAndMargins (portfolioNow c p) (portfolioNow c' p))
    {c c' : Chain} {es : List TxEntry} (reached : Reached Percolator.Core.program dep c)
    (mine : PortfolioOf c dep.progId dex p) (flat : Flat c p) (path : HistoryPath (EntryStep dep) c es c')
    (unsigned : ∀ metas sg data calls, TxEntry.ours metas sg data calls ∈ es → (portfolioNow c p).owner ∉ sg) :
    PortfolioOf c' dep.progId dex p ∧ Flat c' p ∧ money c p ≤ money c' p := by
  induction path with
  | nil => exact ⟨mine, flat, Nat.le_refl _⟩
  | @entry a b _ e _ step _ ih =>
    obtain ⟨still, same, flatB, more⟩ := flat_step sane untouched onlyMe
      ⟨reached, real dep dex p a reached (.inr mine), step⟩ mine flat
      fun metas sg data calls is => unsigned metas sg data calls (is ▸ List.mem_cons_self)
    have owner : (portfolioNow b p).owner = (portfolioNow a p).owner := by rw [same]
    obtain ⟨last, flatC, rest⟩ := ih (reached_next reached ⟨_, .entry step (.nil _)⟩) still flatB
      fun metas sg data calls is => owner ▸ unsigned metas sg data calls (List.mem_cons_of_mem _ is)
    exact ⟨last, flatC, Nat.le_trans more rest⟩
  | @reap a _ _ _ ih =>
    have still := (ever reached mine (.reap (.nil _)) fun _ _ _ _ h => absurd h List.not_mem_nil).1
    have same : (reapZeroLamportAccounts a).acctOrEmpty p = a.acctOrEmpty p :=
      (reap_either a p).resolve_right fun gone => absurd (gone.symm.trans still.2.1) (by decide)
    have result := ih (reached_next reached ⟨_, .reap (.nil _)⟩) still
    unfold Flat money positions portfolioAt portfolioNow at *
    rw [same] at result
    exact result flat unsigned
  | @time a b _ _ slot accts _ ih =>
    have same := time_same accts p
    have result := ih (reached_next reached ⟨_, .time slot accts (.nil _)⟩)
    unfold PortfolioOf Flat money positions portfolioAt portfolioNow at *
    rw [same] at result
    exact result mine flat unsigned

/-! ### Trades, withdrawals and other markets -/

theorem market_is_no_portfolio {d : TradeText.Deal} (stay : TradeText.AccountsStay d) {f : TradeText.Fill}
    (mem : f ∈ d.fills) {p : Pubkey} (mine : PortfolioOf d.before d.pid d.dex p) : p ≠ f.market := by
  rintro rfl
  have kept := (stay.2.2 f.market (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_map_of_mem mem)))).2.1
  exact absurd ((stay.2.1 f mem).2.1.symm.trans (kept.trans mine.2.1)) (by decide)

/-- `trade_requires_signature_or_opt_in`, Op 11: a portfolio that a trade changes is one of the two, and its owner
signed. -/
theorem trade_needs_signature (onlyIf : TradeOp11.OnlyIf) (does : TradeOp11.WhatItDoes) (t : TradeOp11.Call)
    (h : t.Happened) {p : Pubkey} (mine : PortfolioOf t.c t.pid t.dex.key p)
    (changed : t.after.acctOrEmpty p ≠ t.c.acctOrEmpty p) : (portfolioAt t.c p).owner ∈ t.sg := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, first, own1, second, own2, -⟩ := (onlyIf t h).1
  obtain ⟨⟨-, -, -, -, -, -, -, -, -, -, -, nothing, stay, -⟩, -⟩ := does t h
  have listed := Classical.byContradiction fun out => changed (nothing.1 p out)
  rcases List.mem_cons.mp listed with rfl | listed
  · change t.buyer.before.owner ∈ t.sg
    rw [own1]
    exact first
  rcases List.mem_cons.mp listed with rfl | listed
  · change t.seller.before.owner ∈ t.sg
    rw [own2]
    exact second
  obtain ⟨f, mem, is⟩ := List.mem_map.mp listed
  exact absurd is.symm (market_is_no_portfolio stay mem mine)

/-- The same for Op 23: the owner signed, or the portfolio names the matcher that was called. -/
theorem matcher_trade_needs_consent (onlyIf : TradeOp23.OnlyIf) (does : TradeOp23.WhatItDoes) (t : TradeOp23.Call)
    (h : t.Happened) {p : Pubkey} (mine : PortfolioOf t.c t.pid t.dex.key p)
    (changed : t.after.acctOrEmpty p ≠ t.c.acctOrEmpty p) :
    (portfolioAt t.c p).owner ∈ t.sg ∨
    ((portfolioAt t.c p).matcherCtx = t.ctx.key ∧ (portfolioAt t.c p).matcherCtx ≠ Pubkey.zero) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, signs, owns, -, chose, some, own, -, -, other, -⟩ := (onlyIf t h).1
  obtain ⟨⟨-, -, -, -, -, -, -, -, -, -, -, nothing, stay, -⟩, -⟩ := does t h
  have listed := Classical.byContradiction fun out => changed (nothing.1 p out)
  rcases List.mem_cons.mp listed with rfl | listed
  · refine .inl ?_
    change t.taker.before.owner ∈ t.sg
    rw [owns]
    exact signs
  rcases List.mem_cons.mp listed with rfl | listed
  · exact .inr ⟨chose, fun zero => some (chose.symm.trans zero)⟩
  rcases List.mem_append.mp listed with ctx | listed
  · obtain rfl := List.mem_singleton.mp ctx
    exact absurd (own.symm.trans mine.1) other
  obtain ⟨f, mem, is⟩ := List.mem_map.mp listed
  exact absurd is.symm (market_is_no_portfolio stay mem mine)

/-- `hostile_sibling_cannot_touch_locked_mm`, for every instruction: the lock of a position that has no loss and keeps
its units falls at most to its new maintenance margin, whatever the call does in other markets. Weaker: the old text said
that the lock does not change at all. It can grow from free money, and shrink when the margin is smaller. -/
theorem other_market_keeps_lock (locks : LockStaysWithUnits) {dep : Deployment} {dex p : Pubkey} {c c' : Chain}
    {metas : List TxAccMeta} {sg : List Pubkey} (call : Call dep dex c metas sg c')
    (mine : PortfolioOf c dep.progId dex p) {l l' : Rec.Leg} (before : l ∈ sided c p) (after : l' ∈ sided c' p)
    (market : l'.market = l.market) (side : l'.side = l.side) (units : l'.rawBasis = l.rawBasis)
    (some : l.rawBasis ≠ 0) (noLoss : 0 ≤ booked c l) : min l.lockedMm.toNat l'.cachedMm.toNat ≤ l'.lockedMm.toNat := by
  have bound := locks dep dex p c c' metas sg call mine l before l' after market side
  have zero : (-(booked c l)).toNat = 0 := by omega
  have positive : 0 < l.rawBasis.toNat := Nat.pos_of_ne_zero fun h => some (UInt64.toNat_inj.mp h)
  rwa [zero, Nat.sub_zero, units, Nat.mul_div_cancel _ positive] at bound

/-- In a trade nothing changes at all in a market that is not traded, for the two and for everybody else. -/
theorem trade_other_markets {d : TradeText.Deal} {written : List Pubkey}
    (nothing : TradeText.NothingElseChanges d written)
    {p k : Pubkey} (one : p ∈ [d.a, d.b] ∨ p ∉ d.a :: d.b :: written ++ d.fills.map (·.market))
    (other : k ∉ d.fills.map (·.market)) (l : Rec.Leg) (at_ : l.market = k) :
    l ∈ positions d.before p ↔ l ∈ positions d.after p := by
  rcases one with two | out
  · exact (nothing.2.2.1 p two).2 l (at_ ▸ other)
  · unfold positions
    rw [nothing.1 p out]

/-- In a takeover nothing changes at all in another market, for the two and for everybody else. -/
theorem takeover_other_markets (moves : TakeoverText.OnlyThisPositionMoves) (only : TakeoverText.OnlyTheseAccounts)
    (r : TakeoverText.Call) (h : r.Happened) {p : Pubkey} (mine : p ≠ r.hit.market) (l : Rec.Leg)
    (other : l.market ≠ r.hit.market) : l ∈ positions r.c p ↔ l ∈ positions r.after p := by
  by_cases two : p ∈ [r.loser.key, r.taker.key]
  · exact (moves r h).2.2.2.2.2.2.1 p two l other
  · unfold positions
    rw [r.after_of_onlyChanges h.1 (only r h).1 fun listed => (List.mem_cons.mp listed).elim mine two]

/-- `withdrawal_requires_owner_signature`, `third_party_cannot_withdraw`: in any state of the market. -/
theorem withdrawal_needs_owner (onlyIf : Withdraw.OnlyIf) (d : Withdraw.Call) (ok : d.ok) :
    d.pfl.before.owner ∈ d.sg := by
  obtain ⟨-, -, -, -, -, -, -, -, owns, signs, -⟩ := (onlyIf.1 d ok).1
  rw [owns]
  exact signs

/-! ### Two DEXes -/

/-- One step that changes a record of another DEX leaves every record and the vault of this one. -/
theorem apart (dexes : DexesAreApart) {dep : Deployment} {a b k : Pubkey} {c c' : Chain} {e : TxEntry}
    (next : Next dep a c e c') (isB : DexOf c dep.progId b) (ne : a ≠ b) (own : OnlyItSigns dep (vaultOf c b))
    (record : OfDex c dep.progId a k ∨ OfDex c' dep.progId a k)
    (changed : (c'.acctOrEmpty k).data ≠ (c.acctOrEmpty k).data) :
    (∀ j, OfDex c dep.progId b j → (c'.acctOrEmpty j).data = (c.acctOrEmpty j).data) ∧
    tokens c (vaultOf c b) ≤ tokens c' (vaultOf c b) :=
  ⟨fun j mine => (dexes dep a b k j c c' e next isB ne own record changed mine).1,
    (dexes dep a b k b c c' e next isB ne own record changed (.inl ⟨rfl, isB⟩)).2⟩

/-- A step that changes a record of some other DEX. -/
def ChangesAnother (dep : Deployment) (b : Pubkey) (c : Chain) (e : TxEntry) (c' : Chain) : Prop :=
  EntryStep dep c e c' ∧ ∃ a k, a ≠ b ∧ DexOf c dep.progId a ∧
    (OfDex c dep.progId a k ∨ OfDex c' dep.progId a k) ∧ (c'.acctOrEmpty k).data ≠ (c.acctOrEmpty k).data

/-- `multi_dex_disjoint_isolation` over any number of such steps: the record of the DEX and each of its markets stay to
the last byte, and its vault never falls. For portfolios: each step, `apart`. The old premise was that no account of
this DEX is writable in any of the steps; here nothing is assumed about the accounts that a step is passed. New premise:
`OnlyItSigns`, for the vault. -/
theorem apart_ever (dexes : DexesAreApart) (dexStays : ADexStays) (stays : AMarketStaysUntilItHasEnded)
    {dep : Deployment} {b : Pubkey} {c c' : Chain} (reached : Reached Percolator.Core.program dep c)
    (isB : DexOf c dep.progId b) (own : OnlyItSigns dep (vaultOf c b)) (run : Run (ChangesAnother dep b) c c') :
    (c'.acctOrEmpty b).data = (c.acctOrEmpty b).data ∧
    (∀ k, MarketOf c dep.progId b k → (c'.acctOrEmpty k).data = (c.acctOrEmpty k).data) ∧
    tokens c (vaultOf c b) ≤ tokens c' (vaultOf c b) := by
  induction run with
  | nil => exact ⟨rfl, fun _ _ => rfl, Nat.le_refl _⟩
  | @step x y _ e one _ ih =>
    obtain ⟨step, a, k, ne, isA, record, changed⟩ := one
    obtain ⟨same, more⟩ := apart dexes ⟨reached, isA, step⟩ isB ne own record changed
    have dexData := same b (.inl ⟨rfl, isB⟩)
    have vault : vaultOf y b = vaultOf x b := by
      unfold vaultOf dexNow
      rw [dexData]
    obtain ⟨last, markets, rest⟩ := ih (reached_next reached ⟨_, .entry step (.nil _)⟩)
      (dexStays dep b x y e ⟨reached, isB, step⟩).1 (vault.symm ▸ own)
    rw [vault] at rest
    refine ⟨last.trans dexData, fun m market => ?_, Nat.le_trans more rest⟩
    have data := same m (.inr (.inl market))
    refine (markets m ?_).trans data
    rcases stays dep b m x y e ⟨reached, isB, step⟩ market with still | gone
    · exact still.1
    · have size := gone.2
      rw [data, market.2.1] at size
      exact absurd size (by decide)
  | @time x y _ slot accts _ ih =>
    have same := time_same accts
    have result := ih (reached_next reached ⟨_, .time slot accts (.nil _)⟩)
    unfold DexOf MarketOf marketAt vaultOf dexNow tokens at *
    simp only [same] at result
    exact result isB own

/-- `multi_dex_parallel_compose`, `two_dex_solvency_compose`: whatever happens in both, in any order, both vaults cover
what their DEX owes. -/
theorem both_covered (stays : StaysSane) {dep : Deployment} {c : Chain}
    (reached : Reached Percolator.Core.program dep c) :
    ∀ dex, DexOf c dep.progId dex → OnlyItSigns dep (dexAt c dex).vaultPda →
      VaultUsable c dex ∧ VaultCovers c dep.progId dex (dexAt c dex).vaultPda :=
  fun dex is own => (stays dep c dex reached is).2 own

/-! ### The margin of a side that was cut -/

/-- `adlDust_jump_boundary` in the new formula: the first contract that a cut takes off a side raises the margin of a
position from 100 to 101. -/
theorem cut_side_margin {l : Rec.Leg} {m m' : Rec.Market} (side : l.side = SIDE_LONG) (basis : l.rawBasis = 1_000_000)
    (raw : m.rawBasisLong = 1_000_000) (price : m.markPrice = 1_000) (least : m.minMm = 10) (oi : m.oiLong = 1_000_000)
    (raw' : m'.rawBasisLong = 1_000_000) (price' : m'.markPrice = 1_000) (least' : m'.minMm = 10)
    (oi' : m'.oiLong = 999_999) : marginNeeded l m 1_000 = 100 ∧ marginNeeded l m' 1_000 = 101 := by
  constructor <;>
    (simp only [marginNeeded, contractsUp, sideUnits, sideContracts, *, beq_self_eq_true, ite_true]; decide)

end OldFromNewCoreModel
