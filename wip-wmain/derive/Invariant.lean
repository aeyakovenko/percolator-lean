import Percolator.Core.Proofs.RowTables
import Percolator.Core.Proofs.InsurersRows
import LeanSVM.Verify.PromiseHandler
import Percolator.Core.Audit.Headline
import Percolator.Core.Audit.Never
import Percolator.Core.Audit.Program
import Percolator.Core.Proofs.HistoryOps
/-! Old promises over whole histories (`TypedChainComposition`, `PromiseCoreCompiledBridge`,
`PromiseCoreWaveHandlersLiq`, `PromiseCoreMktInsLaw`), from `Headline`, `Never` and `Program` alone. Every new
sentence is a hypothesis; nothing of `Core/Proofs` is used. New premises are named at each theorem.

Old theorems of PromiseCoreCompiledBridge. A name without a file is in this one, `X.y` is in `X.lean`.
- compiled_trace_abstract_solvency: solvent
- compiled_trace_backs_five_buckets (of PromiseCoreFlatExit): solvent
- close_reaped: Owner.closePortfolio_effect, Owner.closeMarket_effect
- reaped_trace_safety: market_stays, market_frozen
- LedgerTrace.typed: helper: used only by the theorems about LedgerTrace
- LedgerTrace.handler: reached_next (any accepted call goes on from a reached chain, with no premise about funds)
- LedgerTrace.safety: market_stays, solvent, surplus_stays
- initDex_summary: InitDex.old_success
- updateOracle_summary: Cranks.updateOracleAuthAndBudget
- depositCollateral_summary: Payments.dep_onlyWithPermission, Payments.dep_tokensArrive, Payments.dep_goalGetsIt
- withdrawCollateral_summary: Op7Open.books
- liquidate_summary: in wip-wrip OldLiq.healthyRefused, OldLiq.onlyActiveAndYoung, OldLiq.onlyBankrupt
- initDex_rejects_token2022_accounting_extensions: ends by decision of the user (Token-2022 is not taken as money)
- collateral_mint_freeze_guard: InitDex.freeze_guard
- default_cpi_no_token2022_owner_escalation: gone: internal, approved; nobody uses it; it repeats a theorem of lean-svm
  (`defaultCpiHandler_token2022NoOwnerEscalation`), which stays there
- vault_owned_by_pda_no_delegate: vault_no_delegate
- compiled_trace_vault_no_delegate: vault_no_delegate
- initDex_establishes_globalInv: InitDex.old_genesis
- genesis_initDex_trace_globalInv: InitDex.old_genesis, solvent, margin_exact, surplus_stays, no_unauthorized_outflow
  (the old one also adds up what every step paid in and out; here it is said of each step)
- genesis_initDex_concrete_witness: InitDex.one_is_made, InitDex.old_genesis
- absRel_total_unique: gone: internal, approved; nobody uses it; it says that the old abstract world is a function of the chain
- absRel_refines_image: helper: about the old abstract world, which no new sentence needs
- compiled_trace_lifts_inv: helper: about the old abstract world, which no new sentence needs
- absSolvent_of_inv: helper: about the old abstract world, which no new sentence needs
- coreTrace_of_typedChainTrace: helper: used only by compiled_trace_abstract_solvency
- coreStep_image_preserves_solvency: helper: used only by compiled_trace_abstract_solvency
- witness_isDexAcct: helper: used only by absRel_witness
- absRel_witness: gone: internal, approved; nobody uses it; an example of the old abstract world
- globalInv_nonzero_cachedIm_witness: Witnesses.sane_with_positions
-/
set_option autoImplicit false

namespace OldFromNewHistories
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

/-- What each entry, each removal of empty accounts and the passing of time keep, holds at the end. -/
theorem walk {dep : Deployment} {Inv : Chain → Prop} {c c' : Chain} (path : Between dep c c')
    (reached : Reached Percolator.Core.program dep c) (start : Inv c)
    (entry : ∀ a e b, Between dep c a → Reached Percolator.Core.program dep a → EntryStep dep a e b → Inv a → Inv b)
    (reap : ∀ a, Reached Percolator.Core.program dep a →
      Reached Percolator.Core.program dep (reapZeroLamportAccounts a) → Inv a → Inv (reapZeroLamportAccounts a))
    (time : ∀ a b : Chain, a.slot.toNat ≤ b.slot.toNat → b.accts = a.accts → Inv a → Inv b) : Inv c' := by
  obtain ⟨es, path⟩ := path
  suffices ∀ x, Between dep c x → HistoryPath (EntryStep dep) x es c' → Inv x → Inv c' from
    this c ⟨[], .nil _⟩ path start
  clear path start
  intro x before path now
  induction path with
  | nil => exact now
  | entry step _ ih =>
    exact ih (before.trans ⟨_, .entry step (.nil _)⟩) (entry _ _ _ before (reached_next reached before) step now)
  | reap _ ih =>
    have more := before.trans ⟨_, .reap (.nil _)⟩
    exact ih more (reap _ (reached_next reached before) (reached_next reached more) now)
  | time slot accts _ ih => exact ih (before.trans ⟨_, .time slot accts (.nil _)⟩) (time _ _ slot accts now)

theorem reap_same {c : Chain} {k : Pubkey} (funded : (c.acctOrEmpty k).lamports ≠ 0) :
    (reapZeroLamportAccounts c).acctOrEmpty k = c.acctOrEmpty k := by
  unfold Chain.acctOrEmpty reapZeroLamportAccounts at *
  cases get : c.accts k with
  | none => simp [get]
  | some a =>
    simp only [get] at funded
    simp [get, funded]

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

/-! ### A DEX stays: its vault, its mint and its account (`AuthFrozen` for the DEX, `reaped_trace_safety`) -/

/-- The DEX is there, holds SOL, and is the one from the start except for the number of the next market. -/
def DexKept (c : Chain) (pid dex : Pubkey) (x : Chain) : Prop :=
  DexOf x pid dex ∧ (x.acctOrEmpty dex).lamports ≠ 0 ∧
  dexNow x dex = { dexNow c dex with nextMarketId := (dexNow x dex).nextMarketId }

/-- Premise of the old one too: the DEX account is alive at the start. -/
theorem dex_stays (stays : ADexStays) {dep : Deployment} {dex : Pubkey} {c c' : Chain}
    (reached : Reached Percolator.Core.program dep c) (is : DexOf c dep.progId dex)
    (alive : (c.acctOrEmpty dex).lamports ≠ 0) (path : Between dep c c') : DexKept c dep.progId dex c' := by
  refine walk (Inv := DexKept c dep.progId dex) path reached ⟨is, alive, rfl⟩ ?_ ?_ ?_
  · intro a e b _ reachedA step ⟨isA, _, same⟩
    obtain ⟨isB, aliveB, sameB, -⟩ := stays dep dex a b e ⟨reachedA, isA, step⟩
    refine ⟨isB, aliveB, ?_⟩
    rw [sameB, same]
  · intro a _ _ ⟨isA, aliveA, same⟩
    unfold DexKept DexOf dexNow at *
    rw [reap_same aliveA]
    exact ⟨isA, aliveA, same⟩
  · intro a b slot accts ⟨isA, aliveA, same⟩
    unfold DexKept DexOf dexNow at *
    rw [time_same accts]
    exact ⟨isA, aliveA, same⟩

/-- The old wording: mint and vault are the same after any history. -/
theorem dex_keys_frozen (stays : ADexStays) {dep : Deployment} {dex : Pubkey} {c c' : Chain}
    (reached : Reached Percolator.Core.program dep c) (is : DexOf c dep.progId dex)
    (alive : (c.acctOrEmpty dex).lamports ≠ 0) (path : Between dep c c') :
    DexOf c' dep.progId dex ∧ (dexNow c' dex).quoteMint = (dexNow c dex).quoteMint ∧
    (dexNow c' dex).vaultPda = (dexNow c dex).vaultPda := by
  obtain ⟨isB, -, same⟩ := dex_stays stays reached is alive path
  refine ⟨isB, ?_, ?_⟩
  all_goals rw [same]

/-! ### The vault and the money (`typedChainTrace_vault_never_insolvent`, `vault_owned_by_pda_no_delegate`) -/

/-- In every history the vault is the DEX's own token account and holds what the DEX owes. New premise: `OnlyItSigns`
(the old `TypedWorld` assumed the same). -/
theorem solvent (stays : StaysSane) {dep : Deployment} {c : Chain} {dex : Pubkey}
    (reached : Reached Percolator.Core.program dep c) (is : DexOf c dep.progId dex)
    (own : OnlyItSigns dep (dexAt c dex).vaultPda) :
    VaultUsable c dex ∧ ∀ ks : List Pubkey, ks.Nodup →
      owedByAll c dep.progId dex ks ≤ tokens c (dexAt c dex).vaultPda :=
  (stays dep c dex reached is).2 own

/-- `compiled_trace_vault_no_delegate`: after any history the vault owns itself and nobody has an allowance. -/
theorem vault_no_delegate (stays : StaysSane) {dep : Deployment} {c : Chain} {dex : Pubkey}
    (reached : Reached Percolator.Core.program dep c) (is : DexOf c dep.progId dex)
    (own : OnlyItSigns dep (dexAt c dex).vaultPda) :
    (c.acctOrEmpty (dexAt c dex).vaultPda).splOwner = (dexAt c dex).vaultPda ∧
    (c.acctOrEmpty (dexAt c dex).vaultPda).splDelegateOpt = 0 :=
  let usable := (solvent stays reached is own).1
  ⟨usable.2.2.1, usable.2.2.2.1⟩

/-- Portfolio sums are exact, and a flat or empty place holds no margin (`core_compiled_trace_pfl_margin_exact`). -/
theorem margin_exact (stays : StaysSane) {dep : Deployment} {c : Chain} {dex p : Pubkey}
    (reached : Reached Percolator.Core.program dep c) (is : DexOf c dep.progId dex)
    (mine : PortfolioOf c dep.progId dex p) : SumsExact (c.acctOrEmpty p).data :=
  ((stays dep c dex reached is).1.2.1 p mine).1

/-- `MktGlobalInv`: the limit is at most 100%, pool and lent insurance are never both there, a limit of 0 lends nothing,
a resolved market pays at most 100%. (The two cut factors of the old text are no longer stored; `ShareKept` in `Limits`
is about their quotient.) And a resolved market has lent nothing (row 16). -/
theorem market_books (stays : StaysSane) {dep : Deployment} {c : Chain} {dex k : Pubkey}
    (reached : Reached Percolator.Core.program dep c) (is : DexOf c dep.progId dex)
    (market : MarketOf c dep.progId dex k) :
    let m := marketAt c k
    m.maxFrontBps.toNat ≤ BPS_DEN.toNat ∧ (m.realizedPool = 0 ∨ m.insFronted = 0) ∧
    (m.maxFrontBps = 0 → m.insFronted = 0) ∧ m.resolvedNum ≤ m.resolvedDen ∧
    (m.status = STATUS_RESOLVED → m.insFronted = 0) := by
  have all := (stays dep c dex reached is).1.2.2.1 k market
  unfold Limits Lending at all
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, front, -, -, -, -, -, -, resolved, -, -, -, pool, zero, most⟩ := all
  exact ⟨front, pool, zero, most, resolved⟩

/-! ### Money that nobody's record claims stays unclaimed (`typedChainTrace_bounty_not_claimable`) -/

theorem owedBy_same {c c' : Chain} {k : Pubkey} (same : c'.acctOrEmpty k = c.acctOrEmpty k) (pid dex : Pubkey) :
    owedBy c' pid dex k = owedBy c pid dex k := by
  have market : MarketOf c' pid dex k ↔ MarketOf c pid dex k := by
    unfold MarketOf marketAt
    rw [same]
  have portfolio : PortfolioOf c' pid dex k ↔ PortfolioOf c pid dex k := by
    unfold PortfolioOf portfolioAt
    rw [same]
  have m : marketAt c' k = marketAt c k := by
    unfold marketAt
    rw [same]
  have p : portfolioAt c' k = portfolioAt c k := by
    unfold portfolioAt
    rw [same]
  unfold owedBy
  simp only [market, portfolio, m, p]

theorem owedByAll_cons (c : Chain) (pid dex k : Pubkey) (ks : List Pubkey) :
    owedByAll c pid dex (k :: ks) = owedBy c pid dex k + owedByAll c pid dex ks := List.sum_cons

theorem owed_perm {c : Chain} {pid dex : Pubkey} {xs ys : List Pubkey} (same : xs.Perm ys) :
    owedByAll c pid dex xs = owedByAll c pid dex ys := (same.map _).sum_nat

theorem owed_append (c : Chain) (pid dex : Pubkey) (xs ys : List Pubkey) :
    owedByAll c pid dex (xs ++ ys) = owedByAll c pid dex xs + owedByAll c pid dex ys := by
  unfold owedByAll; rw [List.map_append, List.sum_append]

theorem owed_mono {c c' : Chain} {pid dex : Pubkey} {xs : List Pubkey}
    (each : ∀ k ∈ xs, owedBy c' pid dex k ≤ owedBy c pid dex k) :
    owedByAll c' pid dex xs ≤ owedByAll c pid dex xs := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons x rest ih =>
    rw [owedByAll_cons, owedByAll_cons]
    exact Nat.add_le_add (each x List.mem_cons_self) (ih fun k h => each k (List.mem_cons_of_mem _ h))

theorem split_perm {ks mine : List Pubkey} (once : ks.Nodup) (onceMine : mine.Nodup) (sub : mine ⊆ ks) :
    ks.Perm (mine ++ ks.filter (· ∉ mine)) := by
  refine (List.perm_ext_iff_of_nodup once ?_).mpr fun k => ?_
  · refine List.nodup_append.mpr ⟨onceMine, once.filter _, fun a ha b hb same => ?_⟩
    have := (List.mem_filter.mp hb).2
    exact absurd (same ▸ ha) (by simpa using this)
  · simp only [List.mem_append, List.mem_filter, decide_eq_true_eq]
    constructor
    · intro h
      by_cases inside : k ∈ mine
      · exact .inl inside
      · exact .inr ⟨h, inside⟩
    · exact fun h => h.elim (fun h => sub h) (·.1)

/-- One step, for every list of accounts that contains those the step is about. -/
theorem surplus_step (follow : RecordsFollowTheVault) {dep : Deployment} {dex : Pubkey} {c c' : Chain} {e : TxEntry}
    (next : Next dep dex c e c') (own : OnlyItSigns dep (vaultOf c dex)) :
    ∃ mine : List Pubkey, ∀ ks : List Pubkey, ks.Nodup → mine ⊆ ks →
      owedByAll c' dep.progId dex ks + tokens c (vaultOf c dex) ≤
        owedByAll c dep.progId dex ks + tokens c' (vaultOf c dex) := by
  obtain ⟨mine, once, sum, others⟩ := follow dep dex c c' e next own
  refine ⟨mine, fun ks onceKs sub => ?_⟩
  have perm := split_perm onceKs once sub
  rw [owed_perm perm, owed_perm (c := c) perm, owed_append, owed_append]
  have rest := owed_mono (c := c) (c' := c') (pid := dep.progId) (dex := dex) (xs := ks.filter (· ∉ mine))
    fun k h => others k (by simpa using (List.mem_filter.mp h).2)
  omega

/-- Over any history: tokens in the vault that no record claims (a donation, dust) never leave it and never become
somebody's claim. Said of every list of accounts that contains those the history was about. New premise: `OnlyItSigns`. -/
theorem surplus_stays (dexStays : ADexStays) (sane : StaysSane) (follow : RecordsFollowTheVault) {dep : Deployment}
    {dex : Pubkey} {c c' : Chain} (reached : Reached Percolator.Core.program dep c) (is : DexOf c dep.progId dex)
    (alive : (c.acctOrEmpty dex).lamports ≠ 0) (own : OnlyItSigns dep (vaultOf c dex)) (path : Between dep c c') :
    ∃ mine : List Pubkey, ∀ ks : List Pubkey, ks.Nodup → mine ⊆ ks →
      owedByAll c' dep.progId dex ks + tokens c (vaultOf c dex) ≤
        owedByAll c dep.progId dex ks + tokens c' (vaultOf c dex) := by
  have vault : ∀ x, DexKept c dep.progId dex x → vaultOf x dex = vaultOf c dex := by
    intro x kept
    unfold vaultOf
    rw [kept.2.2]
  refine (walk (Inv := fun x => DexKept c dep.progId dex x ∧ ∃ mine : List Pubkey, ∀ ks : List Pubkey, ks.Nodup →
      mine ⊆ ks → owedByAll x dep.progId dex ks + tokens c (vaultOf c dex) ≤
        owedByAll c dep.progId dex ks + tokens x (vaultOf c dex)) path reached
      ⟨⟨is, alive, rfl⟩, [], fun _ _ _ => Nat.le_refl _⟩ ?_ ?_ ?_).2
  · intro a e b before reachedA step ⟨kept, mine, sum⟩
    refine ⟨dex_stays dexStays reached is alive (before.trans ⟨_, .entry step (.nil _)⟩), ?_⟩
    obtain ⟨more, one⟩ := surplus_step follow ⟨reachedA, kept.1, step⟩ (vault a kept ▸ own)
    refine ⟨mine ++ more, fun ks once sub => ?_⟩
    have x := sum ks once fun _ h => sub (List.mem_append_left _ h)
    have y := one ks once fun _ h => sub (List.mem_append_right _ h)
    rw [vault a kept] at y
    omega
  · intro a reachedA reachedB ⟨kept, mine, sum⟩
    have keptB : DexKept c dep.progId dex (reapZeroLamportAccounts a) := by
      obtain ⟨isA, aliveA, same⟩ := kept
      unfold DexKept DexOf dexNow at *
      rw [reap_same aliveA]
      exact ⟨isA, aliveA, same⟩
    refine ⟨keptB, mine, fun ks once sub => ?_⟩
    have usable := ((sane dep _ dex reachedB keptB.1).2 (by
      change OnlyItSigns dep (vaultOf (reapZeroLamportAccounts a) dex)
      rw [vault _ keptB]; exact own)).1.1
    change ((reapZeroLamportAccounts a).acctOrEmpty (vaultOf (reapZeroLamportAccounts a) dex)).isInitSplTokenV1
      at usable
    rw [vault _ keptB] at usable
    have sameVault : (reapZeroLamportAccounts a).acctOrEmpty (vaultOf c dex) = a.acctOrEmpty (vaultOf c dex) :=
      (reap_either a _).resolve_right fun gone => by
        have := usable.2.1
        omega
    have saneA := (sane dep a dex reachedA kept.1).1
    have records : owedByAll (reapZeroLamportAccounts a) dep.progId dex ks ≤ owedByAll a dep.progId dex ks := by
      refine owed_mono fun k _ => ?_
      rcases reap_either a k with same | gone
      · exact Nat.le_of_eq (owedBy_same same _ _)
      · have no : ∀ {n : Nat}, n ≠ 0 → ((reapZeroLamportAccounts a).acctOrEmpty k).data.size ≠ n := by
          intro n h; omega
        have : owedBy (reapZeroLamportAccounts a) dep.progId dex k = 0 := by
          unfold owedBy
          rw [ite_eq_right fun is => no (by decide) is.2.1, ite_eq_right fun is => no (by decide) is.2.1]
        omega
    have := sum ks once sub
    unfold tokens at *
    rw [sameVault]
    omega
  · intro a b slot accts ⟨kept, mine, sum⟩
    refine ⟨?_, mine, fun ks once sub => ?_⟩
    · unfold DexKept DexOf dexNow at *
      rw [time_same accts]
      exact kept
    · have := sum ks once sub
      have same : owedByAll b dep.progId dex ks = owedByAll a dep.progId dex ks := by
        unfold owedByAll
        rw [List.map_congr_left fun k _ => owedBy_same (time_same accts k) _ _]
      unfold tokens at *
      rw [same, time_same accts]
      exact this

/-- Tokens leave the vault only when somebody signs for them (`typedChainTrace_no_unauthorized_outflow`). Which
operations pay is not said here: `Outflow.lean` has the list from the page of each operation. -/
theorem no_unauthorized_outflow (falls : VaultFallsOnlyForSigners) {dep : Deployment} {dex : Pubkey} {c c' : Chain}
    {e : TxEntry} (next : Next dep dex c e c') (own : OnlyItSigns dep (vaultOf c dex))
    (nobody : ∀ metas sg data calls, e = .ours metas sg data calls → ∀ k, signedAway c c' dep.progId dex sg k = 0) :
    tokens c (vaultOf c dex) ≤ tokens c' (vaultOf c dex) := by
  refine Nat.le_of_not_lt fun fall => ?_
  obtain ⟨metas, sg, data, calls, is, bound⟩ := falls dep dex c c' e next own fall
  have zero : ((metas.map (·.key)).eraseDups.map (signedAway c c' dep.progId dex sg)).sum = 0 :=
    List.sum_eq_zero_iff_forall_eq_nat.mpr fun x h => by
      obtain ⟨k, -, rfl⟩ := List.mem_map.mp h
      exact nobody metas sg data calls is k
  omega

/-! ### A market keeps its rules and keys until it has ended (`AuthFrozen` for markets, `reaped_trace_safety`) -/

theorem counters_trans {a b c : Rec.Market} (x : OnlyMarketCounters a b) (y : OnlyMarketCounters b c) :
    OnlyMarketCounters a c := by
  unfold OnlyMarketCounters at *
  rw [y, x]

def MarketKept (c : Chain) (pid dex k : Pubkey) (x : Chain) : Prop :=
  MarketOf x pid dex k ∧ OnlyMarketCounters (marketNow c k) (marketNow x k) ∧
    (marketNow c k).status ≤ (marketNow x k).status

/-- After any history the market is still there with all its rules, keys and its number, and its status did not go back;
or at some moment before, it had ended: resolved, no position, nothing in any pot. -/
theorem market_stays (dexStays : ADexStays) (sane : StaysSane) (stays : AMarketStaysUntilItHasEnded) {dep : Deployment}
    {dex k : Pubkey} {c c' : Chain} (reached : Reached Percolator.Core.program dep c) (is : DexOf c dep.progId dex)
    (alive : (c.acctOrEmpty dex).lamports ≠ 0) (market : MarketOf c dep.progId dex k) (path : Between dep c c') :
    MarketKept c dep.progId dex k c' ∨
    ∃ x, Between dep c x ∧ Between dep x c' ∧ MarketKept c dep.progId dex k x ∧ Ended (marketNow x k) := by
  have all := walk (Inv := fun x => DexKept c dep.progId dex x ∧ (MarketKept c dep.progId dex k x ∨
      ∃ y, Between dep c y ∧ Between dep y x ∧ MarketKept c dep.progId dex k y ∧ Ended (marketNow y k))) path reached
    ⟨⟨is, alive, rfl⟩, .inl ⟨market, rfl, UInt8.le_refl _⟩⟩ ?_ ?_ ?_
  · exact all.2
  · intro a e b before reachedA step ⟨kept, now⟩
    refine ⟨dex_stays dexStays reached is alive (before.trans ⟨_, .entry step (.nil _)⟩), ?_⟩
    rcases now with ⟨isA, rules, status⟩ | gone
    · rcases stays dep dex k a b e ⟨reachedA, kept.1, step⟩ isA with ⟨isB, more, up⟩ | ⟨ended, -⟩
      · exact .inl ⟨isB, counters_trans rules more, UInt8.le_trans status up.1⟩
      · exact .inr ⟨a, before, ⟨_, .entry step (.nil _)⟩, ⟨isA, rules, status⟩, ended⟩
    · obtain ⟨y, first, then_, rest⟩ := gone
      exact .inr ⟨y, first, then_.trans ⟨_, .entry step (.nil _)⟩, rest⟩
  · intro a reachedA _ ⟨kept, now⟩
    have funded := (sane dep a dex reachedA kept.1).1.2.2.2 k
    refine ⟨?_, now.imp (fun ⟨isA, rules, status⟩ => ?_) fun ⟨y, first, then_, rest⟩ =>
      ⟨y, first, then_.trans ⟨_, .reap (.nil _)⟩, rest⟩⟩
    · unfold DexKept DexOf dexNow at *
      rw [reap_same kept.2.1]
      exact kept
    · unfold MarketKept MarketOf marketNow marketAt at *
      rw [reap_same (funded (.inr (.inl isA)))]
      exact ⟨isA, rules, status⟩
  · intro a b slot accts ⟨kept, now⟩
    refine ⟨?_, now.imp (fun h => ?_) fun ⟨y, first, then_, rest⟩ =>
      ⟨y, first, then_.trans ⟨_, .time slot accts (.nil _)⟩, rest⟩⟩
    · unfold DexKept DexOf dexNow at *
      rw [time_same accts]
      exact kept
    · unfold MarketKept MarketOf marketNow marketAt at *
      rw [time_same accts]
      exact h

/-- The old list of frozen fields: four keys, the number and ten rules. -/
theorem market_frozen {a b : Rec.Market} (kept : OnlyMarketCounters a b) :
    (b.dex, b.oracleAuth, b.insuranceAuth, b.bufferAuth, b.rewardRecipient, b.marketId) =
      (a.dex, a.oracleAuth, a.insuranceAuth, a.bufferAuth, a.rewardRecipient, a.marketId) ∧
    (b.imBps, b.mmBps, b.liqFeeBps, b.tradeFeeBps, b.maxMoveBps, b.maxOi, b.minMm, b.fundingCfg, b.maxStaleness,
        b.maxFrontBps) =
      (a.imBps, a.mmBps, a.liqFeeBps, a.tradeFeeBps, a.maxMoveBps, a.maxOi, a.minMm, a.fundingCfg, a.maxStaleness,
        a.maxFrontBps) := by
  unfold OnlyMarketCounters at kept
  rw [kept]
  exact ⟨rfl, rfl⟩

/-! ### Insurance and buffer in one step (`MktInsStepLaw`, `MktBufStepLaw`) -/

/-- The insurance half without the insurance key's signature, clause by clause. A market without a key is included,
except in the last clause (an insurance that is nobody's goes to the rewards after the last claim):
resolved means nothing lent; before that lying and lent insurance do not fall, and either nothing new is lent and what
lies there does not fall, or the lent part is within the limit; with the resolving the lying insurance does not fall.
Two differences to the old law. (1) NOT here: "a resolved market stays resolved": `Never` 2d says only that the status
does not fall. (2) When it lends, the old law says lying and lent insurance stay EQUAL; here they do not fall. -/
theorem insurance_law (sane : StaysSane) (falls : InsuranceFallsOnlyByItsKey) (lends : LendsOnlyUpToTheLimit)
    (stays : ADexStays) (rules : AMarketStaysUntilItHasEnded) {dep : Deployment} {dex k : Pubkey} {c c' : Chain}
    {metas : List TxAccMeta} {sg : List Pubkey} {data : ByteArray} {calls : List CpiCall}
    (next : Next dep dex c (.ours metas sg data calls) c')
    (was : MarketOf c dep.progId dex k) (is : MarketOf c' dep.progId dex k)
    (unsigned : (marketAt c k).insuranceAuth ≠ Pubkey.zero → (marketAt c k).insuranceAuth ∉ sg) :
    let m := marketAt c k; let m' := marketAt c' k
    (m'.status = STATUS_RESOLVED → m'.insFronted = 0) ∧
    (m'.status ≠ STATUS_RESOLVED → m.insurance.toNat + m.insFronted.toNat ≤ m'.insurance.toNat + m'.insFronted.toNat ∧
      ((m.insurance.toNat ≤ m'.insurance.toNat ∧ m'.insFronted.toNat ≤ m.insFronted.toNat) ∨
        m'.insFronted.toNat * BPS_DEN.toNat ≤ (m'.insurance.toNat + m'.insFronted.toNat) * m.maxFrontBps.toNat)) ∧
    (m'.status = STATUS_RESOLVED → m.insuranceAuth ≠ Pubkey.zero → m.insurance.toNat ≤ m'.insurance.toNat) := by
  obtain ⟨reached, isDex, step⟩ := next
  have reached' := reached_next reached ⟨_, .entry step (.nil _)⟩
  have isDex' := (stays dep dex c c' _ ⟨reached, isDex, step⟩).1
  have books := market_books sane reached isDex was
  have books' := market_books sane reached' isDex' is
  have money := falls dep dex k c c' metas sg
    ⟨reached.1, (sane dep c dex reached isDex).1, data, calls, step⟩ was unsigned
  have cap : (marketNow c' k).maxFrontBps = (marketNow c k).maxFrontBps := by
    rcases rules dep dex k c c' _ ⟨reached, isDex, step⟩ was with ⟨-, kept, -⟩ | ⟨-, gone⟩
    · exact congrArg (·.2.2.2.2.2.2.2.2.2) (market_frozen kept).2
    · exact absurd (gone.symm.trans is.2.1) (by decide)
  refine ⟨books'.2.2.2.2, fun open_ => ?_, fun resolved => money.2 resolved⟩
  · have sum := money.1 open_
    unfold insurers at sum
    refine ⟨sum, ?_⟩
    by_cases more : (marketNow c k).insFronted.toNat < (marketNow c' k).insFronted.toNat
    · refine .inr ?_
      have bound := lends dep dex k c c' _ ⟨reached, isDex, step⟩ was is more
      dsimp only at bound
      rw [cap] at bound
      have := (Nat.le_div_iff_mul_le (by decide : 0 < BPS_DEN.toNat)).mp bound
      exact Nat.le_trans this (Nat.mul_le_mul_right _ (Nat.min_le_left _ _))
    · refine .inl ?_
      change ¬ (marketAt c k).insFronted.toNat < (marketAt c' k).insFronted.toNat at more
      omega

/-- A resolved market stays resolved (`Never` 2d: a status only rises, and never past resolved). -/
theorem resolved_stays (rules : AMarketStaysUntilItHasEnded) {dep : Deployment} {dex k : Pubkey} {c c' : Chain}
    {e : TxEntry} (next : Next dep dex c e c') (was : MarketOf c dep.progId dex k) (is : MarketOf c' dep.progId dex k)
    (resolved : (marketNow c k).status = STATUS_RESOLVED) :
    (marketNow c' k).status = STATUS_RESOLVED := by
  rcases rules dep dex k c c' e next was with ⟨-, -, up, most⟩ | ⟨-, gone⟩
  · exact UInt8.le_antisymm most (resolved ▸ up)
  · exact absurd (gone.symm.trans is.2.1) (by decide)

/-- The arithmetic of `typedKDrift_noSatLoss`. That a loss fits over a history says `Headline.SettledInTimeLosesInFull`,
for 1229 price updates between two settlings and without an assumption about the operations. -/
theorem loss_fits (l : Rec.Leg) (now : UInt64) (units : l.rawBasis.toNat ≤ MAX_OI.toNat)
    (fell : l.entryK.toNat - now.toNat ≤ MAX_PRICE.toNat * K_SCALE.toNat) :
    l.rawBasis.toNat * (l.entryK.toNat - now.toNat) / (POS_SCALE.toNat * K_SCALE.toNat) ≤ Impl.Settle.most.toNat := by
  refine Nat.div_le_of_le_mul (Nat.le_trans (Nat.mul_le_mul units fell) ?_)
  decide

/-! ### Dropped

`dust_leg_keeps_exposure_and_deletion_inflates`: a position worth less than one contract may be cleared by anybody, also
in an active market. The user accepted that on 2026-12-23. The ClearPosition page says what the others get by it. -/

/-! ### The table (`dispatch_invalid_opcodes_err`, `entrypoint_empty_ix_err`, `core_outflow_ops_exhaustive` 2b) -/

/-- A call without data, or with a first byte outside of the list, does not succeed. (The old sentence also named the
error code.) -/
theorem refused (listed : Program.OnlyListed) (c c' : Chain) (ms : List TxAccMeta) (sg : List Pubkey) (ix : ByteArray)
    (pid : Pubkey) (bounds : AgaveTxBounds c ms sg ix)
    (bad : ix.size = 0 ∨ byteArrayRead ix 0 ∉ Program.opcodes) : ¬ Ran program c ms sg ix pid c' := by
  intro ran
  obtain ⟨some, inside⟩ := listed c c' ms sg ix pid bounds ran
  rcases bad with empty | out
  · omega
  · exact out inside

#print axioms dex_keys_frozen
#print axioms surplus_stays
#print axioms market_stays
#print axioms insurance_law
#print axioms resolved_stays
#print axioms loss_fits
#print axioms refused
end OldFromNewHistories

/-! Nothing assumed: the pages' sentences about histories, applied to their proofs. -/
def OldFromNewHistories.dex_stays_proved :=
  @OldFromNewHistories.dex_stays Percolator.Core.Proofs.Never.rulesStay.2.1
#print axioms OldFromNewHistories.dex_stays_proved
def OldFromNewHistories.dex_keys_frozen_proved :=
  @OldFromNewHistories.dex_keys_frozen Percolator.Core.Proofs.Never.rulesStay.2.1
#print axioms OldFromNewHistories.dex_keys_frozen_proved
def OldFromNewHistories.solvent_proved :=
  @OldFromNewHistories.solvent Percolator.Core.Proofs.Never.staysSane
#print axioms OldFromNewHistories.solvent_proved
def OldFromNewHistories.vault_no_delegate_proved :=
  @OldFromNewHistories.vault_no_delegate Percolator.Core.Proofs.Never.staysSane
#print axioms OldFromNewHistories.vault_no_delegate_proved
def OldFromNewHistories.margin_exact_proved :=
  @OldFromNewHistories.margin_exact Percolator.Core.Proofs.Never.staysSane
#print axioms OldFromNewHistories.margin_exact_proved
def OldFromNewHistories.market_books_proved :=
  @OldFromNewHistories.market_books Percolator.Core.Proofs.Never.staysSane
#print axioms OldFromNewHistories.market_books_proved
def OldFromNewHistories.surplus_stays_proved :=
  @OldFromNewHistories.surplus_stays Percolator.Core.Proofs.Never.rulesStay.2.1 Percolator.Core.Proofs.Never.staysSane Percolator.Core.Proofs.Never.recordsFollowTheVault
#print axioms OldFromNewHistories.surplus_stays_proved
def OldFromNewHistories.market_stays_proved :=
  @OldFromNewHistories.market_stays Percolator.Core.Proofs.Never.rulesStay.2.1 Percolator.Core.Proofs.Never.staysSane Percolator.Core.Proofs.MarketEach.aMarketStaysUntilItHasEnded
#print axioms OldFromNewHistories.market_stays_proved
def OldFromNewHistories.resolved_stays_proved :=
  @OldFromNewHistories.resolved_stays Percolator.Core.Proofs.MarketEach.aMarketStaysUntilItHasEnded
#print axioms OldFromNewHistories.resolved_stays_proved
def OldFromNewHistories.insurance_law_proved :=
  @OldFromNewHistories.insurance_law Percolator.Core.Proofs.Never.staysSane Percolator.Core.Proofs.Insurers.insuranceFallsOnlyByItsKey_holds
    Percolator.Core.Proofs.Lend.lendsOnlyUpToTheLimit Percolator.Core.Proofs.Never.rulesStay.2.1
    Percolator.Core.Proofs.MarketEach.aMarketStaysUntilItHasEnded
#print axioms OldFromNewHistories.insurance_law_proved

/-! The old global invariant (`TypedWorld.Inv` = `CustodyInv`, TypedChainComposition) in the new words, field by field,
from the closed pages. The first part is w143's `Histories.lean`, copied.

Old theorems:
- core_compiled_trace_preserves_globalInv: keeps_along_every_history
- compiled_trace_backs_five_buckets: vault_covers_five_kinds

Old field -> new sentence:
- `db.accts dexKey = some dA`, `IsDexAcct` -> `DexOf` (it stays: Never 2b)
- `vaultPda = vaultKey` -> the vault is `(dexAt c dex).vaultPda`; it and `quoteMint` never change (Never 2b)
- the vault is a token account of the DEX's mint, owns itself, no delegate, no close authority -> Headline 0,
  `VaultUsable` (also: not native)
- `vaultBalance <= splAmount` -> Headline 0, `VaultCovers`: the records themselves are covered, all five kinds
- `MktGlobalInv`: fee limit, pool or lent insurance, ratio at most 100% -> Headline 0, `Sane` (`Limits`, `Lending`)
- `MktGlobalInv`: `adlLong, adlShort <= ADL_ONE` -> Headline 0, `Sane` (`Limits`): `oi <= rawBasis` on each side (the
  factor was `oi / rawBasis`, capped at one; it is not stored any more)
- `PflMmExact`, `PflMarginExact`, `PflFlatZero` -> Headline 0, `Sane` (`SumsExact`)
- `Frozen`: keys and rules of a market -> Never 2d over histories

Weaker, or gone:
open DexBucketsConserved: `totalCapital + totalInsurance + totalResidual + totalRewards + totalBuffer = vaultBalance`
  (the DEX stores no totals and no vaultBalance any more; no new sentence says an equality, only records <= tokens,
  and Never 5 says records change at most by the tokens that moved). Accepted: the user was told
  that the DEX stores no totals and did not object (team-lead)
open AuthFrozen: a retired market account stays retired (a closed market is emptied; Never 2a and 2c say that a market
  keeps its number and rules while it lasts, and that a later market at that address has a new number). Accepted:
  closing an empty market is the user's decision (point 4, Core Op 26; team-lead)
weaker: the old theorem started from ANY database satisfying `Inv`; the new sentences are about histories that start
with no account of the program. The vault clauses assume `OnlyItSigns` (the old `TypedWorld` fields). -/

namespace OldInvariant
open LeanSVM LeanSVM.Verify Percolator Percolator.Core
open Percolator.Core.Audit Percolator.Core.Audit.Positions Percolator.Core.Audit.Headline Percolator.Core.Audit.Never
open OldFromNewHistories

/-- The old invariant in the new words. -/
structure NewInv (dep : Deployment) (c : Chain) (dex : Pubkey) : Prop where
  isDex : DexOf c dep.progId dex
  funded : (c.acctOrEmpty dex).lamports ≠ 0
  vault : OnlyItSigns dep (dexAt c dex).vaultPda →
    VaultUsable c dex ∧ VaultCovers c dep.progId dex (dexAt c dex).vaultPda
  markets : ∀ k, MarketOf c dep.progId dex k → let m := marketAt c k
    m.maxFrontBps.toNat ≤ BPS_DEN.toNat ∧ (m.realizedPool = 0 ∨ m.insFronted = 0) ∧
    (m.maxFrontBps = 0 → m.insFronted = 0) ∧ m.resolvedNum ≤ m.resolvedDen ∧
    (m.status = STATUS_RESOLVED → m.insFronted = 0) ∧ m.oiLong ≤ m.rawBasisLong ∧ m.oiShort ≤ m.rawBasisShort
  portfolios : ∀ p, PortfolioOf c dep.progId dex p → SumsExact (c.acctOrEmpty p).data
  counts : Exact.ExactCounts c dep.progId dex

theorem holds {dep : Deployment} {c : Chain} {dex : Pubkey} (reached : Reached Percolator.Core.program dep c)
    (is : DexOf c dep.progId dex) : NewInv dep c dex := by
  have stays := Percolator.Core.Proofs.Never.staysSane
  have all := stays dep c dex reached is
  refine ⟨is, all.1.2.2.2 dex (.inl ⟨rfl, is⟩), all.2, fun k market => ?_,
    fun p mine => margin_exact stays reached is mine, Percolator.Core.Proofs.Never.countsAreExact dep c dex reached⟩
  have limits := all.1.2.2.1 k market
  unfold Limits at limits
  obtain ⟨-, -, -, long, short, -⟩ := limits
  obtain ⟨front, pool, zero, most, resolved⟩ := market_books stays reached is market
  exact ⟨front, pool, zero, most, resolved, long, short⟩

/-- `core_compiled_trace_preserves_globalInv`: whatever happens after `c`, the invariant holds at the end, the DEX
keeps its vault and mint, and each of its markets keeps its rules and keys until it has ended. -/
theorem keeps_along_every_history {dep : Deployment} {dex : Pubkey} {c c' : Chain}
    (reached : Reached Percolator.Core.program dep c) (start : DexOf c dep.progId dex) (path : Between dep c c') :
    NewInv dep c' dex ∧ (dexAt c' dex).vaultPda = (dexAt c dex).vaultPda ∧
    (dexAt c' dex).quoteMint = (dexAt c dex).quoteMint ∧
    ∀ k, MarketOf c dep.progId dex k → MarketKept c dep.progId dex k c' ∨
      ∃ x, Between dep c x ∧ Between dep x c' ∧ MarketKept c dep.progId dex k x ∧ Ended (marketNow x k) := by
  have alive := (holds reached start).funded
  have dexStays := Percolator.Core.Proofs.Never.rulesStay.2.1
  have kept := dex_stays dexStays reached start alive path
  have same : dexAt c' dex = { dexAt c dex with nextMarketId := (dexAt c' dex).nextMarketId } := kept.2.2
  refine ⟨holds (reached_next reached path) kept.1, ?_, ?_, fun k market => ?_⟩
  · rw [same]
  · rw [same]
  · exact market_stays dexStays Percolator.Core.Proofs.Never.staysSane
      Percolator.Core.Proofs.MarketEach.aMarketStaysUntilItHasEnded reached start alive market path

/-- `compiled_trace_backs_five_buckets`: the vault holds at least what the records of the DEX hold: capital (with the
locked part), insurance, the pool, rewards and buffer. -/
theorem vault_covers_five_kinds {dep : Deployment} {dex : Pubkey} {c : Chain}
    (reached : Reached Percolator.Core.program dep c) (is : DexOf c dep.progId dex)
    (own : OnlyItSigns dep (dexAt c dex).vaultPda) (ks : List Pubkey) (once : ks.Nodup) :
    owedByAll c dep.progId dex ks ≤ tokens c (dexAt c dex).vaultPda :=
  ((holds reached is).vault own).2 ks once

#print axioms keeps_along_every_history
#print axioms vault_covers_five_kinds
end OldInvariant
