import LeanSVM.Verify.PromiseHandler
import Percolator.Core.Audit.Headline
import Percolator.Core.Audit.Resolve

/-! Old history laws about the buffer and the insurance (`PromiseCoreMktInsLaw`:
`core_dispatch_nonbankrupt_preserves_buffer_21`, the insurance part of `mktInsStepLaw`) and the solvency sentences, from
`Headline` 0, 4a, 4e. Checked on `core-landing` 592cc254. New premise of the solvency sentence: `OnlyItSigns`. -/
set_option autoImplicit false

namespace OldFromNewHistory
open LeanSVM LeanSVM.Verify Percolator Percolator.Core
open Percolator.Core.Audit Percolator.Core.Audit.Positions Percolator.Core.Audit.Headline

/-- Old solvency (`typedChainTrace_vault_never_insolvent`, `compiled_trace_abstract_solvency`): in every history, what
any set of accounts is owed is in the vault. -/
theorem solvent (stays : StaysSane) (dep : Deployment) (c : Chain) (dex : Pubkey)
    (history : Reached Percolator.Core.program dep c) (isDex : DexOf c dep.progId dex)
    (own : OnlyItSigns dep (dexAt c dex).vaultPda) (ks : List Pubkey)
    (once : ks.Nodup) : owedByAll c dep.progId dex ks ≤ tokens c (dexAt c dex).vaultPda :=
  ((stays dep c dex history isDex).2 own).2 ks once

theorem sum_zero (xs : List TxAccMeta) (f : TxAccMeta → Nat) (all : ∀ x ∈ xs, f x = 0) : (xs.map f).sum = 0 := by
  induction xs with
  | nil => rfl
  | cons x rest ih =>
    rw [List.map_cons, List.sum_cons, all x List.mem_cons_self, ih fun y h => all y (List.mem_cons_of_mem _ h)]

/-- Old buffer law: without the buffer key and without bad debt in the call, the buffer does not fall. New premises:
distinct accounts, and the market does not end resolved (for that see `resolve_keeps_keyed_buffer`). -/
theorem buffer_stays (pays : BufferPaysOnlyPriceRisk) (dep : Deployment) (dex k : Pubkey) (c c' : Chain)
    (metas : List TxAccMeta) (sg : List Pubkey) (call : Call dep dex c metas sg c')
    (market : MarketOf c dep.progId dex k) (unsigned : (marketAt c k).bufferAuth ∉ sg)
    (distinct : (metas.map (·.key)).Nodup) (open_ : (marketAt c' k).status ≠ STATUS_RESOLVED)
    (noBadDebt : ∀ m ∈ metas, PortfolioOf c dep.progId dex m.key → shortIn c k m.key = 0) :
    (marketAt c k).buffer.toNat ≤ (marketAt c' k).buffer.toNat := by
  have bound := pays dep dex k c c' metas sg call market unsigned distinct open_
  have zero : (metas.map fun m => if PortfolioOf c dep.progId dex m.key then shortIn c k m.key else 0).sum = 0 := by
    refine sum_zero _ _ fun m hm => ?_
    split
    · rename_i h; exact noBadDebt m hm h
    · rfl
  omega

/-- The rest of the old law: resolving keeps a buffer that has a key. -/
theorem resolve_keeps_keyed_buffer (m : Rec.Market) (keyed : m.bufferAuth ≠ Pubkey.zero) :
    (Resolve.handOn m).buffer = m.buffer := by
  have none : Resolve.looseBuffer m = 0 := by unfold Resolve.looseBuffer; exact ite_eq_right keyed
  unfold Resolve.handOn
  split <;> simp [none]

/-- Old insurance law, markets with an insurance key: without its signature, a call that does not resolve the market
does not lower lying and lent insurance together. -/
theorem insurance_stays (keeps : InsuranceFallsOnlyByItsKey) (dep : Deployment) (dex k : Pubkey) (c c' : Chain)
    (metas : List TxAccMeta) (sg : List Pubkey) (call : Call dep dex c metas sg c')
    (market : MarketOf c dep.progId dex k) (keyed : (marketAt c k).insuranceAuth ≠ Pubkey.zero)
    (unsigned : (marketAt c k).insuranceAuth ∉ sg) (open_ : (marketAt c' k).status ≠ STATUS_RESOLVED) :
    insurers (marketAt c k) ≤ insurers (marketAt c' k) :=
  (keeps dep dex k c c' metas sg call market keyed unsigned).1 fun h => absurd h open_

/-- The same for the two operations that end a market: a buffer that has a key stays to the last unit. `Headline` 4a does
not speak of a call after which the market is resolved, so this rests on the pages of Ops 16 and 17. -/
theorem op16_keeps_keyed_buffer (effect : Resolve.ResolveCall.Effect) (d : Resolve.ResolveCall) (ok : d.ok)
    (keyed : d.mkt.before.bufferAuth ≠ Pubkey.zero) : d.mkt.after.buffer = d.mkt.before.buffer := by
  rw [(effect d ok).1]
  unfold Resolve.settled
  split
  · exact resolve_keeps_keyed_buffer _ keyed
  · rfl

theorem op17_keeps_keyed_buffer (effect : Resolve.ClaimCall.Effect) (d : Resolve.ClaimCall) (ok : d.ok)
    (keyed : d.mkt.before.bufferAuth ≠ Pubkey.zero) : d.mkt.after.buffer = d.mkt.before.buffer := by
  rw [(effect d ok).2.1]
  unfold Resolve.settled
  split
  · exact resolve_keeps_keyed_buffer _ keyed
  · rfl

#print axioms solvent
#print axioms buffer_stays
#print axioms op16_keeps_keyed_buffer
#print axioms op17_keeps_keyed_buffer
end OldFromNewHistory
