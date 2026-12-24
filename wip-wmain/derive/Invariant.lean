import Histories
import Percolator.Core.Proofs.HistoryOps
import Percolator.Core.Proofs.RowTables

/-! The old global invariant (`TypedWorld.Inv` = `CustodyInv`, TypedChainComposition) in the new words, field by field,
from the closed pages. Needs w143's `wip-w143/derive/Histories.lean` (origin/w143-derive at 0d30e734) compiled as
module `Histories`:
`lean -o DIR/Histories.olean Histories.lean`, then this file with DIR on `LEAN_PATH` (both after
`lake build Percolator.Core.Proofs.HistoryOps Percolator.Core.Proofs.RowTables`).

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
set_option autoImplicit false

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
