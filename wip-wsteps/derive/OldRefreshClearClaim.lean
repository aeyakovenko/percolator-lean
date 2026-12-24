import Percolator.Core.Audit.Portfolio
import Percolator.Core.Audit.ClearPosition
import Percolator.Core.Audit.Resolve
import Percolator.Core.Audit.Never
import Percolator.Core.Proofs.PortfolioThen
import Percolator.Core.Proofs.HistoryOps

/-!
The old promises of `PromiseCoreWaveHandlersTrade` (refresh, clear a dead position, claim from a resolved market),
restated over the new calls and proved from the new promises alone.

The other theorems of that file are lemmas about the old records, the old serialized accounts and the steps of the old
handlers. They go with that code.

Changed or weaker than before:
- Refresh: a resolved market may be among the portfolio's markets; the old call refused it. Its record does not change.
  Accepted by the user, on condition of `refresh_resolved`.
- Clear and claim take no dex account. The market and the portfolio name the same dex.
- The counter `cumBadDebtPaid` is gone from the market record, with the equation about it in `BufRel.live`. Decided
  by the user: it is no longer stored.
- Known to the user: no exchange-wide totals are on chain; what counts is that the vault covers everything, which the
  money and headline pages say. The dex record has no bucket totals, so `DexBucketsRel` and `ClaimResolvedDexRel` have
  no restatement. The dex account does not change (`*_frame`); the money is `MoneyBooked` (`*_money`).
- The sentences assume `Sane` (claim: `Limits`), where the old ones assumed the invariant of the old records. Fine:
  every real state is one of a history.
- "A market stays a market, with its rules and keys" is `market_stays`: for a step of a history (`Never.Next`), not
  for any chain.

`refresh_resolved` is about the skipped market. It is not an old promise. It uses the program's proofs too
(`PortfolioThen.refresh_table`), because no sentence of the page speaks of `entryK` and the margins of a flat position.
That my free money does not change rests on a flat position having nothing locked. That is part of `Sane`, which every
chain that Core has reached has (`flat_unlocked`). `clear_auth` and `claim_auth` also give that the dex which a market
or portfolio names is a real one, on such a chain.

The sentences taken as hypotheses are proved in `Percolator/Core/Proofs` (`PortfolioRan`, `PortfolioMoney`,
`PortfolioThen`, `PortfolioSane`, `ClearPositionSane`, `ClearPositionFacts`, `Claim`, `ResolveStep`, `RowTables`).
-/
set_option autoImplicit false

namespace OldRefreshClearClaim
open LeanSVM LeanSVM.Verify Percolator Percolator.Core Percolator.Core.Audit Percolator.Core.Audit.Positions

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

/-- An account that a call did not change is the same afterwards. -/
theorem untouched {entry : Ptr → SolanaM Unit} {op : UInt8} {n : Nat} (d : Attempt entry op n) (ok : d.ok)
    {keys : List Pubkey} (only : d.OnlyChanges keys) {k : Pubkey} (no : k ∉ keys) :
    d.after.acctOrEmpty k = d.c.acctOrEmpty k := by
  rw [d.after_acct ok (.inr (only k no))]
  exact only k no

/-- Old `Frozen`, `NativeAccounting` and token balances: outside the listed accounts nothing changes; a listed one
keeps its owner, its SOL and its size. -/
def Frame (c c' : Chain) (keys : List Pubkey) : Prop := (∀ k, k ∉ keys → c'.acctOrEmpty k = c.acctOrEmpty k) ∧
  ∀ k ∈ keys, c'.acctOrEmpty k = { c.acctOrEmpty k with data := (c'.acctOrEmpty k).data } ∧
    (c'.acctOrEmpty k).data.size = (c.acctOrEmpty k).data.size

/-- Old `MktKept`, `canRetire` false: a market whose account keeps its size stays a market with its rules and keys. -/
theorem market_stays (stays : Never.AMarketStaysUntilItHasEnded) {dep : Deployment} {dex k : Pubkey} {c c' : Chain}
    {e : TxEntry} (next : Never.Next dep dex c e c') (market : MarketOf c dep.progId dex k)
    (size : (c'.acctOrEmpty k).data.size = (c.acctOrEmpty k).data.size) :
    MarketOf c' dep.progId dex k ∧ Never.OnlyMarketCounters (marketAt c k) (marketAt c' k) := by
  obtain ⟨there, only, -⟩ | ⟨-, gone⟩ := stays dep dex k c c' e next market
  · exact ⟨there, only⟩
  have full : Rec.Market.size.toNat ≠ 0 := by decide
  exact absurd (size.symm.trans gone) (market.2.1 ▸ full)

/-! ### What holds on every chain that Core has reached -/

/-- A flat position has nothing locked. No operation can leave such a lock: every DEX stays sane. -/
theorem flat_unlocked {dep : Deployment} {c : Chain} (reached : Reached Percolator.Core.program dep c)
    {dex k : Pubkey} (is : PortfolioOf c dep.progId dex k) : FlatUnlocked (c.acctOrEmpty k).data :=
  fun j small side =>
    let real := Percolator.Core.Proofs.Never.everyRecordNamesARealDex dep dex k c reached (.inr is)
    let sane := (Percolator.Core.Proofs.Never.staysSane dep c dex reached real).1
    ((sane.2.1 k is).1.2.2.2 j small (.inr side)).1

/-! ### Op 10: refresh (`refreshLeg_both`, `refreshLeg_auth_spec`) -/

section Refresh
open Percolator.Core.Audit.PortfolioText

structure RefreshPromises : Prop where
  whole : WholePortfolio
  healthy : BrokeIsRefused
  money : MarketMoney
  stays : PositionsStay
  only : OnlyTheseAccounts
  header : HeaderStays

variable (P : RefreshPromises) (r : PortfolioText.Call IxOp.refreshLeg) (h : r.Happened)
include P h

/-- A position of the portfolio is in a market of the dex, and has no side once its market is resolved. -/
theorem held {l : Rec.Leg} (mine : l ∈ r.mine) : MarketOf r.c r.pid r.dex.key l.market ∧
    (l.side ≠ SIDE_FLAT → (marketAt r.c l.market).status ≠ STATUS_RESOLVED) := by
  obtain ⟨-, portfolio, -⟩ := P.whole r (.inl rfl) h
  obtain ⟨-, -, -, all⟩ := h.2.2.1 _ portfolio
  obtain ⟨market, -, -, -, -, open_, -⟩ := all l mine
  exact ⟨market, open_⟩

/-- The money of one of my markets: what the old relations say, and nothing at all if it is resolved. -/
theorem refreshed {l : Rec.Leg} (mine : l ∈ r.mine) :
    let M := marketAt r.c l.market
    let M' := marketAt r.after l.market
    OnlyMoneyMoved M M' ∧ InsRel M M' ∧ BufRel M M' ∧ (M.status = STATUS_RESOLVED → M' = M) := by
  intro M M'
  have whole : ¬ r.Broke l := P.healthy r rfl h l mine
  have kept : OnlyMoneyMoved M M' := ((P.stays r (.inl rfl) h).1 l mine whole).1
  have none : r.missing l = 0 := Nat.eq_zero_of_not_pos whole
  have eqs := P.money r (.inl rfl) h l mine
  simp only [show r.m l = M from rfl, show marketAt r.after l.market = M' from rfl, none, Nat.zero_min,
    Nat.sub_zero, Nat.add_zero] at eqs
  obtain ⟨pool, ins, fronted, buffer, total⟩ := eqs
  have buffer : M'.buffer = M.buffer := UInt64.toNat_inj.mp buffer
  have status : M'.status = M.status := by rw [kept]
  have front : M'.maxFrontBps = M.maxFrontBps := by rw [kept]
  have key : M'.insuranceAuth = M.insuranceAuth := by rw [kept]
  have other : M'.bufferAuth = M.bufferAuth := by rw [kept]
  have still : M.status = STATUS_RESOLVED → r.paid l = 0 := fun resolved => by
    have no : ¬ M.status = STATUS_ACTIVE := by
      rw [resolved]
      decide
    simp only [PortfolioText.Call.paid, show r.m l = M from rfl, no, false_and, ↓reduceIte]
  have most' : 0 < r.paid l → r.paid l ≤ funds M := fun positive => by
    simp only [PortfolioText.Call.paid, show r.m l = M from rfl] at positive ⊢
    split
    · next can => omega
    · next cannot =>
      rw [ite_eq_right cannot] at positive
      omega
  have lending : M.status ≠ STATUS_RESOLVED →
      M'.insurance.toNat + M'.insFronted.toNat = M.insurance.toNat + M.insFronted.toNat ∧
      ((M.insurance.toNat ≤ M'.insurance.toNat ∧ M'.insFronted.toNat ≤ M.insFronted.toNat) ∨
        M'.insFronted.toNat * BPS_DEN.toNat ≤
          (M'.insurance.toNat + M'.insFronted.toNat) * M.maxFrontBps.toNat) := by
    intro _
    refine ⟨by omega, ?_⟩
    by_cases lent : r.paid l ≤ M.realizedPool.toNat + (r.loss l - min (r.loss l) M.insFronted.toNat)
    · exact .inl ⟨by omega, by omega⟩
    refine .inr ?_
    have within := most' (by omega)
    unfold funds at within
    have share : M'.insFronted.toNat ≤
        min (M.insurance.toNat + M.insFronted.toNat) most * M.maxFrontBps.toNat / BPS_DEN.toNat := by omega
    refine Nat.le_trans (Nat.mul_le_mul_right _ share) (Nat.le_trans (Nat.div_mul_le_self _ _) ?_)
    exact Nat.mul_le_mul_right _ (by omega)
  have same : M.status = STATUS_RESOLVED → M' = M := by
    intro resolved
    have flat : l.side = SIDE_FLAT := Decidable.byContradiction fun side =>
      (held P r h mine).2 side resolved
    have zero : r.result l = 0 := by simp only [PortfolioText.Call.result, resultOf, flat, ↓reduceIte]
    have paid := still resolved
    have loss : r.loss l = 0 := by
      unfold PortfolioText.Call.loss
      omega
    have gain : r.gain l = l.posPnl.toNat := by
      unfold PortfolioText.Call.gain
      omega
    have e1 : M'.realizedPool = M.realizedPool := UInt64.toNat_inj.mp (by omega)
    have e2 : M'.insurance = M.insurance := UInt64.toNat_inj.mp (by omega)
    have e3 : M'.insFronted = M.insFronted := UInt64.toNat_inj.mp (by omega)
    have e4 : M'.totalPosPnl = M.totalPosPnl := UInt64.toNat_inj.mp (by omega)
    rw [kept, e1, e2, e3, e4]
  refine ⟨kept, ⟨by rw [status], by rw [front, key], lending, fun resolved => ?_⟩, ?_, same⟩
  · rw [same resolved]
    exact ⟨id, fun _ => Nat.le_refl _⟩
  refine ⟨fun a => status.trans a, .inl status, other, fun _ => Nat.le_of_eq (congrArg UInt64.toNat buffer),
    fun now => .inl ⟨status, buffer, ?_⟩⟩
  rw [same (status.symm.trans now)]
  exact Nat.le_refl _

/-- Old `refreshLeg_both`, the market records: every account but the portfolio, read as a market. -/
theorem refresh_both {k : Pubkey} (no : k ≠ r.portfolio.key) :
    InsRel (marketAt r.c k) (marketAt r.after k) ∧ BufRel (marketAt r.c k) (marketAt r.after k) ∧
    OnlyMoneyMoved (marketAt r.c k) (marketAt r.after k) := by
  by_cases mine : k ∈ r.markets.map (·.key)
  · obtain ⟨-, -, same, -⟩ := P.whole r (.inl rfl) h
    obtain ⟨l, held, rfl⟩ := List.mem_map.mp (same.mem_iff.mp mine)
    exact ⟨(refreshed P r h held).2.1, (refreshed P r h held).2.2.1, (refreshed P r h held).1⟩
  have same : r.after.acctOrEmpty k = r.c.acctOrEmpty k :=
    untouched r h.1 (P.only r (.inl rfl) h.1).1 (List.not_mem_cons_of_ne_of_not_mem no mine)
  have market : marketAt r.after k = marketAt r.c k := by simp only [marketAt, same]
  rw [market]
  exact ⟨(both_of_eq rfl).1, (both_of_eq rfl).2, rfl⟩

/-- Old `refreshLeg_auth_spec`: the accounts are the dex, a portfolio of it and markets of it. A resolved market,
    which the old call refused, is not changed. -/
theorem refresh_auth : DexOf r.c r.pid r.dex.key ∧ PortfolioOf r.c r.pid r.dex.key r.portfolio.key ∧
    ∀ k ∈ r.markets.map (·.key), MarketOf r.c r.pid r.dex.key k ∧
      ((marketAt r.c k).status = STATUS_RESOLVED → marketAt r.after k = marketAt r.c k) := by
  obtain ⟨dex, portfolio, same, -⟩ := P.whole r (.inl rfl) h
  refine ⟨dex, portfolio, fun k passed => ?_⟩
  obtain ⟨l, mine, rfl⟩ := List.mem_map.mp (same.mem_iff.mp passed)
  exact ⟨(held P r h mine).1, (refreshed P r h mine).2.2.2⟩

/-- What a refresh does with a resolved market: nothing. The market's record stays. The position stays, only the
margins recorded for it are zero afterwards. And it gives nothing to my free money, owes nothing and takes nothing. -/
theorem refresh_resolved {l : Rec.Leg}
    (mine : l ∈ r.mine) (resolved : (r.m l).status = STATUS_RESOLVED) :
    marketAt r.after l.market = r.m l ∧
    (∃ l' ∈ r.mine', l' = { l with cachedMm := 0, cachedIm := 0 }) ∧
    r.left l - r.kept l + r.paid l = 0 ∧ r.debt l = 0 ∧ r.lacks l = 0 := by
  have flat : l.side = SIDE_FLAT := Decidable.byContradiction fun side => (held P r h mine).2 side resolved
  have portfolio := (P.whole r (.inl rfl) h).2.1
  have facts := (h.2.2.1 _ portfolio).2.2.2 l mine
  have empty : l.rawBasis = 0 := facts.2.2.2.2.1.mp flat
  have positive : 0 < l.posPnl := facts.2.2.1.resolve_left (not_not_intro flat)
  have locked : l.lockedMm = 0 := by
    obtain ⟨j, small, rfl⟩ := List.mem_map.mp (List.mem_filter.mp mine).1
    exact ((h.2.2.1 _ portfolio).1.2.2.2 j (List.mem_range.mp small) (.inr flat)).1
  have zero : r.result l = 0 := by simp only [PortfolioText.Call.result, resultOf, flat, ↓reduceIte]
  have paid : r.paid l = 0 := by
    have no : ¬ (r.m l).status = STATUS_ACTIVE := by
      rw [resolved]
      decide
    simp only [PortfolioText.Call.paid, no, false_and, ↓reduceIte]
  have gain : r.gain l = l.posPnl.toNat := by
    unfold PortfolioText.Call.gain
    omega
  have loss : r.loss l = 0 := by
    unfold PortfolioText.Call.loss
    omega
  have none : l.lockedMm.toNat = 0 := by
    rw [locked]
    rfl
  have left : r.left l = 0 := by
    unfold PortfolioText.Call.left
    omega
  have need : mm l (r.m l) = 0 := Percolator.Core.Proofs.PortfolioThen.flat_mm empty _
  have openNeed : im l (r.m l) = 0 := Percolator.Core.Proofs.PortfolioThen.flat_mm empty _
  have kept : r.kept l = 0 := by
    unfold PortfolioText.Call.kept
    omega
  have lacks : r.lacks l = 0 := by
    unfold PortfolioText.Call.lacks
    omega
  have debt : r.debt l = 0 := by
    unfold PortfolioText.Call.debt
    omega
  refine ⟨(refreshed P r h mine).2.2.2 resolved, ?_, by omega, debt, lacks⟩
  obtain ⟨L, A, table⟩ := Percolator.Core.Proofs.PortfolioThen.refresh_table h
  have whole : ¬ r.Broke l := P.healthy r rfl h l mine
  have remains : ¬ r.Done l := fun done => by
    have positive := UInt64.lt_iff_toNat_lt.mp positive
    have all := done.2
    simp only [UInt64.toNat_zero] at positive
    omega
  obtain ⟨l', now, is⟩ := table.forth mine whole remains
  refine ⟨l', now, ?_⟩
  have index : l'.entryK = l.entryK := by
    rw [is.index]
    exact ite_eq_left flat
  have unpaid : l'.posPnl = l.posPnl := UInt64.toNat_inj.mp (is.unpaid.trans (by omega))
  have lock : l'.lockedMm = l.lockedMm := UInt64.toNat_inj.mp (by
    rw [is.lock]
    unfold Percolator.Core.Proofs.PortfolioThen.lockOf
    omega)
  have margin : l'.cachedMm = 0 := UInt64.toNat_inj.mp (is.mm.trans need)
  have opening : l'.cachedIm = 0 := UInt64.toNat_inj.mp (is.im.trans openNeed)
  rw [is.same, index, unpaid, lock, margin, opening]

theorem refresh_frame : Frame r.c r.after (r.portfolio.key :: r.markets.map (·.key)) ∧
    Sane r.after r.pid r.dex.key := by
  obtain ⟨only, mine, others⟩ := P.only r (.inl rfl) h.1
  refine ⟨⟨fun k no => untouched r h.1 only no, fun k listed => ?_⟩, (P.header r (.inl rfl) h).2⟩
  rcases List.mem_cons.mp listed with rfl | passed
  · exact ⟨mine.2.1, mine.2.2⟩
  obtain ⟨a, among, rfl⟩ := List.mem_map.mp passed
  have shown : a.new = r.after.acctOrEmpty a.key := by
    obtain ⟨m, -, rfl⟩ := List.mem_map.mp (show a ∈ (r.metas.drop _).map _ from among)
    rfl
  have old : a.old = r.c.acctOrEmpty a.key := by
    obtain ⟨m, -, rfl⟩ := List.mem_map.mp (show a ∈ (r.metas.drop _).map _ from among)
    rfl
  rw [← shown, ← old]
  exact ⟨(others a among).2.1, (others a among).2.2⟩

omit P in
/-- The money of a refresh: what my portfolio and my markets record together stays, and nobody else's record. -/
theorem refresh_money (money : PortfolioText.MoneyIsThere) : ∀ dex vault,
    vault ∉ r.portfolio.key :: r.markets.map (·.key) →
    MoneyBooked r.pid dex vault (r.portfolio.key :: r.markets.map (·.key)) r.c r.after :=
  money r (.inl rfl) h

end Refresh

/-! ### Op 13: clear a dead position (`clearDeadLeg_both`, `clearDeadLeg_auth_spec`) -/

section Clear
open Percolator.Core.Audit.ClearPosition

variable (closes : ClosesOnePosition) (r : ClearPosition.Call) (h : r.Happened)
include closes h

/-- Old `clearDeadLeg_both`. Only the sides of the one market change. -/
theorem clear_both : (InsRel r.m r.m' ∧ BufRel r.m r.m') ∧
    r.m' = { r.m with oiLong := r.m'.oiLong, oiShort := r.m'.oiShort, rawBasisLong := r.m'.rawBasisLong,
                      rawBasisShort := r.m'.rawBasisShort, activeLegs := r.m'.activeLegs } ∧
    ∀ k, k ∉ [r.mkt.key, r.pfl.key] → marketAt r.after k = marketAt r.c k := by
  obtain ⟨⟨l, -, -, others⟩, -, -, -, -, -, only, -⟩ := closes r h
  refine ⟨both_of_eq ?_, others.1, fun k no => ?_⟩
  · have sides := others.1
    rw [sides]
  simp only [marketAt, untouched r h.1 only no]

/-- Old `clearDeadLeg_auth_spec`. -/
theorem clear_auth (only : ClearPosition.OnlyIf) {dep : Deployment}
    (reached : Reached Percolator.Core.program dep r.c) (here : r.pid = dep.progId) :
    DexOf r.c r.pid r.dex ∧ MarketOf r.c r.pid r.dex r.mkt.key ∧
    PortfolioOf r.c r.pid r.dex r.pfl.key ∧
    (r.m.status = STATUS_ACTIVE ∨ r.m.status = STATUS_WINDDOWN) := by
  obtain ⟨⟨l, dead, -⟩, -⟩ := closes r h
  obtain ⟨-, market, mine, -⟩ := dead
  have status := (only.1 r h.1).2.2.2.2.2
  have record := (only.1 r h.1).2.2.2.2.1
  refine ⟨?_, market, ⟨record.2.1, record.2.2.1, record.2.2.2, rfl⟩, status⟩
  rw [here] at market ⊢
  exact Percolator.Core.Proofs.Never.everyRecordNamesARealDex dep r.dex r.mkt.key r.c reached (.inl market)

theorem clear_frame : Frame r.c r.after [r.mkt.key, r.pfl.key] ∧ Sane r.after r.pid r.dex := by
  obtain ⟨-, -, -, -, market, portfolio, only, sane⟩ := closes r h
  refine ⟨⟨fun k no => untouched r h.1 only no, fun k listed => ?_⟩, sane⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at listed
  rcases listed with rfl | rfl
  · exact ⟨market.2.1, market.2.2⟩
  · exact ⟨portfolio.2.1, portfolio.2.2⟩

theorem clear_money : ∀ dex vault, vault ∉ [r.mkt.key, r.pfl.key] →
    MoneyBooked r.pid dex vault [r.mkt.key, r.pfl.key] r.c r.after := (closes r h).2.1

end Clear

/-! ### Op 17: claim from a resolved market (`claimResolved_both`, `claimResolved_dex_auth_spec`) -/

section Claim
open Percolator.Core.Audit.Resolve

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

/-- Old `claimResolved_both`. `limits` is what `Sane` says of every market. -/
theorem claim_both (only : ClaimCall.OnlyIf) (effect : ClaimCall.Effect) (d : ClaimCall) (ok : d.ok)
    (limits : Limits d.mkt.before) : InsRel d.mkt.before d.mkt.after ∧ BufRel d.mkt.before d.mkt.after ∧
    ∀ k, k ∉ [d.mkt.key, d.pfl.key] → marketAt d.after k = marketAt d.c k := by
  obtain ⟨-, after, -, -, -, -, -, -, others⟩ := effect d ok
  obtain ⟨-, -, -, -, -, -, -, -, status, -, -, -, -, -, -, -, enough, -, room⟩ := only d ok
  have home : d.mkt.before.insuranceAuth ≠ Pubkey.zero ∨ d.mkt.before.rewardRecipient ≠ Pubkey.zero := by
    unfold Limits at limits
    grind
  have lent : d.mkt.before.insFronted = 0 := by
    unfold Limits at limits
    grind
  have keeps := settled_keeps d.paid
  rw [← after] at keeps
  obtain ⟨e1, e2, e3, e4, e5, e6, less⟩ := keeps
  have claimed : d.mkt.before.totalPosPnl.toNat - d.mkt.after.totalPosPnl.toNat = d.leg.posPnl.toNat := by
    have le := UInt64.le_iff_toNat_le.mp enough
    rw [e6]
    show _ - (d.mkt.before.totalPosPnl - d.leg.posPnl).toNat = _
    rw [UInt64.toNat_sub_of_le _ _ enough]
    omega
  have books : oldClaimed d.mkt.before d.mkt.after = d.paid := by
    have total : UInt64.ofNat (d.mkt.before.totalPosPnl.toNat - d.leg.posPnl.toNat) =
        d.mkt.before.totalPosPnl - d.leg.posPnl := by
      rw [← UInt64.toNat_sub_of_le _ _ enough, UInt64.ofNat_toNat]
    have pay : (if d.mkt.before.resolvedDen = 0 then 0 else
        UInt64.ofNat (d.leg.posPnl.toNat * d.mkt.before.resolvedNum.toNat / d.mkt.before.resolvedDen.toNat)) =
        UInt64.ofNat d.pay := by
      unfold ClaimCall.pay
      split
      · rfl
      · rfl
    simp only [oldClaimed, claimed, total, pay]
    rfl
  have sweep : d.mkt.after =
      if (oldClaimed d.mkt.before d.mkt.after).totalPosPnl = 0 then
        oldSweep (oldClaimed d.mkt.before d.mkt.after) else oldClaimed d.mkt.before d.mkt.after := by
    rw [books, after, settled]
    split
    · exact handOn_eq _ home lent
    · rfl
  have held : d.mkt.before.insuranceAuth ≠ Pubkey.zero →
      d.mkt.before.insurance.toNat ≤ d.mkt.after.insurance.toNat := by
    intro key
    rw [after]
    unfold settled
    split
    · next none =>
      have fits := room none
      have keyed : d.paid.insuranceAuth ≠ Pubkey.zero := key
      unfold Room at fits
      rw [ite_eq_left keyed] at fits
      unfold handOn
      rw [ite_eq_left keyed]
      show d.paid.insurance.toNat ≤ (d.paid.insurance + (d.paid.realizedPool + looseToInsurance d.paid)).toNat
      have fits := fits.1
      unfold Fits at fits
      rw [UInt64.toNat_add, UInt64.toNat_add]
      omega
    · exact Nat.le_refl _
  have still : d.mkt.after.status = STATUS_RESOLVED := e1.trans status
  have resolved : d.mkt.after.status = STATUS_RESOLVED ↔ d.mkt.before.status = STATUS_RESOLVED := by
    rw [e1]
    exact Iff.rfl
  have keys : (d.mkt.after.maxFrontBps, d.mkt.after.insuranceAuth) =
      (d.mkt.before.maxFrontBps, d.mkt.before.insuranceAuth) := Prod.ext e2 e3
  have fronted : d.mkt.before.insFronted.toNat = 0 → d.mkt.after.insFronted.toNat = 0 :=
    fun zero => (congrArg UInt64.toNat e5).trans zero
  refine ⟨⟨resolved, keys, fun live => absurd status live, fun _ => ⟨fronted, held⟩⟩,
    ⟨fun _ => still, .inl e1, e4, fun live => absurd still live, fun _ => .inr ?_⟩, fun k no => ?_⟩
  · refine ⟨still, fronted, less, ?_, sweep⟩
    rw [e6]
    show (d.mkt.before.totalPosPnl - d.leg.posPnl).toNat ≤ _
    rw [UInt64.toNat_sub_of_le _ _ enough]
    omega
  simp only [marketAt, untouched d ok others no]

/-- What a claim keeps, the price and the rules among it: everything but the money. -/
theorem claim_keeps (effect : ClaimCall.Effect) (d : ClaimCall) (ok : d.ok) :
    d.mkt.after = { d.mkt.before with
      realizedPool := d.mkt.after.realizedPool, totalPosPnl := d.mkt.after.totalPosPnl,
      insurance := d.mkt.after.insurance, buffer := d.mkt.after.buffer,
      rewardAccrued := d.mkt.after.rewardAccrued } := by
  rw [(effect d ok).2.1]
  unfold settled handOn
  split
  · split
    · rfl
    · rfl
  rfl

/-- Old `claimResolved_dex_auth_spec`. -/
theorem claim_auth (only : ClaimCall.OnlyIf) (d : ClaimCall) (ok : d.ok) {dep : Deployment}
    (reached : Reached Percolator.Core.program dep d.c) (here : d.pid = dep.progId) :
    DexOf d.c d.pid d.mkt.before.dex ∧ MarketAt d.mkt.old d.pid ∧ PortfolioAt d.pfl.old d.pid ∧
    d.pfl.before.dex = d.mkt.before.dex ∧ d.mkt.before.status = STATUS_RESOLVED := by
  obtain ⟨-, -, -, -, -, market, portfolio, dex, status, -⟩ := only d ok
  refine ⟨?_, market, portfolio, dex, status⟩
  have record : MarketOf d.c d.pid d.mkt.before.dex d.mkt.key := ⟨market.2.1, market.2.2.1, market.2.2.2, rfl⟩
  rw [here] at record ⊢
  exact Percolator.Core.Proofs.Never.everyRecordNamesARealDex dep _ d.mkt.key d.c reached (.inl record)

theorem claim_frame (effect : ClaimCall.Effect) (sane : ClaimCall.KeepsSane) (d : ClaimCall) (ok : d.ok) :
    Frame d.c d.after [d.mkt.key, d.pfl.key] ∧ ∀ dex, Sane d.c d.pid dex → Sane d.after d.pid dex := by
  obtain ⟨-, -, -, -, market, portfolio, -, -, only⟩ := effect d ok
  refine ⟨⟨fun k no => untouched d ok only no, fun k listed => ?_⟩, sane d ok⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at listed
  rcases listed with rfl | rfl
  · exact ⟨market.2.1, market.2.2⟩
  · exact ⟨portfolio.2.1, portfolio.2.2⟩

/-- The pay of a claim goes into my capital, and the books still match the vault. -/
theorem claim_money (effect : ClaimCall.Effect) (there : ClaimCall.TheMoneyIsThere) (d : ClaimCall) (ok : d.ok) :
    d.pfl.after = { d.pfl.before with capital := d.pfl.before.capital + UInt64.ofNat d.pay } ∧
    ∀ vault, MoneyBooked d.pid d.mkt.before.dex vault [d.mkt.key, d.pfl.key] d.c d.after :=
  ⟨(effect d ok).1, there d ok⟩

end Claim

#print axioms refresh_both
#print axioms refresh_auth
#print axioms refresh_resolved
#print axioms refresh_money
#print axioms clear_money
#print axioms claim_money
#print axioms flat_unlocked
#print axioms clear_both
#print axioms clear_auth
#print axioms claim_both
#print axioms claim_keeps
#print axioms claim_auth
#print axioms refresh_frame
#print axioms clear_frame
#print axioms claim_frame
#print axioms market_stays

end OldRefreshClearClaim
