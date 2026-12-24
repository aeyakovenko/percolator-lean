import LeanSVM.Verify.ProRata
import Percolator.Core.Audit.Headline
import Percolator.Core.Audit.Never
import Percolator.Core.Audit.PayIn
import Percolator.Core.Audit.WithdrawCollateral

/-!
The old promises of `TypedChainComposition`, `Core/Proofs/LedgerC13`, `LedgerC14` and `PromiseCrossProgram6`, derived
from the new sentences. The new sentences are hypotheses; those about histories are over `Core.program` and close when
its table has all rows.

What these files promise to somebody, in plain words:
1. In every history each DEX stays in order: what it records is covered by the tokens in its vault, the vault owns
   itself with no allowance and no close authority, the sums in every portfolio are exact, every market is within its
   limits. (`TypedChainComposition`, C13, C14.)
2. Nobody can make the vault less covered: a step never records more than the tokens that arrived. (both)
3. Tokens leave the vault only when somebody signs who gives up that much in the records. (`TypedChainComposition`)
4. A market's rules and keys and a DEX's vault and mint never change. (`TypedChainComposition`)
5. After a withdrawal the money that stays covers the initial margins at current prices. (C14, "P6")
6. A later insurance deposit does not dilute the depositor by lent insurance. (`TypedChainComposition`)
7. While prices are updated often enough, no loss is cut off. (`TypedChainComposition`)

Old theorem: what derives it here.
- `typedChainTrace_preserves_globalInv`, `core_step_preserves_ledger_withCpi`: `staysInOrder`, `neverLessCovered`
- `core_step_preserves_ledger`: the same two (a step without calls is one of the steps they speak of); an instruction
  that lowers the vault is one that somebody signed: `outflowOnlySigned`. weaker: the old sentence said that an
  instruction of another kind never lowers the vault; now it is who signed, not which instruction, that is said
- `dexBucketSum_eq_conserved`: `neverLessCovered`. Weaker: at most the vault (`≤`); the DEX stores no totals
- `TypedChainStep.facts`, `CustodyFrame.preserve`: `neverLessCovered`, `outflowOnlySigned`, `rulesFrozen`
- `withdrawCollateralIMReachable_proved`: `withdrawalKeepsMargin`
- `typedChainTrace_late_depositor_ins_floor`: `lateDepositorFloor`
- `keeper_rate_noSatLoss`, `typedChainTrace_noSatLoss_discharge`: `nothingCutOff`, under another condition
- `entrypoint_invalid_opcodes_err`: `Core.Audit.Program.OnlyListed` (the number of the error is not promised)
- `entrypoint_of_dispatch_ok`, `dispatch_cases`, `LiveOp.isOutflow_iff`, `HandlerPost.map`, `AuthFrozen.trans`,
  `typedChainGlobalInvAt_v1_iff`: about old code only (dispatch, the list of old operations, frames, Token-2022)

Only about old code, nothing to derive: dispatch and routing lemmas, `AccountDb`, `WaveHandlers`, the trace inductives
and frame lemmas; `CoreAuditReachable` and its ledger predicates (replaced by `Reached` and `Sane`).
`PromiseCrossProgram6` is a hand-written model of six programs, with no code in it; its compiled form assumes a
simulation. It imports nothing that switches, so it can stay as it is; each program's own page says what is true of it.

Differences:
- the old "five buckets add up to the vault balance" was an equation over totals that the DEX stored; the DEX stores no
  totals now, and what the records hold is covered by the vault (`≤`);
- 2 is per step here; over a whole history: `OldHistoryEver.lean`;
- 3: the old sentence also named the operations that can lower the vault; the new one names who signs and how much;
- 4: the DEX's vault and mint are said per step;
- 7: a different condition, Headline 4f: the old bound was on the keeper's rate (slots times move), now at most
  1229 price updates between two settlings.
`Proofs.Insurers.insuranceStays_ever` and `Never.portfolioStays_ever` are not used: none of these four speaks per owner.

All hypotheses have theorems on the branch that are over `Core.program` once the table has all its rows
(`RulesNeverChange` and `ADexStays` still take `ops`).
-/
set_option autoImplicit false

namespace OldHistory
open LeanSVM LeanSVM.Verify Percolator Percolator.Core Percolator.Core.Audit Percolator.Core.Audit.Positions

section Histories
open Percolator.Core.Audit.Headline Percolator.Core.Audit.Never

structure Promises : Prop where
  sane : StaysSane
  outflow : VaultFallsOnlyForSigners
  records : RecordsFollowTheVault
  market : AMarketStaysUntilItHasEnded
  dex : ADexStays
  inTime : SettledInTimeLosesInFull
  rules : RulesNeverChange

variable (P : Promises) {dep : Deployment} {dex : Pubkey} {c c' : Chain} {e : TxEntry}
include P

/-- 1. -/
theorem staysInOrder (reached : Reached Percolator.Core.program dep c) (isDex : DexOf c dep.progId dex)
    (signs : OnlyItSigns dep (dexAt c dex).vaultPda) :
    VaultCovers c dep.progId dex (dexAt c dex).vaultPda ∧ VaultUsable c dex ∧
    (∀ p, PortfolioOf c dep.progId dex p → SumsExact (c.acctOrEmpty p).data) ∧
    ∀ k, MarketOf c dep.progId dex k → Limits (marketAt c k) := by
  obtain ⟨sane, vault⟩ := P.sane dep c dex reached isDex
  exact ⟨(vault signs).2, (vault signs).1, fun p is => (sane.2.1 p is).1, sane.2.2.1⟩

/-- 2. For every list of accounts that holds the ones of the step: their records minus the vault do not rise. -/
theorem neverLessCovered (next : Next dep dex c e c') (signs : OnlyItSigns dep (vaultOf c dex)) :
    ∃ mine : List Pubkey, ∀ all : List Pubkey, all.Nodup → mine ⊆ all →
      owedByAll c' dep.progId dex all + tokens c (vaultOf c dex) ≤
        owedByAll c dep.progId dex all + tokens c' (vaultOf c dex) := by
  obtain ⟨mine, once, sum, rest⟩ := P.records dep dex c c' e next signs
  refine ⟨mine, fun all nodup has => ?_⟩
  have split (f : Pubkey → Nat) :
      (all.map f).sum = (mine.map f).sum + ((all.filter fun k => k ∉ mine).map f).sum := by
    have perm : all.Perm (mine ++ all.filter fun k => k ∉ mine) := by
      refine (List.perm_ext_iff_of_nodup nodup ?_).mpr fun k => ?_
      · refine List.nodup_append.mpr ⟨once, nodup.filter _, fun a ha b hb same => ?_⟩
        exact of_decide_eq_true (List.mem_filter.mp hb).2 (same ▸ ha)
      · rw [List.mem_append, List.mem_filter, decide_eq_true_eq]
        constructor
        · intro h
          by_cases m : k ∈ mine
          · exact .inl m
          · exact .inr ⟨h, m⟩
        · rintro (h | h)
          · exact has h
          · exact h.1
    rw [(perm.map f).sum_nat, List.map_append, List.sum_append]
  have others : ((all.filter fun k => k ∉ mine).map (owedBy c' dep.progId dex)).sum ≤
      ((all.filter fun k => k ∉ mine).map (owedBy c dep.progId dex)).sum := by
    have le : ∀ l : List Pubkey, (∀ k ∈ l, k ∉ mine) →
        (l.map (owedBy c' dep.progId dex)).sum ≤ (l.map (owedBy c dep.progId dex)).sum := by
      intro l
      induction l with
      | nil => intro _; exact Nat.le_refl _
      | cons a l ih =>
        intro out
        rw [List.map_cons, List.map_cons, List.sum_cons, List.sum_cons]
        exact Nat.add_le_add (rest a (out a List.mem_cons_self)) (ih fun k h => out k (List.mem_cons_of_mem _ h))
    exact le _ fun k h => of_decide_eq_true (List.mem_filter.mp h).2
  unfold owedByAll at sum ⊢
  rw [split (owedBy c' dep.progId dex), split (owedBy c dep.progId dex)]
  omega

/-- 3. -/
theorem outflowOnlySigned (next : Next dep dex c e c') (signs : OnlyItSigns dep (vaultOf c dex))
    (falls : tokens c' (vaultOf c dex) < tokens c (vaultOf c dex)) :
    ∃ metas sg data calls, e = .ours metas sg data calls ∧ tokens c (vaultOf c dex) - tokens c' (vaultOf c dex) ≤
      ((metas.map (·.key)).eraseDups.map (signedAway c c' dep.progId dex sg)).sum :=
  P.outflow dep dex c c' e next signs falls

/-- 4. A market keeps what its creator chose until it has ended and is closed; the DEX keeps vault and mint. -/
theorem rulesFrozen (next : Next dep dex c e c') {k : Pubkey} (is : MarketOf c dep.progId dex k) :
    ((MarketOf c' dep.progId dex k ∧ OnlyMarketCounters (marketNow c k) (marketNow c' k)) ∨
      Ended (marketNow c k)) ∧
    dexNow c' dex = { dexNow c dex with nextMarketId := (dexNow c' dex).nextMarketId } := by
  refine ⟨?_, (P.dex dep dex c c' e next).2.2.1⟩
  rcases P.market dep dex k c c' e next is with h | h
  · exact .inl ⟨h.1, h.2.1⟩
  · exact .inr h.1

/-- 4, over a history: the market with the same number has the rules and keys that it had. -/
theorem rulesFrozenEver {k : Pubkey} (reached : Reached Percolator.Core.program dep c)
    (is : MarketOf c dep.progId dex k) (history : ∃ between, HistoryPath (EntryStep dep) c between c')
    (still : MarketOf c' dep.progId dex k) (same : (marketNow c' k).marketId = (marketNow c k).marketId) :
    OnlyMarketCounters (marketNow c k) (marketNow c' k) :=
  P.rules dep dex k c c' reached is history still same

/-- 7. -/
theorem nothingCutOff {p : Pubkey} {es : List TxEntry} (program : dep.entrypoint = Percolator.Core.program)
    (reached : Reached Percolator.Core.program dep c) (mine : PortfolioOf c dep.progId dex p) {l : Rec.Leg}
    (mem : l ∈ sided c p) (settled : l.entryK = index (marketAt c l.market) l.side)
    (path : HistoryPath (fun a e b => EntryStep dep a e b ∧ Unsettled b dep.progId dex p l) c es c')
    (few : (es.filter (UpdatesPrice l.market)).length ≤ 1229) :
    -(Impl.Settle.most.toNat : Int) ≤ (l.rawBasis.toNat : Int) *
      ((index (marketAt c' l.market) l.side).toNat - l.entryK.toNat) / (POS_SCALE.toNat * K_SCALE.toNat) :=
  P.inTime dep dex p c c' es program reached mine l mem settled path few

end Histories

/-! ### 5. After a withdrawal -/

theorem listed_le (keep keep' : Rec.Leg → Bool) (f g : Rec.Leg → Nat) (legs : List Rec.Leg)
    (active : ∀ l ∈ legs, keep l → l.active ≠ 0) (same : ∀ l ∈ legs, keep l → keep' l → g l = f l) :
    (((legs.filter keep).filter keep').map g).sum ≤ (legs.map fun l => if l.active = 0 then 0 else f l).sum := by
  induction legs with
  | nil => exact Nat.le_refl _
  | cons a legs ih =>
    have rest := ih (fun l h => active l (List.mem_cons_of_mem _ h)) fun l h => same l (List.mem_cons_of_mem _ h)
    rw [List.map_cons, List.sum_cons, List.filter_cons]
    by_cases k : keep a
    · rw [ite_eq_left k, List.filter_cons, ite_eq_right (active a List.mem_cons_self k)]
      by_cases k' : keep' a
      · rw [ite_eq_left k', List.map_cons, List.sum_cons, same a List.mem_cons_self k k']
        omega
      · rw [ite_eq_right k']
        omega
    · rw [ite_eq_right k]
      omega

theorem stored_le (c : Chain) (p : Pubkey) (settled : Settled c p) :
    (((Positions.positions c p).filter (·.side ≠ SIDE_FLAT)).map fun l => im l (marketAt c l.market)).sum ≤
      sumOf Rec.Leg.cachedIm (c.acctOrEmpty p).data := by
  have all : ∀ l ∈ Positions.positions c p, l.side ≠ SIDE_FLAT → l.cachedIm.toNat = im l (marketAt c l.market) :=
    fun l h k => (settled l h k).2.2
  unfold Positions.positions at all ⊢
  unfold sumOf
  rw [show MAX_LEGS.toNat = 8 from rfl]
  generalize positionIn (c.acctOrEmpty p).data = at_ at all ⊢
  have := listed_le (fun l => l.active ≠ 0) (fun l => l.side ≠ SIDE_FLAT) (fun l => l.cachedIm.toNat)
    (fun l => im l (marketAt c l.market)) ((List.range 8).map at_) (fun l _ k => of_decide_eq_true k)
    fun l h k k' => (all l (List.mem_filter.mpr ⟨h, k⟩) (of_decide_eq_true k')).symm
  rw [List.map_map (g := fun l : Rec.Leg => if l.active = 0 then 0 else l.cachedIm.toNat)] at this
  exact this

open Percolator.Core.Audit.Withdraw Percolator.Core.Audit.Headline in
/-- The old sentence: in every reached state, after a withdrawal, the initial margins of the open positions, at their
    markets' current prices, are covered by the free money that is left plus the locked money. -/
theorem withdrawalKeepsMargin (onlyIf : OnlyIf) (pays : YourFreeMoneyPays) (sane : StaysSane) {dep : Deployment}
    {dex : Pubkey} (d : Call) (reached : Reached Percolator.Core.program dep d.c)
    (isDex : DexOf d.c dep.progId dex) (mine : PortfolioOf d.c dep.progId dex d.pfl.key) (ok : d.ok) :
    (d.positions.map fun l => im l (marketAt d.c l.market)).sum ≤
      d.pfl.after.capital.toNat + d.pfl.after.totalLockedMm.toNat := by
  obtain ⟨basic, covered, settled, -, -⟩ := onlyIf.1 d ok
  have after := (pays d ok).1
  have enough : d.amount ≤ d.pfl.before.capital := basic.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have exact_ := ((sane dep d.c dex reached isDex).1.2.1 _ mine).1.2.2.1
  have stored : (d.positions.map fun l => im l (marketAt d.c l.market)).sum ≤
      sumOf Rec.Leg.cachedIm (d.c.acctOrEmpty d.pfl.key).data :=
    stored_le d.c d.pfl.key settled
  have header : d.pfl.before.totalIm.toNat = sumOf Rec.Leg.cachedIm (d.c.acctOrEmpty d.pfl.key).data := exact_
  rw [after]
  have sub := UInt64.toNat_sub_of_le _ _ enough
  unfold Call.stays at covered
  dsimp only
  omega

/-! ### 6. Insurance deposits -/

/-- The arithmetic of the old floor, as before. -/
theorem floor_arith (I F S amt bps minted S' I' : Nat)
    (hCap : F * 10_000 ≤ (I + F) * bps) (hS : 0 < S)
    (hm : minted = mulDivNat amt S (I + F)) (hS' : S' = S + minted) (hI' : I' = I + amt) :
    F * 10_000 ≤ (I' + F) * bps ∧ (I' + F) * (10_000 - bps) ≤ I' * 10_000 ∧
    (I + F) * S' ≤ (I' + F) * S ∧ I * S' ≤ I' * S ∧
    (minted * (I + F) * (10_000 - bps)) / (10_000 * S) ≤ (minted * I') / S' := by
  subst hI' hS'
  have hMul : (I + F) * minted ≤ amt * S := by simpa only [hm, Nat.mul_comm] using mulDivNat_mul_le amt S (I + F)
  have hCap1 := Nat.le_trans hCap (Nat.mul_le_mul_right bps (by omega : I + F ≤ I + amt + F))
  have hFloor : (I + amt + F) * (10_000 - bps) ≤ (I + amt) * 10_000 := by
    rw [Nat.mul_sub]
    omega
  have hComb : (I + F) * (S + minted) ≤ (I + amt + F) * S := by
    simpa only [← hm, show I + F + amt = I + amt + F by omega] using share_deposit_nav_monotone amt (I + F) S
  have hCash : I * (S + minted) ≤ (I + amt) * S := by
    have := Nat.mul_le_mul_right minted (by omega : I ≤ I + F)
    rw [Nat.mul_add, Nat.add_mul]
    omega
  have h1 := Nat.mul_le_mul_left (minted * (10_000 - bps)) hComb
  have h2 := Nat.mul_le_mul_left (minted * S) hFloor
  have h3 := Nat.mul_le_mul_right (S + minted) (Nat.mul_div_le (minted * (I + F) * (10_000 - bps)) (10_000 * S))
  refine ⟨hCap1, hFloor, hComb, hCash, (Nat.le_div_iff_mul_le (by omega)).mpr
    (Nat.le_of_mul_le_mul_left ?_ (by omega : 0 < 10_000 * S))⟩
  simp only [Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc] at h1 h2 h3 ⊢
  omega


open Percolator.Core.Audit.PayIn in
/-- A deposit adds to the insurance that lies there and leaves what is lent. -/
theorem depositShape (gets : GoalGetsIt) (d : PayIn.Call .insurance) (ok : d.ok) :
    let m := Rec.Market.readBytes d.goal.old.data; let m' := Rec.Market.readBytes d.goal.new.data
    m'.insurance = m.insurance + d.amount ∧ m'.insFronted = m.insFronted ∧ m'.maxFrontBps = m.maxFrontBps := by
  have got : Rec.Market.readBytes d.goal.new.data = { Rec.Market.readBytes d.goal.old.data with
      insurance := (Rec.Market.readBytes d.goal.old.data).insurance + d.amount } := (gets _ d ok).1
  dsimp only
  rw [got]
  exact ⟨rfl, rfl, rfl⟩

open Percolator.Core.Audit.PayIn in
/-- The old floor, word for word, for every successful insurance deposit: what the market had (`I`, lying; `F`, lent)
    and has (`I'`), for any number `S` of shares, with shares minted for what was added. -/
theorem lateDepositorFloor (onlyIf : PayIn.OnlyIf) (gets : GoalGetsIt) (d : PayIn.Call .insurance) (ok : d.ok)
    (S : Nat) (some_ : 0 < S) :
    let m := Rec.Market.readBytes d.goal.old.data; let m' := Rec.Market.readBytes d.goal.new.data
    m.insFronted.toNat * 10_000 ≤ (m.insurance.toNat + m.insFronted.toNat) * m.maxFrontBps.toNat →
    ∀ minted S' : Nat,
      minted = mulDivNat (m'.insurance.toNat - m.insurance.toNat) S (m.insurance.toNat + m.insFronted.toNat) →
      S' = S + minted →
      let I := m.insurance.toNat; let F := m.insFronted.toNat; let I' := m'.insurance.toNat
      let bps := m.maxFrontBps.toNat
      F * 10_000 ≤ (I' + F) * bps ∧ (I' + F) * (10_000 - bps) ≤ I' * 10_000 ∧
      (I + F) * S' ≤ (I' + F) * S ∧ I * S' ≤ I' * S ∧
      (minted * (I + F) * (10_000 - bps)) / (10_000 * S) ≤ (minted * I') / S' := by
  intro m m' limit minted S' mint sum I F I' bps
  have room : m.insurance.toNat + d.amount.toNat < 2 ^ 64 := (onlyIf.1 _ d ok).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have got := (depositShape gets d ok).1
  have added : I' = I + d.amount.toNat := by
    show m'.insurance.toNat = m.insurance.toNat + d.amount.toNat
    rw [show m'.insurance = m.insurance + d.amount from got, UInt64.toNat_add, Nat.mod_eq_of_lt room]
  rw [show m'.insurance.toNat - m.insurance.toNat = d.amount.toNat by
    change I' - I = _; omega] at mint
  change minted = mulDivNat d.amount.toNat S (I + F) at mint
  change F * 10_000 ≤ (I + F) * bps at limit
  obtain ⟨limit', floor, nav, cash, last⟩ := floor_arith I F S _ bps minted S' I' limit some_ mint sum added
  exact ⟨limit', floor, nav, cash, last⟩

end OldHistory
