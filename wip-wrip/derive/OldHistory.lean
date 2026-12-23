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

Only about old code, nothing to derive: dispatch and routing lemmas, `AccountDb`, `WaveHandlers`, the trace inductives
and frame lemmas; `CoreAuditReachable` and its ledger predicates (replaced by `Reached` and `Sane`).
`PromiseCrossProgram6` is a hand-written model of six programs, with no code in it; its compiled form assumes a
simulation. It imports nothing that switches, so it can stay as it is; each program's own page says what is true of it.

Differences:
- the old "five buckets add up to the vault balance" was an equation; now what is recorded is covered (`≤`);
- 2 is per step, for any choice of accounts, not one total over all history;
- 7: the old bound was on the keeper's rate (slots times move), now at most 1229 price updates between two settlings.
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

open Percolator.Core.Audit.Withdraw in
/-- The margins stored in the positions are those of the current prices, and what stays covers their sum. -/
theorem withdrawalKeepsMargin (onlyIf : OnlyIf) (pays : YourFreeMoneyPays) (d : Call) (ok : d.ok) :
    Settled d.c d.pfl.key ∧ Priced d.c d.pfl.key ∧
    d.pfl.after.totalIm.toNat ≤ d.pfl.after.capital.toNat + d.pfl.after.totalLockedMm.toNat := by
  obtain ⟨basic, covered, settled, priced, -⟩ := onlyIf.1 d ok
  have after := (pays d ok).1
  have enough : d.amount ≤ d.pfl.before.capital := basic.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  refine ⟨settled, priced, ?_⟩
  rw [after]
  have sub := UInt64.toNat_sub_of_le _ _ enough
  unfold Call.stays at covered
  dsimp only
  omega

/-! ### 6. Insurance deposits -/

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

/-- So shares minted against lying and lent insurance together dilute nobody (arithmetic, as before). -/
theorem notDiluted (I F S amt bps minted : Nat) (limit : F * 10_000 ≤ (I + F) * bps) (_some_ : 0 < S)
    (mint : minted = mulDivNat amt S (I + F)) :
    (I + F) * (S + minted) ≤ (I + amt + F) * S ∧ I * (S + minted) ≤ (I + amt) * S ∧
    F * 10_000 ≤ (I + amt + F) * bps := by
  have nav : (I + F) * (S + minted) ≤ (I + amt + F) * S := by
    simpa only [← mint, show I + F + amt = I + amt + F by omega] using share_deposit_nav_monotone amt (I + F) S
  refine ⟨nav, ?_, Nat.le_trans limit (Nat.mul_le_mul_right bps (by omega))⟩
  have := Nat.mul_le_mul_right minted (by omega : I ≤ I + F)
  have le : (I + F) * minted ≤ amt * S := by
    simpa only [mint, Nat.mul_comm] using mulDivNat_mul_le amt S (I + F)
  rw [Nat.mul_add, Nat.add_mul]
  omega

end OldHistory
