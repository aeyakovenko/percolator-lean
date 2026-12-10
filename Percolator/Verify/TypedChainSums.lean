import Percolator.Verify.TypedChainComposition
import LeanSVM.Verify.ChainLegSum

/-! Finite account sums for the typed ledger. The compiled wire proofs currently establish
the DEX counter invariant. The account sums additionally need matched account/counter deltas. -/

namespace Percolator.Verify.TypedChainSums

open LeanSVM LeanSVM.Verify LeanSVM.Verify.ChainLegSum Percolator
open TypedChainComposition

def PortfolioAt (progId dexKey : Pubkey) (db : AccountDb) (key : Pubkey) (a : ChainAcct) : Prop :=
  db.accts key = some a ∧ IsPflAcct progId a ∧ (pflOf a).dex = dexKey

def MarketAt (progId dexKey : Pubkey) (db : AccountDb) (key : Pubkey) (a : ChainAcct) : Prop :=
  db.accts key = some a ∧ IsMktAcct progId a ∧ (mktOf a).dex = dexKey

def portfolioCredit (a : ChainAcct) : Nat := (pflOf a).capital.toNat + (pflOf a).totalLockedMm.toNat

def marketCredit (a : ChainAcct) : Nat :=
  (mktOf a).insurance.toNat + (mktOf a).buffer.toNat + (mktOf a).rewardAccrued.toNat

def dexMarketCredit (d : Dex) : Nat := d.totalInsurance.toNat + d.totalBuffer.toNat + d.totalRewards.toNat

private noncomputable def accountCreditAt (live : ChainAcct → Prop) (credit : ChainAcct → Nat)
    (db : AccountDb) (key : Pubkey) : Nat := by
  classical
  exact match db.accts key with
  | some a => if live a then credit a else 0
  | none => 0

noncomputable def portfolioCreditAt (p d : Pubkey) : AccountDb → Pubkey → Nat :=
  accountCreditAt (fun a => IsPflAcct p a ∧ (pflOf a).dex = d) portfolioCredit

noncomputable def marketCreditAt (p d : Pubkey) : AccountDb → Pubkey → Nat :=
  accountCreditAt (fun a => IsMktAcct p a ∧ (mktOf a).dex = d) marketCredit

/-- `keys` covers every live portfolio and market of this DEX exactly once in the sums.
    Market fees accrue in `rewardAccrued`; the residual counter has its own ledger bucket. -/
def TypedChainBucketSumsConserved (progId : Pubkey) (db : AccountDb) (dexKey : Pubkey) : Prop :=
  ∃ keys : List Pubkey, keys.Nodup ∧
    (∀ k a, PortfolioAt progId dexKey db k a → k ∈ keys) ∧
    (∀ k a, MarketAt progId dexKey db k a → k ∈ keys) ∧
    sumListMap (portfolioCreditAt progId dexKey db) keys = (dexOf (db.acctOrEmpty dexKey)).totalCapital.toNat ∧
    sumListMap (marketCreditAt progId dexKey db) keys = dexMarketCredit (dexOf (db.acctOrEmpty dexKey))

def TypedChainFullInvAt (progId vaultKey : Pubkey) (db : AccountDb) (dexKey : Pubkey) : Prop :=
  TypedChainGlobalInvAt progId vaultKey db dexKey ∧ TypedChainBucketSumsConserved progId db dexKey

theorem TypedChainBucketSumsConserved.portfolio_le_totalCapital {p d key : Pubkey} {db : AccountDb}
    {a : ChainAcct} (h : TypedChainBucketSumsConserved p db d) (live : PortfolioAt p d db key a) :
    portfolioCredit a ≤ (dexOf (db.acctOrEmpty d)).totalCapital.toNat := by
  obtain ⟨keys, _, hCover, _, hSum, _⟩ := h
  have bound := sumListMap_mem_le (portfolioCreditAt p d db) keys (hCover key a live)
  rw [hSum, portfolioCreditAt, accountCreditAt, live.1] at bound
  simpa only [ite_eq_left live.2] using bound

theorem TypedChainBucketSumsConserved.portfolio_credit_zero {p d key : Pubkey} {db : AccountDb}
    {a : ChainAcct} (h : TypedChainBucketSumsConserved p db d) (live : PortfolioAt p d db key a)
    (hZero : (dexOf (db.acctOrEmpty d)).totalCapital = 0) : portfolioCredit a = 0 := by
  have hBound := h.portfolio_le_totalCapital live
  rw [hZero, UInt64.toNat_zero] at hBound
  exact Nat.eq_zero_of_le_zero hBound

/-- Each live portfolio's free capital and locked margin are backed by the SPL vault. -/
theorem TypedChainFullInvAt.portfolio_le_vault {p v d key : Pubkey} {db : AccountDb} {a : ChainAcct}
    (h : TypedChainFullInvAt p v db d) (live : PortfolioAt p d db key a) :
    portfolioCredit a ≤ (db.acctOrEmpty v).splAmount.toNat := by
  have hBound := h.2.portfolio_le_totalCapital live
  obtain ⟨dex, vault, hDex, _, _, hBuckets, hVault, _, _, _, _, hBacked, _, _⟩ := h.1
  rw [Chain.acctOrEmpty, hDex] at hBound
  rw [Chain.acctOrEmpty, hVault]
  change portfolioCredit a ≤ vault.splAmount.toNat
  change portfolioCredit a ≤ (dexOf dex).totalCapital.toNat at hBound
  unfold DexBucketsConserved at hBuckets
  omega

/-- Empty account sums at a DEX birth with zero counters and no linked live accounts. -/
theorem TypedChainBucketSumsConserved.of_empty {p d : Pubkey} {db : AccountDb}
    (hP : ∀ k a, ¬ PortfolioAt p d db k a) (hM : ∀ k a, ¬ MarketAt p d db k a)
    (hCapital : (dexOf (db.acctOrEmpty d)).totalCapital = 0)
    (hMarket : dexMarketCredit (dexOf (db.acctOrEmpty d)) = 0) : TypedChainBucketSumsConserved p db d :=
  ⟨[], List.nodup_nil, fun k a live => (hP k a live).elim, fun k a live => (hM k a live).elim,
    by simp [sumListMap, hCapital], hMarket.symm⟩

theorem TypedChainFullInvAt.of_accts_eq {p v d : Pubkey} {db post : AccountDb}
    (h : TypedChainFullInvAt p v db d) (hAccts : post.accts = db.accts) : TypedChainFullInvAt p v post d := by
  cases db
  cases post
  cases hAccts
  exact h

private theorem accountCreditAt_external {w : TypedWorld} {ext key : Pubkey} {db post : AccountDb}
    (hNe : ext ≠ w.progId)
    (hExt : AgaveExternalIxStep ext w.isOffCurve (fun k => k = w.vaultKey) w.allowedSigners db post)
    (live : ChainAcct → Prop) (credit : ChainAcct → Nat)
    (hOwned : ∀ a, live a → a.owner = w.progId ∧ byteArrayReadU32 a.data 0 ≠ 0)
    (hLive : ∀ a lam, live {a with lamports := lam} ↔ live a)
    (hCredit : ∀ a lam, credit {a with lamports := lam} = credit a) :
    accountCreditAt live credit post key = accountCreditAt live credit db key := by
  by_cases hPre : ∃ a, db.accts key = some a ∧ live a
  · obtain ⟨a, ha, hl⟩ := hPre
    obtain ⟨lam, _, ha'⟩ := ProgramAgaveStep.externalTx_preserves_progOwned hNe hExt ha (hOwned a hl).1
    simp only [accountCreditAt, ha, ha', ite_eq_left hl, ite_eq_left ((hLive a lam).mpr hl), hCredit]
  · have hPost : ∀ a, post.accts key = some a → ¬ live a := by
      intro a ha hl
      obtain ⟨a0, lam, ha0, _, rfl⟩ := ext_backtrack hNe hExt ha (hOwned a hl).1 (hOwned a hl).2
      exact hPre ⟨a0, ha0, (hLive a0 lam).mp hl⟩
    have preZero : accountCreditAt live credit db key = 0 := by
      unfold accountCreditAt
      split
      · rename_i a ha
        exact ite_eq_right (fun hl => hPre ⟨a, ha, hl⟩)
      · rfl
    rw [preZero]
    unfold accountCreditAt
    split
    · rename_i a ha
      exact ite_eq_right (hPost a ha)
    · rfl

/-- External Agave transactions preserve the sum of live Core rows and the DEX counters. -/
theorem TypedChainFullInvAt.of_external {w : TypedWorld} {ext : Pubkey} {db post : AccountDb}
    (h : TypedChainFullInvAt w.progId w.vaultKey db w.dexKey) (hNe : ext ≠ w.progId)
    (hExt : AgaveExternalIxStep ext w.isOffCurve (fun k => k = w.vaultKey) w.allowedSigners db post) :
    TypedChainFullInvAt w.progId w.vaultKey post w.dexKey := by
  obtain ⟨keys, hKeys, hP, hM, hPSum, hMSum⟩ := h.2
  obtain ⟨dex, _, hDex, hOwned, _⟩ := h.1
  obtain ⟨lam, _, hDex'⟩ := ProgramAgaveStep.externalTx_preserves_progOwned hNe hExt hDex hOwned.1
  have hPZero : MAGIC_PORTFOLIO ≠ 0 := by decide
  have hMZero : MAGIC_MARKET ≠ 0 := by decide
  have pOwned (a : ChainAcct) (ha : IsPflAcct w.progId a ∧ (pflOf a).dex = w.dexKey) :
      a.owner = w.progId ∧ byteArrayReadU32 a.data 0 ≠ 0 := ⟨ha.1.1, fun eq => hPZero (ha.1.2.2.symm.trans eq)⟩
  have mOwned (a : ChainAcct) (ha : IsMktAcct w.progId a ∧ (mktOf a).dex = w.dexKey) :
      a.owner = w.progId ∧ byteArrayReadU32 a.data 0 ≠ 0 := ⟨ha.1.1, fun eq => hMZero (ha.1.2.2.symm.trans eq)⟩
  have hDexSame : dexOf (post.acctOrEmpty w.dexKey) = dexOf (db.acctOrEmpty w.dexKey) := by
    rw [Chain.acctOrEmpty, hDex', Chain.acctOrEmpty, hDex]
    rfl
  refine ⟨(stepFacts_of_external hNe hExt h.1).1, keys, hKeys, ?_, ?_, ?_, ?_⟩
  · intro k a ha
    obtain ⟨a0, _, ha0, _, rfl⟩ := ext_backtrack hNe hExt ha.1 (pOwned a ha.2).1 (pOwned a ha.2).2
    exact hP k a0 ⟨ha0, ha.2⟩
  · intro k a ha
    obtain ⟨a0, _, ha0, _, rfl⟩ := ext_backtrack hNe hExt ha.1 (mOwned a ha.2).1 (mOwned a ha.2).2
    exact hM k a0 ⟨ha0, ha.2⟩
  · rw [hDexSame, ← hPSum]
    exact sumListMap_congr _ _ keys fun _ _ => accountCreditAt_external hNe hExt _ _ pOwned
      (fun _ _ => Iff.rfl) (fun _ _ => rfl)
  · rw [hDexSame, ← hMSum]
    exact sumListMap_congr _ _ keys fun _ _ => accountCreditAt_external hNe hExt _ _ mOwned
      (fun _ _ => Iff.rfl) (fun _ _ => rfl)

end Percolator.Verify.TypedChainSums
