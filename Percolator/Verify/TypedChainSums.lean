import Percolator.Verify.TypedChainComposition
import LeanSVM.Verify.ChainLegSum
namespace Percolator.Verify.TypedChainSums
open LeanSVM LeanSVM.Verify LeanSVM.Verify.ChainLegSum Percolator TypedChainComposition
def PortfolioAt (progId dexKey : Pubkey) (db : AccountDb) (key : Pubkey) (a : ChainAcct) : Prop :=
  db.accts key = some a ∧ IsPflAcct progId a ∧ (pflOf a).dex = dexKey
def MarketAt (progId dexKey : Pubkey) (db : AccountDb) (key : Pubkey) (a : ChainAcct) : Prop :=
  db.accts key = some a ∧ IsMktAcct progId a ∧ (mktOf a).dex = dexKey
def portfolioCredit (a : ChainAcct) : Nat := (pflOf a).capital.toNat + (pflOf a).totalLockedMm.toNat
def marketCredit (a : ChainAcct) : Nat :=
  (mktOf a).insurance.toNat + (mktOf a).buffer.toNat + (mktOf a).rewardAccrued.toNat
def dexMarketCredit (d : Dex) : Nat := d.totalInsurance.toNat + d.totalBuffer.toNat + d.totalRewards.toNat
open Classical in
private noncomputable def accountCreditAt (live : ChainAcct → Prop) (credit : ChainAcct → Nat)
    (db : AccountDb) (key : Pubkey) : Nat :=
  match db.accts key with | some a => if live a then credit a else 0 | none => 0
noncomputable def portfolioCreditAt (p d : Pubkey) : AccountDb → Pubkey → Nat :=
  accountCreditAt (fun a => IsPflAcct p a ∧ (pflOf a).dex = d) portfolioCredit
noncomputable def marketCreditAt (p d : Pubkey) : AccountDb → Pubkey → Nat :=
  accountCreditAt (fun a => IsMktAcct p a ∧ (mktOf a).dex = d) marketCredit
def TypedChainBucketSumsConserved (progId : Pubkey) (db : AccountDb) (dexKey : Pubkey) : Prop :=
  ∃ keys : List Pubkey, keys.Nodup ∧ (∀ k a, PortfolioAt progId dexKey db k a → k ∈ keys) ∧
    (∀ k a, MarketAt progId dexKey db k a → k ∈ keys) ∧
    sumListMap (portfolioCreditAt progId dexKey db) keys = (dexOf (db.acctOrEmpty dexKey)).totalCapital.toNat ∧
    sumListMap (marketCreditAt progId dexKey db) keys = dexMarketCredit (dexOf (db.acctOrEmpty dexKey))
def TypedChainFullInvAt (progId vaultKey : Pubkey) (db : AccountDb) (dexKey : Pubkey) : Prop :=
  TypedChainGlobalInvAt progId vaultKey db dexKey ∧ TypedChainBucketSumsConserved progId db dexKey
theorem TypedChainBucketSumsConserved.portfolio_le_totalCapital {p d key : Pubkey} {db : AccountDb}
    {a : ChainAcct} (h : TypedChainBucketSumsConserved p db d) (live : PortfolioAt p d db key a) :
    portfolioCredit a ≤ (dexOf (db.acctOrEmpty d)).totalCapital.toNat := by
  obtain ⟨keys, _, hC, _, hSum, _⟩ := h
  have bound := sumListMap_mem_le (portfolioCreditAt p d db) keys (hC key a live)
  rw [hSum, portfolioCreditAt, accountCreditAt, live.1] at bound
  simpa only [ite_eq_left live.2] using bound
theorem TypedChainBucketSumsConserved.portfolio_credit_zero {p d key : Pubkey} {db : AccountDb}
    {a : ChainAcct} (h : TypedChainBucketSumsConserved p db d) (live : PortfolioAt p d db key a)
    (hZero : (dexOf (db.acctOrEmpty d)).totalCapital = 0) : portfolioCredit a = 0 :=
  Nat.eq_zero_of_le_zero (by simpa [hZero] using h.portfolio_le_totalCapital live)
theorem TypedChainFullInvAt.portfolio_le_vault {p v d key : Pubkey} {db : AccountDb} {a : ChainAcct}
    (h : TypedChainFullInvAt p v db d) (live : PortfolioAt p d db key a) :
    portfolioCredit a ≤ (db.acctOrEmpty v).splAmount.toNat := by
  have hB := h.2.portfolio_le_totalCapital live
  obtain ⟨dex, vault, hD, _, _, hBk, hV, _, _, _, _, hBacked, _, _⟩ := h.1
  simp only [DexBucketsConserved, Chain.acctOrEmpty, hD, hV] at hBk hB ⊢
  change portfolioCredit a ≤ (dexOf dex).totalCapital.toNat at hB
  change portfolioCredit a ≤ vault.splAmount.toNat
  omega
theorem TypedChainBucketSumsConserved.of_empty {p d : Pubkey} {db : AccountDb}
    (hP : ∀ k a, ¬ PortfolioAt p d db k a) (hM : ∀ k a, ¬ MarketAt p d db k a)
    (hCapital : (dexOf (db.acctOrEmpty d)).totalCapital = 0)
    (hMarket : dexMarketCredit (dexOf (db.acctOrEmpty d)) = 0) : TypedChainBucketSumsConserved p db d :=
  ⟨[], List.nodup_nil, fun k a l => (hP k a l).elim, fun k a l => (hM k a l).elim,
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
    {live : ChainAcct → Prop} {credit : ChainAcct → Nat}
    (hOwned : ∀ a, live a → a.owner = w.progId ∧ byteArrayReadU32 a.data 0 ≠ 0)
    (hLive : ∀ a lam, live {a with lamports := lam} ↔ live a)
    (hCredit : ∀ a lam, credit {a with lamports := lam} = credit a) :
    accountCreditAt live credit post key = accountCreditAt live credit db key := by
  by_cases hPre : ∃ a, db.accts key = some a ∧ live a
  · obtain ⟨a, ha, hl⟩ := hPre
    obtain ⟨lam, _, ha'⟩ := ProgramAgaveStep.externalTx_preserves_progOwned hNe hExt ha (hOwned a hl).1
    simp only [accountCreditAt, ha, ha', ite_eq_left hl, ite_eq_left ((hLive a lam).mpr hl), hCredit]
  · have eq0 (s : AccountDb) (h0 : ∀ a, s.accts key = some a → ¬ live a) : accountCreditAt live credit s key = 0 := by
      cases ha : s.accts key
      · simp [accountCreditAt, ha]
      · simp [accountCreditAt, ha, ite_eq_right (h0 _ ha)]
    rw [eq0 post fun a ha hl =>
        let ⟨a0, lam, ha0, _, eq⟩ := ext_backtrack hNe hExt ha (hOwned a hl).1 (hOwned a hl).2
        hPre ⟨a0, ha0, (hLive a0 lam).mp (eq ▸ hl)⟩,
      eq0 db fun a ha hl => hPre ⟨a, ha, hl⟩]
theorem TypedChainFullInvAt.of_external {w : TypedWorld} {ext : Pubkey} {db post : AccountDb}
    (h : TypedChainFullInvAt w.progId w.vaultKey db w.dexKey) (hNe : ext ≠ w.progId)
    (hExt : AgaveExternalIxStep ext w.isOffCurve (fun k => k = w.vaultKey) w.allowedSigners db post) :
    TypedChainFullInvAt w.progId w.vaultKey post w.dexKey := by
  obtain ⟨keys, hKeys, hP, hM, hPSum, hMSum⟩ := h.2
  obtain ⟨dex, _, hDex, hOwned, _⟩ := h.1
  obtain ⟨_, _, hDex'⟩ := ProgramAgaveStep.externalTx_preserves_progOwned hNe hExt hDex hOwned.1
  have own {a : ChainAcct} (hl : a.owner = w.progId) (hm : byteArrayReadU32 a.data 0 ≠ 0) := And.intro hl hm
  have pOwn (a : ChainAcct) (ha : IsPflAcct w.progId a ∧ (pflOf a).dex = w.dexKey) :=
    own ha.1.1 fun e => absurd (ha.1.2.2.symm.trans e) (by decide)
  have mOwn (a : ChainAcct) (ha : IsMktAcct w.progId a ∧ (mktOf a).dex = w.dexKey) :=
    own ha.1.1 fun e => absurd (ha.1.2.2.symm.trans e) (by decide)
  have hDexEq : dexOf (post.acctOrEmpty w.dexKey) = dexOf (db.acctOrEmpty w.dexKey) := by
    simp only [Chain.acctOrEmpty, hDex', hDex]
    rfl
  refine ⟨(stepFacts_of_external hNe hExt h.1).1, keys, hKeys, ?_, ?_,
    hDexEq ▸ hPSum ▸ sumListMap_congr _ _ keys fun _ _ =>
      accountCreditAt_external hNe hExt pOwn (fun _ _ => Iff.rfl) (fun _ _ => rfl),
    hDexEq ▸ hMSum ▸ sumListMap_congr _ _ keys fun _ _ =>
      accountCreditAt_external hNe hExt mOwn (fun _ _ => Iff.rfl) (fun _ _ => rfl)⟩
  · intro k a ha
    obtain ⟨a0, _, ha0, _, rfl⟩ := ext_backtrack hNe hExt ha.1 (pOwn a ha.2).1 (pOwn a ha.2).2
    exact hP k a0 ⟨ha0, ha.2⟩
  · intro k a ha
    obtain ⟨a0, _, ha0, _, rfl⟩ := ext_backtrack hNe hExt ha.1 (mOwn a ha.2).1 (mOwn a ha.2).2
    exact hM k a0 ⟨ha0, ha.2⟩
end Percolator.Verify.TypedChainSums
