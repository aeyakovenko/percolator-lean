import DepositCondH
set_option autoImplicit false
namespace Percolator.Insurance.New.DepositProof
open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.CallRecord LeanSVM.Verify.VerifiedHandler
open LeanSVM.Verify.DslMultiWrite LeanSVM.Verify.DslBoundCpiExt LeanSVM.Verify.ConstructiveChainAuto
open Percolator Percolator.InsuranceModule Percolator.InsuranceModule.Rec
open Percolator.Core.Rec (Market)

variable (d : Deposit)

/-- What the handler commits. -/
def plan : DepositPlan := ⟨UInt64.ofNat d.minted, UInt64.ofNat d.newTotal,
  UInt64.ofNat (d.receipt.before.shares.toNat + d.minted)⟩

theorem size_small (i : Fin 10) : (d.c.acctOrEmpty (d.key i)).data.size < 2 ^ 64 := by
  have := d.fits.2.1 (d.metas[i.val]'(Nat.lt_of_lt_of_le i.isLt d.enough)) (List.getElem_mem _)
  exact Nat.lt_of_le_of_lt (Nat.le_add_right _ _) this

theorem specs_iff : (∀ p ∈ (depositH d.c.slot).specs, p.2.Sat d.inputs p.1) ↔
    (d.pool.writable ∧ IsRecord d.pool.old d.pid Pool.size Pool.marker) ∧
    (d.receipt.writable ∧ d.receipt.old.lamports ≠ 0 ∧ d.receipt.old.owner = d.pid ∧
      Receipt.size ≤ UInt64.ofNat d.receipt.old.data.size) ∧ d.owner.signed ∧ d.dex.writable ∧
    (d.mkt.writable ∧ d.mkt.old.lamports ≠ 0 ∧ d.mkt.old.owner = d.core.key ∧
      Market.size.toNat ≤ d.mkt.old.data.size ∧ byteArrayReadU32 d.mkt.old.data 0 = Market.marker) ∧
    d.src.writable ∧ d.vault.writable := by
  have receipt : AccountSpec.Sat d.inputs InsuranceModule.Deposit.receipt
      { writable := true, owner := .program, minSize := Receipt.size } ↔
      d.receipt.writable ∧ d.receipt.old.lamports ≠ 0 ∧ d.receipt.old.owner = d.pid ∧
        Receipt.size ≤ UInt64.ofNat d.receipt.old.data.size := by
    constructor
    · exact fun s => ⟨s.writable rfl, s.lamports rfl, s.owner, s.minSize (by decide)⟩
    · rintro ⟨writes, live, owned, long⟩
      exact ⟨fun _ => writes, nofun, owned, fun _ => long, nofun, nofun, fun _ => live, nofun⟩
  spec_facts [depositH, Pool.account, Pool.accountOf]
  rw [d.sat_foreign _ _ _ _ _ _ (by decide), receipt]
  simp only [true_implies]
  exact Iff.rfl

theorem size_iff : UInt64.ofNat d.receipt.old.data.size = Receipt.size ↔
    d.receipt.old.data.size = Receipt.size.toNat := by
  have small := nat (size_small d InsuranceModule.Deposit.receipt)
  change (UInt64.ofNat d.receipt.old.data.size).toNat = d.receipt.old.data.size at small
  rw [← UInt64.toNat_inj, small]

theorem allowed_iff : (d.Meets (depositH d.c.slot) ∧ 17 ≤ d.ix.size) ↔ d.Allowed := by
  constructor
  · rintro ⟨⟨count, distinct, sat, v, b, read, computed⟩, long⟩
    obtain ⟨⟨poolW, pool⟩, ⟨receiptW, live, owned, _⟩, signed, dexW, ⟨mktW, mktLive, mktOwned, mktSize, mktTag⟩, srcW,
      vaultW⟩ := (specs_iff d).mp sat
    obtain ⟨core, other, dex, market, mint, id, active, token, front, size, use, _, rfl⟩ := (reads_iff d v).mp read
    obtain ⟨some_, least, total, shares, _⟩ := (price_iff d b).mp computed
    exact ⟨⟨count, long, distinct, signed, ⟨live, owned, (size_iff d).mp size⟩, use,
      ⟨pool, dex, market, mint, core, other⟩, ⟨poolW, receiptW, dexW, mktW, srcW, vaultW⟩, token⟩,
      ⟨mktLive, ⟨mktOwned.trans core.symm, mktSize, mktTag, id⟩, active, front⟩, some_, least, total, shares⟩
  · rintro ⟨⟨count, long, distinct, signed, ⟨live, owned, size⟩, use, ⟨pool, dex, market, mint, core, other⟩,
      ⟨poolW, receiptW, dexW, mktW, srcW, vaultW⟩, token⟩, ⟨mktLive, ⟨mktOwned, mktSize, mktTag, id⟩, active, front⟩,
      some_, least, total, shares⟩
    have size' := (size_iff d).mpr size
    refine ⟨⟨count, distinct, (specs_iff d).mpr ⟨⟨poolW, pool⟩, ⟨receiptW, live, owned, ?_⟩, signed, dexW,
      ⟨mktW, mktLive, mktOwned.trans core, mktSize, mktTag⟩, srcW, vaultW⟩, view d, plan d, (reads_iff d _).mpr ⟨core, other, dex,
      market, mint, id, active, token, front, size', use, ?_, rfl⟩, (price_iff d _).mpr
      ⟨some_, least, total, shares, rfl⟩⟩, long⟩
    · rw [size']
      exact UInt64.le_refl _
    · rw [UInt64.lt_iff_toNat_lt]
      change 0 < d.amount
      unfold Deposit.minted at some_
      split at some_
      · omega
      · refine Nat.pos_of_ne_zero fun e => ?_
        rw [e, Nat.zero_mul, Nat.zero_div] at some_
        exact Nat.lt_irrefl 0 some_

theorem data_eq : (depositCpi.data (view d) d.c.slot (plan d)).toBytes = d.request := by
  have op (k : UInt8) : poolDepositOp k = if k = 0 then 8 else 24 := by
    unfold poolDepositOp
    split
    · next h => exact (ite_eq_left (beq_iff_eq.mp h)).symm
    · next h => exact (ite_eq_right fun e => h (beq_iff_eq.mpr e)).symm
  unfold Deposit.request
  rw [← op]
  rfl

/-- Everything that a success says. -/
theorem did (ok : d.ok) : d.Allowed ∧ d.CallMade (depositH d.c.slot) depositCpi (fun _ _ _ => true) (view d) (plan d) := by
  have long : 17 ≤ d.ix.size := by
    obtain ⟨_, ran⟩ := RanCalling.exactly d.fits (d.ran_routed (Attempt.Routes.of_rows tableD row (by decide)) ok)
      (by decide)
    obtain ⟨_, _, same, stack, now, _, silent, _, _, _, _, _, _, run, _, _⟩ := ran
    obtain ⟨_, _, _, _, _, _, long, _⟩ := Handler.ran_from depositH (safe _) (bounded _) d.fits same stack now silent run
    exact long
  obtain ⟨met, made⟩ := d.met_calls depositH tableD row (safe _) (bounded _) sized
    (when_ := fun _ _ _ => true) (fun _ _ _ _ => rfl) ok
  refine ⟨(allowed_iff d).mp ⟨met, long⟩, ?_⟩
  obtain ⟨_, _, _, v, b, read, computed⟩ := met
  obtain rfl : view d = v := ((reads_iff d v).mp read).2.2.2.2.2.2.2.2.2.2.2.2
  obtain rfl : b = plan d := ((price_iff d b).mp computed).2.2.2.2
  exact made _ _ read computed

theorem works_if (may : d.Allowed) (accepts : d.CoreAccepts) : d.ok := by
  obtain ⟨met, long⟩ := (allowed_iff d).mpr may
  obtain ⟨plain, asks⟩ := accepts
  obtain ⟨⟨_, _, _, signed, ⟨live, _, _⟩, _, ⟨pool, _, _, _, core, _⟩, ⟨_, _, dexW, mktW, srcW, vaultW⟩, _⟩, _⟩ := may
  have count : d.metas.length = InsuranceModule.Deposit.count := met.count
  have distinct := met.distinct
  refine d.meets_calls depositH tableD row (safe _) (bounded _) sized (when_ := fun _ _ _ => true)
    (fun _ _ _ _ => rfl) (fun _ _ _ => rfl) (show ∀ p ∈ (depositH 0).distinct, p.1 ≠ p.2 by decide) long met ?_
    (inside := ?_)
  · intro v new read computed _
    obtain rfl : view d = v := ((reads_iff d v).mp read).2.2.2.2.2.2.2.2.2.2.2.2
    obtain rfl : new = plan d := ((price_iff d new).mp computed).2.2.2.2
    have target : TargetKey.eval d.inputs depositCpi.target = d.core.key := core
    have entries : (depositCpi.entries (view d) d.c.slot (plan d)).list = [((3 : Fin 10), true, false),
      (4, true, false), (2, false, true), (5, true, false), (6, false, false), (7, true, false), (8, false, false)] := rfl
    refine ⟨⟨target.symm, ?_, fun e listed writes => ?_, fun e listed signs => ?_⟩, fun c₁ wrote => ?_⟩
    · change [d.key 3, d.key 4, d.key 2, d.key 5, d.key 6, d.key 7, d.key 8].Nodup
      have different (i j : Fin 10) (other : i ≠ j) : d.key i ≠ d.key j := d.apart_of_distinct count distinct other
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, not_false_eq_true,
        List.nodup_nil, and_true]
      refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩
      all_goals exact different _ _ (by decide)
    · rw [entries] at listed
      simp only [List.mem_cons, List.not_mem_nil, or_false] at listed
      obtain rfl | rfl | rfl | rfl | rfl | rfl | rfl := listed
      · exact ⟨dexW, plain _ (.head _)⟩
      · exact ⟨mktW, plain _ (.tail _ (.head _))⟩
      · cases writes
      · exact ⟨srcW, plain _ (.tail _ (.tail _ (.head _)))⟩
      · cases writes
      · exact ⟨vaultW, plain _ (.tail _ (.tail _ (.tail _ (.head _))))⟩
      · cases writes
    · rw [entries] at listed
      simp only [List.mem_cons, List.not_mem_nil, or_false] at listed
      obtain rfl | rfl | rfl | rfl | rfl | rfl | rfl := listed
      · cases signs
      · cases signs
      · exact signed
      · cases signs
      · cases signs
      · cases signs
      · cases signs
    · rw [target, data_eq]
      have writes : (d.writes (depositH d.c.slot) (view d) (plan d)).map Prod.fst = [d.pool.key, d.receipt.key] := rfl
      have others (k : Pubkey) (a : k ≠ d.pool.key) (b : k ≠ d.receipt.key) :
          c₁.acctOrEmpty k = d.c.acctOrEmpty k := by
        refine wrote.others k ?_
        rw [writes]
        simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
        exact ⟨a, b⟩
      refine asks c₁ others fun k => ?_
      by_cases listed : k ∈ (d.writes (depositH d.c.slot) (view d) (plan d)).map Prod.fst
      · obtain ⟨p, member, rfl⟩ := List.mem_map.mp listed
        cases get : d.c.accts p.1 with
        | none =>
          have live' : (d.c.acctOrEmpty p.1).lamports ≠ 0 := by
            rw [writes] at listed
            simp only [List.mem_cons, List.not_mem_nil, or_false] at listed
            rcases listed with is | is
            · rw [is]
              exact pool.1
            · rw [is]
              exact live
          exact absurd (by rw [Chain.acctOrEmpty, get]) live'
        | some a =>
          unfold Chain.acctOrEmpty
          rw [wrote.written p member a get, get]
          exact ⟨rfl, (congrArg ByteArray.size (DslLifecycle.contract_words_apply_data ..)).trans
            (DslLifecycle.applyWordsBytes_size _ _)⟩
      · rw [wrote.others k listed]
        exact ⟨rfl, rfl⟩
  · change 24 + 32 ≤ (UInt64.ofNat (d.c.acctOrEmpty (d.key InsuranceModule.Deposit.pool)).data.size).toNat
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (size_small d _)]
    exact Nat.le_trans (by decide) (Nat.le_of_eq pool.2.2.1.symm)

theorem only_and_always : Deposit.OnlyAndAlwaysIfAllowed :=
  ⟨Attempt.exactlyOf (inner := Handler.entry depositH LeanSVM.getClockSlot PErr.aliasedAccounts)
      (tooMany := Err.invalidArgument) fun d ok => d.row tableD row ok (by decide),
    fun d => ⟨fun ok => (did d ok).1, works_if d⟩⟩
end Percolator.Insurance.New.DepositProof
