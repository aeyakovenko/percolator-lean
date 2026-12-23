import WdMeetS
import LongS
set_option autoImplicit false
namespace Percolator.Insurance.Proofs.WithdrawPromises
open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.CallRecord LeanSVM.Verify.VerifiedHandler
open LeanSVM.Verify.DslMultiWrite LeanSVM.Verify.DslPdaExt LeanSVM.Verify.DslPubkeyQuery LeanSVM.Verify.DslBoundCpiExt
open LeanSVM.Verify.ConstructiveChainAuto
open Percolator Percolator.InsuranceModule Percolator.InsuranceModule.Rec Percolator.Insurance.Audit
open Percolator.Core.Rec (Market)
open WithdrawConditions

variable {kind : PoolKind} (d : Audit.Withdraw kind)

theorem cash_eq : (view d).cash.toNat = d.cash := by
  cases kind <;> rfl

theorem pay_eq : pay (view d) = d.payout := by
  unfold pay part most Audit.Withdraw.payout
  rw [cash_eq]
  by_cases none : d.pool.before.withdrawDelaySlots = 0
  · rw [ite_eq_left (show (view d).delay = 0 from none), ite_eq_right (fun waits => waits none)]
    rfl
  · rw [ite_eq_right (show (view d).delay ≠ 0 from none), ite_eq_left (show d.waits from none)]
    rfl

theorem fine_iff : Fine (view d) d.c.slot ↔ d.Due ∧ 0 < d.least ∧ d.least ≤ d.payout := by
  unfold Fine
  rw [pay_eq]
  constructor
  · rintro ⟨some_, least, held, total, cool, wait, enough⟩
    exact ⟨⟨some_, held, total, cool, wait⟩, least, enough⟩
  · rintro ⟨⟨some_, held, total, cool, wait⟩, least, enough⟩
    exact ⟨some_, least, held, total, cool, wait, enough⟩

/-- What the program checks is what the promise says. -/
theorem allowed_iff : (d.Meets { withdraw kind d.c.slot with } ∧ (withdrawGate kind).matchesPda d.inputs = true ∧
    17 ≤ d.ix.size) ↔ d.Allowed := by
  constructor
  · rintro ⟨⟨count, distinct, sat, v, new, read, computed⟩, gate, long⟩
    obtain ⟨⟨poolW, pool⟩, ⟨receiptW, receipt⟩, signed, dexW, ⟨mktW, mkt⟩, destW, vaultW⟩ := (specs_iff d).mp sat
    obtain ⟨other, kinds, dex, market, mint, core, id, ofPool, owner, token, rfl⟩ := (reads_iff d v).mp read
    obtain ⟨due, least, enough⟩ := (fine_iff d).mp ((compute_iff kind d.c.slot _ _ new).mp computed).1
    exact ⟨⟨count, long, distinct, signed, ⟨receipt, ofPool, owner, pool, market, dex, mint, core, other, kinds,
      (gate_iff d pool.2.1 market).mp gate⟩, ⟨poolW, receiptW, dexW, mktW, destW, vaultW⟩, token⟩,
      ⟨mkt, id.symm⟩, due, least, enough⟩
  · rintro ⟨⟨count, long, distinct, signed, ⟨receipt, ofPool, owner, pool, market, dex, mint, core, other, kinds, gate⟩,
      ⟨poolW, receiptW, dexW, mktW, destW, vaultW⟩, token⟩, ⟨mkt, id⟩, due, least, enough⟩
    exact ⟨⟨count, distinct, (specs_iff d).mpr ⟨⟨poolW, pool⟩, ⟨receiptW, receipt⟩, signed, dexW, ⟨mktW, mkt⟩, destW,
      vaultW⟩, view d, outOf (view d), (reads_iff d _).mpr ⟨other, kinds, dex, market, mint, core, id.symm, ofPool, owner,
      token, rfl⟩, (compute_iff kind d.c.slot _ _ _).mpr ⟨(fine_iff d).mpr ⟨due, least, enough⟩, rfl⟩⟩,
      (gate_iff d pool.2.1 market).mpr gate, long⟩

theorem room (kind : PoolKind) : STACK_MEM_LO.toNat + (withdrawCpi kind).ixReserve.toNat +
    (withdrawCpi kind).reserve.toNat + 344 ≤ STACK_MEM_HI.toNat := by
  cases kind <;> decide

/-- Everything that a success says. -/
theorem did (ok : d.ok) : d.Allowed ∧ d.CallMade { withdraw kind d.c.slot with } (withdrawCpi kind)
    (fun _ _ _ => true) (view d) (outOf (view d)) := by
  obtain ⟨met, gate, made⟩ := d.met_signed (withdraw kind) table (row kind) (safe kind _) (bounded kind _) (sized kind)
    ok (room := room kind)
  have long : 17 ≤ d.ix.size := d.signed_long (withdraw kind) table (row kind) ok
  have may := (allowed_iff d).mp ⟨met, gate, long⟩
  refine ⟨may, ?_⟩
  obtain ⟨_, _, _, v, new, read, computed⟩ := met
  have is := (reads_iff d v).mp read
  obtain rfl : view d = v := is.2.2.2.2.2.2.2.2.2.2
  obtain rfl : outOf (view d) = new := ((compute_iff kind d.c.slot _ _ new).mp computed).2
  exact (made _ _ read computed).1

theorem data_eq : ((withdrawCpi kind).data (view d) d.c.slot (outOf (view d))).toBytes = d.request := by
  unfold Audit.Withdraw.request
  rw [← pay_eq]
  rfl

theorem works_if (may : d.Allowed) (accepts : d.CoreAccepts) : d.ok := by
  obtain ⟨met, gate, long⟩ := (allowed_iff d).mpr may
  obtain ⟨plain, asks⟩ := accepts
  obtain ⟨⟨_, _, _, _, ⟨receipt, _, _, pool, _, _, _, core, _⟩, ⟨_, _, dexW, mktW, destW, vaultW⟩, _⟩, _⟩ := may
  have inPool (off width : Nat) (within : off + width ≤ Pool.size.toNat) :
      off + width ≤ (UInt64.ofNat (d.c.acctOrEmpty (d.key InsuranceModule.Withdraw.pool)).data.size).toNat := by
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (size_small d _)]
    exact Nat.le_trans within (Nat.le_of_eq pool.2.2.1.symm)
  have count : d.metas.length = InsuranceModule.Withdraw.count := met.count
  have distinct := met.distinct
  refine d.meets_signed (withdraw kind) table (row kind) (safe kind _) (bounded kind _) (sized kind) (by dsl_each decide)
    long met ?_ gate ?_ (room := room kind) (inside := ?_)
  · exact ⟨⟨trivial, trivial, inPool 8 8 (by decide), inPool 152 8 (by decide), inPool 4 1 (by decide)⟩, trivial⟩
  · intro v new read computed _
    obtain rfl : view d = v := ((reads_iff d v).mp read).2.2.2.2.2.2.2.2.2.2
    obtain rfl : outOf (view d) = new := ((compute_iff kind d.c.slot _ _ new).mp computed).2
    have target : TargetKey.eval d.inputs (withdrawCpi kind).target = d.core.key := core
    refine ⟨⟨target.symm, ?_, fun e listed writes => ?_, fun e listed signs => ?_⟩, fun c₁ wrote => ?_⟩
    · change [d.key 3, d.key 4, d.key 0, d.key 5, d.key 6, d.key 7, d.key 8].Nodup
      have different (i j : Fin 10) (other : i ≠ j) : d.key i ≠ d.key j := d.apart_of_distinct count distinct other
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, not_false_eq_true,
        List.nodup_nil, and_true]
      refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩
      all_goals exact different _ _ (by decide)
    · change e ∈ [((3 : Fin 10), true, false), (4, true, false), (0, false, true), (5, true, false),
        (6, false, false), (7, true, false), (8, false, false)] at listed
      simp only [List.mem_cons, List.not_mem_nil, or_false] at listed
      obtain rfl | rfl | rfl | rfl | rfl | rfl | rfl := listed
      · exact ⟨dexW, plain _ (.head _)⟩
      · exact ⟨mktW, plain _ (.tail _ (.head _))⟩
      · cases writes
      · exact ⟨destW, plain _ (.tail _ (.tail _ (.head _)))⟩
      · cases writes
      · exact ⟨vaultW, plain _ (.tail _ (.tail _ (.tail _ (.head _))))⟩
      · cases writes
    · change e ∈ [((3 : Fin 10), true, false), (4, true, false), (0, false, true), (5, true, false),
        (6, false, false), (7, true, false), (8, false, false)] at listed
      simp only [List.mem_cons, List.not_mem_nil, or_false] at listed
      obtain rfl | rfl | rfl | rfl | rfl | rfl | rfl := listed
      · cases signs
      · cases signs
      · exact .head _
      · cases signs
      · cases signs
      · cases signs
      · cases signs
    · rw [target]
      rw [data_eq]
      have writes : (d.writes { withdraw kind d.c.slot with } (view d) (outOf (view d))).map Prod.fst =
          [d.pool.key, d.receipt.key] := rfl
      have others (k : Pubkey) (a : k ≠ d.pool.key) (b : k ≠ d.receipt.key) :
          c₁.acctOrEmpty k = d.c.acctOrEmpty k := by
        refine wrote.others k ?_
        rw [writes]
        simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
        exact ⟨a, b⟩
      refine asks c₁ others fun k => ?_
      by_cases listed : k ∈ (d.writes { withdraw kind d.c.slot with } (view d) (outOf (view d))).map Prod.fst
      · obtain ⟨p, member, rfl⟩ := List.mem_map.mp listed
        cases get : d.c.accts p.1 with
        | none =>
          have live : (d.c.acctOrEmpty p.1).lamports ≠ 0 := by
            rw [writes] at listed
            simp only [List.mem_cons, List.not_mem_nil, or_false] at listed
            rcases listed with is | is
            · rw [is]
              exact pool.1
            · rw [is]
              exact receipt.1
          exact absurd (by rw [Chain.acctOrEmpty, get]) live
        | some a =>
          unfold Chain.acctOrEmpty
          rw [wrote.written p member a get, get]
          exact ⟨rfl, (congrArg ByteArray.size (DslLifecycle.contract_words_apply_data ..)).trans
            (DslLifecycle.applyWordsBytes_size _ _)⟩
      · rw [wrote.others k listed]
        exact ⟨rfl, rfl⟩
  · exact inPool 24 32 (by decide)

end Percolator.Insurance.Proofs.WithdrawPromises
