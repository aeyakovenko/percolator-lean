import Percolator.Core.Proofs.DeadSideClear

/-!
# A market without contracts opens again (3): one holder, in at most two calls
-/
set_option autoImplicit false

namespace Percolator.Core.Proofs.DeadSideEnds
open LeanSVM LeanSVM.Verify Percolator Percolator.Core
open Percolator.Core.Audit Percolator.Core.Audit.Positions Percolator.Core.Audit.Exact
open Percolator.Core.Audit.Exit (Unsigned OthersAreYoung lossNow NoContracts UnitHolders Reopened WindsDown
  MarketOpensAgain)
open Percolator.Core.Audit.PortfolioText (Call)
open Percolator.Core.Proofs.Exit

theorem ix_small (op : UInt8) : (⟨#[op]⟩ : ByteArray).size ≤ 2 := by
  simp_all only [ByteArray.size, Array.size, List.length_cons, List.length_nil, Nat.zero_add,
    Nat.reduceLeDiff]

theorem ix_long (op : UInt8) : (0 : UInt64).toNat < (⟨#[op]⟩ : ByteArray).size := by
  simp_all only [UInt64.toNat_zero, ByteArray.size, Array.size, List.length_cons, List.length_nil,
    Nat.zero_add, Nat.lt_add_one]

theorem ix_byte (op : UInt8) : byteArrayRead ⟨#[op]⟩ 0 = op := by
  simp_all only [byteArrayRead]
  rfl

def settleCall {c : Chain} {pid dex vault p : Pubkey} (h : Holder c pid dex vault p) (op : UInt8) : Call op :=
  h.call op ⟨#[op]⟩ (ix_small op) (ix_long op) (ix_byte op)

theorem settle_keys {c : Chain} {pid dex vault p : Pubkey} (h : Holder c pid dex vault p) (op : UInt8) :
    (settleCall h op).markets.map (·.key) = keysOf c p := by
  have h_lem := @List.map_map.{0, 0, 0}
  simp_all only [List.map_map, Function.comp_def, implies_true, Call.markets, Attempt.passed,
    Attempt.accountAt, settleCall, Holder.call, metasOf, writable, List.not_mem_nil,
    List.drop_succ_cons, List.drop, List.map_id_fun', id_eq]

theorem settle_rising {c : Chain} {pid dex vault p : Pubkey} (h : Holder c pid dex vault p) (op : UInt8) :
    ((settleCall h op).markets.map fun m => (marketAt c m.key).marketId.toNat).Pairwise (· < ·) := by
  have keys : (settleCall h op).markets.map (·.key) = keysOf c p :=
    by
    have h_lem := @settle_keys
    have h_lem_1 := @List.map_map.{0, 0, 0}
    have fwd :
      List.map (fun (x : AttemptAccount Rec.Market) => x.key) (settleCall h op).markets =
        keysOf c p :=
      settle_keys h op
    simp_all only [List.map_map, implies_true]
  have h_use := h.rising
  have h_lem := @List.map_map.{0, 0, 0}
  simp_all only [List.map_map, implies_true]
  (grind [List.map_map])

theorem settle_up {c : Chain} {pid dex vault p : Pubkey} (h : Holder c pid dex vault p) (op : UInt8) :
    (settleCall h op).portfolio.writable ∧ ∀ m ∈ (settleCall h op).markets, m.writable := by
  have can_ : ∀ k, k = p ∨ k ∈ keysOf c p → metaIsWritable (metasOf c dex p) k = true :=
    by
    intro k
    intro _
    have h_lem := @List.mem_map.{0, 0}
    simp_all only [List.mem_map, implies_true, metaIsWritable, metasOf, writable, List.any_cons,
      Bool.and_false, Bool.and_true, List.any_map, Bool.false_or, Bool.or_eq_true, beq_iff_eq,
      List.any_eq_true, Function.comp_apply, exists_eq_right]
    (grind [metaIsWritable, metasOf, writable, settleCall, Holder.call, Attempt.passed,
        Attempt.account, Attempt.accountAt, List.drop])
  have h_use := can_
  have h_lem := @List.mem_map.{0, 0}
  simp_all only [metasOf, writable, forall_eq_or_imp, implies_true, and_self, List.mem_map,
    Call.portfolio, Attempt.account, Attempt.accountAt, PortfolioText.Accounts.count, settleCall,
    Holder.call, PortfolioText.Accounts.portfolio, Fin.isValue, Fin.val_one, List.getElem_cons_succ,
    List.getElem_cons_zero, List.not_mem_nil, Call.markets, Attempt.passed, List.drop_succ_cons,
    List.drop, List.map_map, Function.comp_apply, forall_exists_index, and_imp,
    forall_apply_eq_imp_iff₂]

theorem settle_pfl_key {c : Chain} {pid dex vault p : Pubkey} (h : Holder c pid dex vault p) (op : UInt8) :
    (settleCall h op).portfolio.key = p := by
  simp_all only [Call.portfolio, Attempt.account, Attempt.accountAt, settleCall, Holder.call,
    metasOf, writable, PortfolioText.Accounts.portfolio, Fin.isValue, Fin.val_one,
    List.getElem_cons_succ, List.getElem_cons_zero, List.not_mem_nil]

theorem settle_dex_key {c : Chain} {pid dex vault p : Pubkey} (h : Holder c pid dex vault p) (op : UInt8) :
    (settleCall h op).dex.key = dex := by
  simp_all only [Call.dex, Attempt.account, Attempt.accountAt, settleCall, Holder.call, metasOf,
    PortfolioText.Accounts.dex, Fin.isValue, Fin.val_zero, List.getElem_cons_zero, List.not_mem_nil]

theorem settle_ok_refresh {c : Chain} {pid dex vault p : Pubkey} (h : Holder c pid dex vault p)
    (healthy : ∀ l ∈ positions c p, ¬ (settleCall h IxOp.refreshLeg).Broke l) :
    (settleCall h IxOp.refreshLeg).ok := by
  have rc : (settleCall h IxOp.refreshLeg).c = c ∧ (settleCall h IxOp.refreshLeg).pid = pid :=
    by
    have h_lem := @Proofs.PortfolioWorkable.oneOfThemWorks
    simp_all only [settleCall, Holder.call, PortfolioText.OneOfThemWorks, forall_exists_index,
      and_imp, and_self]
  have keys : (settleCall h IxOp.refreshLeg).markets.map (·.key) = keysOf c p :=
    by
    have h_lem := @settle_keys
    have h_lem_1 := @Proofs.PortfolioWorkable.oneOfThemWorks
    simp_all only [PortfolioText.OneOfThemWorks, forall_exists_index, and_imp]
  have pk : (settleCall h IxOp.refreshLeg).portfolio.key = p :=
    by
    have h_lem := @settle_pfl_key
    have h_lem_1 := @Proofs.PortfolioWorkable.oneOfThemWorks
    simp_all only [PortfolioText.OneOfThemWorks, forall_exists_index, and_imp]
  have dk : (settleCall h IxOp.refreshLeg).dex.key = dex :=
    by
    have h_lem := @settle_dex_key
    have h_lem_1 := @Proofs.PortfolioWorkable.oneOfThemWorks
    simp_all only [PortfolioText.OneOfThemWorks, forall_exists_index, and_imp]
  have mine : (settleCall h IxOp.refreshLeg).mine = positions c p :=
    by
    have h_use := pk
    have h_use_1 := rc
    have h_lem := @Proofs.PortfolioWorkable.oneOfThemWorks
    simp_all only [and_self, PortfolioText.OneOfThemWorks, Call.mine, forall_exists_index, and_imp]
  have up :
    (settleCall h IxOp.refreshLeg).portfolio.writable ∧
      ∀ m ∈ (settleCall h IxOp.refreshLeg).markets, m.writable :=
    by
    have h_lem := @settle_up
    have h_lem_1 := @Proofs.PortfolioWorkable.oneOfThemWorks
    simp_all only [PortfolioText.OneOfThemWorks, forall_exists_index, and_imp, true_and]
    intro m a
    obtain ⟨left, right⟩ := rc
    (grind [settle_up, Proofs.PortfolioWorkable.oneOfThemWorks, Audit.PortfolioText.OneOfThemWorks])
  have rising :
    ((settleCall h IxOp.refreshLeg).markets.map fun m => (marketAt c m.key).marketId.toNat).Pairwise
      (· < ·) :=
    by
    have h_lem := @settle_rising
    have h_lem_1 := @Proofs.PortfolioWorkable.oneOfThemWorks
    simp_all only [PortfolioText.OneOfThemWorks, forall_exists_index, and_imp]
  have perm :
    ((settleCall h IxOp.refreshLeg).markets.map (·.key)).Perm
      ((settleCall h IxOp.refreshLeg).mine.map (·.market)) :=
    by
    have h_lem := @Holder.keys_perm
    have h_lem_1 := @Proofs.PortfolioWorkable.oneOfThemWorks
    simp_all only [PortfolioText.OneOfThemWorks, forall_exists_index, and_imp]
  have ix : (settleCall h IxOp.refreshLeg).ix = ⟨#[IxOp.refreshLeg]⟩ :=
    by
    have h_lem := @Proofs.PortfolioWorkable.oneOfThemWorks
    simp_all only [settleCall, Holder.call, and_self, PortfolioText.OneOfThemWorks,
      forall_exists_index, and_imp]
  have h_use := h.ready.sane
  have h_use_1 := h.ready.backed
  have h_use_2 := h.ready.few
  have h_use_3 := h.there
  have h_use_4 := h.is
  have h_lem := @Proofs.PortfolioWorkable.oneOfThemWorks
  simp_all only [PortfolioText.OneOfThemWorks, forall_exists_index, and_imp]
  obtain ⟨left, right⟩ := rc
  obtain ⟨left_1, right_1⟩ := up
  (grind [Proofs.PortfolioWorkable.oneOfThemWorks, Audit.PortfolioText.OneOfThemWorks])

theorem settle_ok_close {c : Chain} {pid dex vault p : Pubkey} (h : Holder c pid dex vault p)
    (can : Settles c p) (broke : ∃ l ∈ positions c p, (settleCall h IxOp.liquidate).Broke l) :
    (settleCall h IxOp.liquidate).ok := by
  have rc : (settleCall h IxOp.liquidate).c = c ∧ (settleCall h IxOp.liquidate).pid = pid :=
    by
    have h_lem := @Proofs.PortfolioWorkable.oneOfThemWorks
    simp_all only [Settles, settleCall, Holder.call, PortfolioText.OneOfThemWorks, Call.m,
      forall_exists_index, and_imp, and_self]
  have keys : (settleCall h IxOp.liquidate).markets.map (·.key) = keysOf c p :=
    by
    have h_lem := @settle_keys
    have h_lem_1 := @Proofs.PortfolioWorkable.oneOfThemWorks
    simp_all only [Settles, PortfolioText.OneOfThemWorks, Call.m, forall_exists_index, and_imp]
  have pk : (settleCall h IxOp.liquidate).portfolio.key = p :=
    by
    have h_lem := @settle_pfl_key
    have h_lem_1 := @Proofs.PortfolioWorkable.oneOfThemWorks
    simp_all only [Settles, PortfolioText.OneOfThemWorks, Call.m, forall_exists_index, and_imp]
  have dk : (settleCall h IxOp.liquidate).dex.key = dex :=
    by
    have h_lem := @settle_dex_key
    have h_lem_1 := @Proofs.PortfolioWorkable.oneOfThemWorks
    simp_all only [Settles, PortfolioText.OneOfThemWorks, Call.m, forall_exists_index, and_imp]
  have mine : (settleCall h IxOp.liquidate).mine = positions c p :=
    by
    have h_use := pk
    have h_use_1 := rc
    have h_lem := @Proofs.PortfolioWorkable.oneOfThemWorks
    simp_all only [Settles, and_self, PortfolioText.OneOfThemWorks, Call.mine, Call.m,
      forall_exists_index, and_imp]
  have up :
    (settleCall h IxOp.liquidate).portfolio.writable ∧
      ∀ m ∈ (settleCall h IxOp.liquidate).markets, m.writable :=
    by
    have h_lem := @settle_up
    have h_lem_1 := @Proofs.PortfolioWorkable.oneOfThemWorks
    simp_all only [Settles, PortfolioText.OneOfThemWorks, Call.m, forall_exists_index, and_imp,
      true_and]
    intro m a
    obtain ⟨w, h_1⟩ := broke
    obtain ⟨left, right⟩ := rc
    obtain ⟨left_1, right_1⟩ := h_1
    (grind [settle_up, Proofs.PortfolioWorkable.oneOfThemWorks, Audit.PortfolioText.OneOfThemWorks,
        Call.m, Settles])
  have rising :
    ((settleCall h IxOp.liquidate).markets.map fun m => (marketAt c m.key).marketId.toNat).Pairwise
      (· < ·) :=
    by
    have h_lem := @settle_rising
    have h_lem_1 := @Proofs.PortfolioWorkable.oneOfThemWorks
    simp_all only [Settles, PortfolioText.OneOfThemWorks, Call.m, forall_exists_index, and_imp]
  have perm :
    ((settleCall h IxOp.liquidate).markets.map (·.key)).Perm
      ((settleCall h IxOp.liquidate).mine.map (·.market)) :=
    by
    have h_lem := @Holder.keys_perm
    have h_lem_1 := @Proofs.PortfolioWorkable.oneOfThemWorks
    simp_all only [Settles, PortfolioText.OneOfThemWorks, Call.m, forall_exists_index, and_imp]
  have ix : (settleCall h IxOp.liquidate).ix = ⟨#[IxOp.liquidate]⟩ :=
    by
    have h_lem := @Proofs.PortfolioWorkable.oneOfThemWorks
    simp_all only [Settles, settleCall, Holder.call, and_self, PortfolioText.OneOfThemWorks, Call.m,
      forall_exists_index, and_imp]
  have notFlat : ∀ l ∈ positions c p, (settleCall h IxOp.liquidate).Broke l → l.side ≠ SIDE_FLAT :=
    by
    intro l
    intro _
    intro _
    have h_lem := @Exit.flat_not_broke
    have h_lem_1 := @Proofs.PortfolioWorkable.oneOfThemWorks
    simp_all only [Settles, PortfolioText.OneOfThemWorks, Call.m, forall_exists_index, and_imp,
      ne_eq]
    obtain ⟨w, h_1⟩ := broke
    obtain ⟨left, right⟩ := rc
    obtain ⟨left_1, right_1⟩ := up
    obtain ⟨left_2, right_2⟩ := h_1
    apply Not.intro
    intro a_2
    simp_all only
  have noRes :
    ∀ l ∈ positions c p, l.side ≠ SIDE_FLAT → (marketAt c l.market).status ≠ STATUS_RESOLVED :=
    by
    intro l
    intro _
    intro _
    have h_use := (h.ready.sane.2.1 p h.is).2.2.2
    have h_lem := @Proofs.PortfolioWorkable.oneOfThemWorks
    rename_i a a_1
    have fwd :
      MarketOf c pid dex l.market ∧
        l.marketId = (marketAt c l.market).marketId ∧
          (l.side ≠ SIDE_FLAT ∨ 0 < l.posPnl) ∧
            (l.side = SIDE_FLAT ∨ l.side = SIDE_LONG ∨ l.side = SIDE_SHORT) ∧
              (l.side = SIDE_FLAT ↔ l.rawBasis = 0) ∧
                (l.side ≠ SIDE_FLAT → (marketAt c l.market).status ≠ STATUS_RESOLVED) ∧
                  l.cachedMm.toNat ≤ 2 ^ 57 ∧ l.cachedIm.toNat ≤ 2 ^ 57 :=
      h_use l a
    simp_all only [Settles, ne_eq, Nat.reducePow, PortfolioText.OneOfThemWorks, Call.m,
      forall_exists_index, and_imp, not_false_eq_true, true_or, false_or, imp_self, and_self,
      and_true, true_and]
  have h_use := h.ready.sane
  have h_use_1 := h.ready.backed
  have h_use_2 := h.ready.few
  have h_use_3 := h.there
  have h_use_4 := h.is
  have h_use_5 := can
  have h_lem := @Proofs.PortfolioWorkable.oneOfThemWorks
  simp_all only [Settles, ne_eq, implies_true, PortfolioText.OneOfThemWorks, Call.m,
    forall_exists_index, and_imp]
  obtain ⟨w, h_1⟩ := broke
  obtain ⟨left, right⟩ := rc
  obtain ⟨left_1, right_1⟩ := up
  obtain ⟨left_2, right_2⟩ := h_1
  have fwd : ¬w.side = SIDE_FLAT := notFlat w left_2 right_2
  have fwd_1 : ¬(marketAt c w.market).status = STATUS_RESOLVED := noRes w left_2 fwd
  simp_all only [not_false_eq_true]
  (grind [Proofs.PortfolioWorkable.oneOfThemWorks, Audit.PortfolioText.OneOfThemWorks, Call.m,
      Settles])

theorem settle_stays_or_winds_close {c : Chain} {pid dex vault p mkt : Pubkey}
    (h : Holder c pid dex vault p) (can : Settles c p)
    (is : MarketOf c pid dex mkt) (none : NoContracts (marketAt c mkt))
    (broke : ∃ l ∈ positions c p, (settleCall h IxOp.liquidate).Broke l) :
    ∃ c', (∀ m c'', Unsigned pid c' m c'' → Unsigned pid c (m + 1) c'') ∧
      Ready c' pid dex vault ∧ Move c c' pid dex p ∧ Legs c' p ∧
      Headline.money c p ≤ Headline.money c' p + lossNow c p ∧
      (NoContracts (marketAt c' mkt) ∨ WindsDown c' mkt) := by
  have ok : (settleCall h IxOp.liquidate).ok :=
    by
    have h_lem := @settle_ok_close
    simp_all only [forall_exists_index, and_imp]
    obtain ⟨w, h_1⟩ := broke
    obtain ⟨left, right⟩ := h_1
    (grind [settle_ok_close])
  have keys : (settleCall h IxOp.liquidate).markets.map (·.key) = keysOf c p :=
    by
    have h_lem := @settle_keys
    simp_all only
  have moved :
    Ready (settleCall h IxOp.liquidate).after pid dex vault ∧
      Move c (settleCall h IxOp.liquidate).after pid dex p ∧
        Legs (settleCall h IxOp.liquidate).after p ∧
          Headline.money c p ≤ Headline.money (settleCall h IxOp.liquidate).after p + lossNow c p ∧
            ∀ mkt,
              MarketOf c pid dex mkt →
                (marketAt c mkt).status = STATUS_WINDDOWN →
                  Exit.Paid c (settleCall h IxOp.liquidate).after mkt p :=
    by
    have h_use :=
      Exit.moved Exit.keepsCounts h (settleCall h IxOp.liquidate) (.inr rfl) ok rfl rfl rfl rfl keys
    simp_all only [implies_true, and_self]
  have sw :
    NoContracts (marketAt (settleCall h IxOp.liquidate).after mkt) ∨
      WindsDown (settleCall h IxOp.liquidate).after mkt :=
    by
    have h_use :=
      stays_or_winds (settleCall h IxOp.liquidate) (.inr rfl) ⟨ok, h.ready.sane⟩ mkt is none
    simp_all only [settleCall, Holder.call]
  have h_use :
    ∀ {x_0 : Nat} {x_1 : Chain},
      Unsigned (settleCall h IxOp.liquidate).pid (Attempt.after (settleCall h IxOp.liquidate)) x_0
          x_1 →
        Unsigned (settleCall h IxOp.liquidate).pid (settleCall h IxOp.liquidate).c (x_0 + 1) x_1 :=
    Exit.of_call Percolator.Core.itself (settleCall h IxOp.liquidate) rfl ok
  obtain ⟨w, h_1⟩ := broke
  obtain ⟨left, right⟩ := moved
  obtain ⟨left_1, right_1⟩ := h_1
  obtain ⟨left_2, right⟩ := right
  obtain ⟨left_3, right⟩ := right
  obtain ⟨left_4, right⟩ := right
  (refine ⟨(settleCall h IxOp.liquidate).after, ?_⟩)
  simp_all only [and_self, and_true]
  intro m c'' a
  apply @h_use
  exact a

theorem settle_stays_or_winds_refresh {c : Chain} {pid dex vault p mkt : Pubkey}
    (h : Holder c pid dex vault p)
    (is : MarketOf c pid dex mkt) (none : NoContracts (marketAt c mkt))
    (healthy : ∀ l ∈ positions c p, ¬ (settleCall h IxOp.liquidate).Broke l) :
    ∃ c', (∀ m c'', Unsigned pid c' m c'' → Unsigned pid c (m + 1) c'') ∧
      Ready c' pid dex vault ∧ Move c c' pid dex p ∧ Legs c' p ∧
      Headline.money c p ≤ Headline.money c' p + lossNow c p ∧
      (NoContracts (marketAt c' mkt) ∨ WindsDown c' mkt) := by
  have healthy0 : ∀ l ∈ positions c p, ¬(settleCall h IxOp.refreshLeg).Broke l :=
    by
    intro l
    intro _
    have h_use :=
      Exit.broke_same (settleCall h IxOp.refreshLeg) (settleCall h IxOp.liquidate) rfl rfl
    rename_i a
    have fwd : ¬(settleCall h IxOp.liquidate).Broke l := healthy l a
    simp_all only [not_false_eq_true]
  have ok : (settleCall h IxOp.refreshLeg).ok :=
    by
    have h_lem := @settle_ok_refresh
    simp_all only [not_false_eq_true, implies_true]
  have keys : (settleCall h IxOp.refreshLeg).markets.map (·.key) = keysOf c p :=
    by
    have h_lem := @settle_keys
    simp_all only
  have moved :
    Ready (settleCall h IxOp.refreshLeg).after pid dex vault ∧
      Move c (settleCall h IxOp.refreshLeg).after pid dex p ∧
        Legs (settleCall h IxOp.refreshLeg).after p ∧
          Headline.money c p ≤ Headline.money (settleCall h IxOp.refreshLeg).after p + lossNow c p ∧
            ∀ mkt,
              MarketOf c pid dex mkt →
                (marketAt c mkt).status = STATUS_WINDDOWN →
                  Exit.Paid c (settleCall h IxOp.refreshLeg).after mkt p :=
    by
    have h_use :=
      Exit.moved Exit.keepsCounts h (settleCall h IxOp.refreshLeg) (.inl rfl) ok rfl rfl rfl rfl
        keys
    simp_all only [implies_true, and_self]
  have sw :
    NoContracts (marketAt (settleCall h IxOp.refreshLeg).after mkt) ∨
      WindsDown (settleCall h IxOp.refreshLeg).after mkt :=
    by
    have h_use :=
      stays_or_winds (settleCall h IxOp.refreshLeg) (.inl rfl) ⟨ok, h.ready.sane⟩ mkt is none
    simp_all only [settleCall, Holder.call]
  have h_use :
    ∀ {x_0 : Nat} {x_1 : Chain},
      Unsigned (settleCall h IxOp.refreshLeg).pid (Attempt.after (settleCall h IxOp.refreshLeg)) x_0
          x_1 →
        Unsigned (settleCall h IxOp.refreshLeg).pid (settleCall h IxOp.refreshLeg).c (x_0 + 1)
          x_1 :=
    Exit.of_call Percolator.Core.itself (settleCall h IxOp.refreshLeg) rfl ok
  obtain ⟨left, right⟩ := moved
  obtain ⟨left_1, right⟩ := right
  obtain ⟨left_2, right⟩ := right
  obtain ⟨left_3, right⟩ := right
  (refine ⟨(settleCall h IxOp.refreshLeg).after, ?_⟩)
  simp_all only [and_self, and_true]
  intro m c'' a
  apply @h_use
  exact a

theorem settle_stays_or_winds {c : Chain} {pid dex vault p mkt : Pubkey}
    (h : Holder c pid dex vault p) (can : Settles c p)
    (is : MarketOf c pid dex mkt) (none : NoContracts (marketAt c mkt)) :
    ∃ c', (∀ m c'', Unsigned pid c' m c'' → Unsigned pid c (m + 1) c'') ∧
      Ready c' pid dex vault ∧ Move c c' pid dex p ∧ Legs c' p ∧
      Headline.money c p ≤ Headline.money c' p + lossNow c p ∧
      (NoContracts (marketAt c' mkt) ∨ WindsDown c' mkt) := by
  by_cases h_case_68 : ∃ l ∈ positions c p, (settleCall h IxOp.liquidate).Broke l
  · have h_lem := @settle_stays_or_winds_close
    have h_lem_1 := @settle_stays_or_winds_refresh
    simp_all only [forall_exists_index, and_imp]
    obtain ⟨w, h_1⟩ := h_case_68
    obtain ⟨left, right⟩ := h_1
    (grind [settle_stays_or_winds_close, settle_stays_or_winds_refresh])
  · have h_lem := @settle_stays_or_winds_close
    have h_lem_1 := @settle_stays_or_winds_refresh
    simp_all only [not_exists, not_and, forall_exists_index, and_imp, not_false_eq_true,
      implies_true]

theorem one_holder_clear {c c1 : Chain} {pid dex vault p mkt : Pubkey} (h : Holder c pid dex vault p)
    (is : MarketOf c pid dex mkt) (path1 : ∀ m c'', Unsigned pid c1 m c'' → Unsigned pid c (m + 1) c'')
    (ready1 : Ready c1 pid dex vault) (move1 : Move c c1 pid dex p) (legs1 : Legs c1 p)
    (money1 : Headline.money c p ≤ Headline.money c1 p + lossNow c p)
    (none1 : NoContracts (marketAt c1 mkt))
    (still : ∃ l ∈ positions c1 p, l.market = mkt ∧ l.side ≠ SIDE_FLAT) :
    ∃ n c', n ≤ 2 ∧ (∀ m c'', Unsigned pid c' m c'' → Unsigned pid c (n + m) c'') ∧ Ready c' pid dex vault ∧
      Move c c' pid dex p ∧ Headline.money c p ≤ Headline.money c' p + lossNow c p ∧
      ((NoContracts (marketAt c' mkt) ∧ Freed c' mkt p) ∨ WindsDown c' mkt) := by
  have h1 : Holder c1 pid dex vault p :=
    by
    have h_use := Exit.Holder.move h ready1 move1 h.is
    have h_lem := @clear_worthless
    have h_lem_1 := @Nat.add_comm
    have h_lem_2 := @Nat.add_assoc
    simp_all only [ne_eq]
  have is1 : MarketOf c1 pid dex mkt :=
    by
    have h_use := (move1.market mkt is).1
    have h_lem := @clear_worthless
    have h_lem_1 := @Nat.add_comm
    have h_lem_2 := @Nat.add_assoc
    simp_all only [ne_eq]
  have h_use : ∀ {x_0 : Chain}, Move c1 x_0 pid dex p → Move c x_0 pid dex p := move1.trans
  have h_lem := @clear_worthless
  have h_lem_1 := @Nat.add_comm
  have h_lem_2 := @Nat.add_assoc
  simp_all only [ne_eq, exists_and_left]
  obtain ⟨w, h_1⟩ := still
  obtain ⟨left, right⟩ := h_1
  obtain ⟨left_1, right⟩ := right
  subst left_1
  (refine ⟨2, ?_⟩)
  simp_all only [Std.le_refl, true_and]
  (grind [clear_worthless, Nat.add_comm, Nat.add_assoc])

theorem one_holder_keep {c c1 : Chain} {pid dex vault p mkt : Pubkey}
    (path1 : ∀ m c'', Unsigned pid c1 m c'' → Unsigned pid c (m + 1) c'')
    (ready1 : Ready c1 pid dex vault) (move1 : Move c c1 pid dex p) (legs1 : Legs c1 p)
    (money1 : Headline.money c p ≤ Headline.money c1 p + lossNow c p)
    (none1 : NoContracts (marketAt c1 mkt))
    (gone : ¬ ∃ l ∈ positions c1 p, l.market = mkt ∧ l.side ≠ SIDE_FLAT) :
    ∃ n c', n ≤ 2 ∧ (∀ m c'', Unsigned pid c' m c'' → Unsigned pid c (n + m) c'') ∧ Ready c' pid dex vault ∧
      Move c c' pid dex p ∧ Headline.money c p ≤ Headline.money c' p + lossNow c p ∧
      ((NoContracts (marketAt c' mkt) ∧ Freed c' mkt p) ∨ WindsDown c' mkt) := by
  have freed1 : Freed c1 mkt p := by
    intro l
    intro _
    intro _
    have h_use := legs1
    have h_lem := @Nat.add_comm
    rename_i a_1
    subst a_1
    simp_all only [Legs, ne_eq, implies_true, not_false_eq_true, and_self, not_exists, not_and,
      Decidable.not_not]
  have h_lem := @Nat.add_comm
  simp_all only [ne_eq, not_exists, not_and, Decidable.not_not, exists_and_left]
  apply Exists.intro
  · simp_all only
    apply And.intro
    (rotate_left 1; (focus apply Exists.intro); rotate_right 1)
    (rotate_left 1; (focus apply And.intro); rotate_right 1)
    (rotate_left 2;
      (focus {
          apply And.intro
          · (omega)
          · simp_all only [and_self, true_or]
        });
      rotate_right 2)
    (rotate_left 1; (focus intro m c'' a); rotate_right 1)
    (rotate_left 1; (focus have fwd : Unsigned pid c (m + 1) c'' := path1 m c'' a); rotate_right 1)
    (rotate_left 1; (focus simp_all only); rotate_right 1)
    (rotate_left 1; (focus apply path1); rotate_right 1)
    · simp_all only [Nat.reduceLeDiff]
    simp_all only

theorem one_holder_after {c c1 : Chain} {pid dex vault p mkt : Pubkey} (h : Holder c pid dex vault p)
    (is : MarketOf c pid dex mkt) (path1 : ∀ m c'', Unsigned pid c1 m c'' → Unsigned pid c (m + 1) c'')
    (ready1 : Ready c1 pid dex vault) (move1 : Move c c1 pid dex p) (legs1 : Legs c1 p)
    (money1 : Headline.money c p ≤ Headline.money c1 p + lossNow c p)
    (none1 : NoContracts (marketAt c1 mkt)) :
    ∃ n c', n ≤ 2 ∧ (∀ m c'', Unsigned pid c' m c'' → Unsigned pid c (n + m) c'') ∧ Ready c' pid dex vault ∧
      Move c c' pid dex p ∧ Headline.money c p ≤ Headline.money c' p + lossNow c p ∧
      ((NoContracts (marketAt c' mkt) ∧ Freed c' mkt p) ∨ WindsDown c' mkt) := by
  have h_use := one_holder_clear h is path1 ready1 move1 legs1 money1 none1
  have h_use_1 := one_holder_keep path1 ready1 move1 legs1 money1 none1
  by_cases h_case_9 : ∃ l ∈ positions c1 p, l.market = mkt ∧ l.side ≠ SIDE_FLAT
  · have fwd :
      ∃ (n : Nat),
        ∃ (c' : Chain),
          n ≤ 2 ∧
            (∀ (m : Nat) (c'' : Chain), Unsigned pid c' m c'' → Unsigned pid c (n + m) c'') ∧
              Ready c' pid dex vault ∧
                Move c c' pid dex p ∧
                  Headline.money c p ≤ Headline.money c' p + lossNow c p ∧
                    (NoContracts (marketAt c' mkt) ∧ Freed c' mkt p ∨ WindsDown c' mkt) :=
      h_use h_case_9
    simp_all only [ne_eq, exists_and_left, forall_const, not_true_eq_false, implies_true]
  · have fwd :
      ∃ (n : Nat),
        ∃ (c' : Chain),
          n ≤ 2 ∧
            (∀ (m : Nat) (c'' : Chain), Unsigned pid c' m c'' → Unsigned pid c (n + m) c'') ∧
              Ready c' pid dex vault ∧
                Move c c' pid dex p ∧
                  Headline.money c p ≤ Headline.money c' p + lossNow c p ∧
                    (NoContracts (marketAt c' mkt) ∧ Freed c' mkt p ∨ WindsDown c' mkt) :=
      h_use_1 h_case_9
    simp_all only [ne_eq, exists_and_left, false_implies, not_false_eq_true, forall_const,
      not_exists, not_and, Decidable.not_not]

theorem one_holder_winds {c c1 : Chain} {pid dex vault p mkt : Pubkey}
    (path1 : ∀ m c'', Unsigned pid c1 m c'' → Unsigned pid c (m + 1) c'')
    (ready1 : Ready c1 pid dex vault) (move1 : Move c c1 pid dex p)
    (money1 : Headline.money c p ≤ Headline.money c1 p + lossNow c p)
    (winds1 : WindsDown c1 mkt) :
    ∃ n c', n ≤ 2 ∧ (∀ m c'', Unsigned pid c' m c'' → Unsigned pid c (n + m) c'') ∧ Ready c' pid dex vault ∧
      Move c c' pid dex p ∧ Headline.money c p ≤ Headline.money c' p + lossNow c p ∧
      ((NoContracts (marketAt c' mkt) ∧ Freed c' mkt p) ∨ WindsDown c' mkt) := by
  have h_lem := @Nat.add_comm
  simp_all only [exists_and_left]
  apply Exists.intro
  · simp_all only
    apply And.intro
    (rotate_left 1; (focus apply Exists.intro); rotate_right 1)
    (rotate_left 1; (focus apply And.intro); rotate_right 1)
    (rotate_left 2;
      (focus {
          apply And.intro
          · (omega)
          · simp_all only [or_true, and_self]
        });
      rotate_right 2)
    (rotate_left 1; (focus intro m c'' a); rotate_right 1)
    (rotate_left 1; (focus have fwd : Unsigned pid c (m + 1) c'' := path1 m c'' a); rotate_right 1)
    (rotate_left 1; (focus simp_all only); rotate_right 1)
    (rotate_left 1; (focus apply path1); rotate_right 1)
    · simp_all only [Nat.reduceLeDiff]
    simp_all only

theorem one_holder_step {c c1 : Chain} {pid dex vault p mkt : Pubkey} (h : Holder c pid dex vault p)
    (is : MarketOf c pid dex mkt) (path1 : ∀ m c'', Unsigned pid c1 m c'' → Unsigned pid c (m + 1) c'')
    (ready1 : Ready c1 pid dex vault) (move1 : Move c c1 pid dex p) (legs1 : Legs c1 p)
    (money1 : Headline.money c p ≤ Headline.money c1 p + lossNow c p)
    (sw : NoContracts (marketAt c1 mkt) ∨ WindsDown c1 mkt) :
    ∃ n c', n ≤ 2 ∧ (∀ m c'', Unsigned pid c' m c'' → Unsigned pid c (n + m) c'') ∧ Ready c' pid dex vault ∧
      Move c c' pid dex p ∧ Headline.money c p ≤ Headline.money c' p + lossNow c p ∧
      ((NoContracts (marketAt c' mkt) ∧ Freed c' mkt p) ∨ WindsDown c' mkt) := by
  set_option tactic.hygienic false in cases h_case_11 : sw
  · have h_lem := @one_holder_after
    have h_lem_1 := @one_holder_winds
    subst h_case_11
    simp_all only [exists_and_left]
    apply @h_lem
    · simp_all only
    · simp_all only
    · intro m c'' a
      have fwd : Unsigned pid c (m + 1) c'' := path1 m c'' a
      simp_all only
    · exact ready1
    · simp_all only
    · simp_all only
    · simp_all only
    · simp_all only
  · have h_lem := @one_holder_after
    have h_lem_1 := @one_holder_winds
    subst h_case_11
    simp_all only [exists_and_left]
    apply @h_lem_1
    · intro m c'' a
      have fwd : Unsigned pid c (m + 1) c'' := path1 m c'' a
      simp_all only
    · simp_all only
    · simp_all only
    · simp_all only
    · exact h_1

/-- Warm-up 3, one holder: at most two calls. Hint: `settle`, then `clear_worthless` if a position is left. `settle`
    does not say which call it made, so take its proof and add `stays_or_winds`. -/
theorem one_holder {c : Chain} {pid dex vault p mkt : Pubkey} (h : Holder c pid dex vault p) (can : Settles c p)
    (is : MarketOf c pid dex mkt) (none : NoContracts (marketAt c mkt)) :
    ∃ n c', n ≤ 2 ∧ (∀ m c'', Unsigned pid c' m c'' → Unsigned pid c (n + m) c'') ∧ Ready c' pid dex vault ∧
      Move c c' pid dex p ∧ Headline.money c p ≤ Headline.money c' p + lossNow c p ∧
      ((NoContracts (marketAt c' mkt) ∧ Freed c' mkt p) ∨ WindsDown c' mkt) := by
  have h_use := settle_stays_or_winds h can is none
  have h_lem := @one_holder_step
  simp_all only [exists_and_left]
  obtain ⟨w, h_1⟩ := h_use
  obtain ⟨left, right⟩ := h_1
  obtain ⟨left_1, right⟩ := right
  obtain ⟨left_2, right⟩ := right
  obtain ⟨left_3, right⟩ := right
  obtain ⟨left_4, right⟩ := right
  apply @h_lem
  · simp_all only
  · simp_all only
  intro m c'' a
  (rotate_left 3;
    (focus { exact left_3
      });
    rotate_right 3)
  simp_all only
  · simp_all only
  · simp_all only
  · simp_all only
  · simp_all only

end Percolator.Core.Proofs.DeadSideEnds
