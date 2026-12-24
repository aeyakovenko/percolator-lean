import Percolator.Core.Proofs.DeadSideStays

/-!
# A market without contracts opens again (2): clearing one worthless position
-/
set_option autoImplicit false

namespace Percolator.Core.Proofs.DeadSideEnds
open LeanSVM LeanSVM.Verify Percolator Percolator.Core
open Percolator.Core.Audit Percolator.Core.Audit.Positions Percolator.Core.Audit.Exact
open Percolator.Core.Audit.Exit (Unsigned OthersAreYoung lossNow NoContracts UnitHolders Reopened WindsDown
  MarketOpensAgain)
open Percolator.Core.Audit.PortfolioText (Call)
open Percolator.Core.Proofs.Exit

theorem clear_worthless_ready {c : Chain} {pid dex vault p mkt : Pubkey} (h : Holder c pid dex vault p)
    (is : MarketOf c pid dex mkt) (done : (clearCall h is).Happened) :
    Ready (clearCall h is).after pid dex vault := by
  have keys :
    (clearCall h is).mkt.key = mkt ∧ (clearCall h is).pfl.key = p ∧ (clearCall h is).dex = dex :=
    by
    have h_use := h.is.2.2.2
    have h_lem := @clear_nodup
    have h_lem_1 := @clear_worthless_outside
    subst h_use
    simp_all only [ne_eq, writable, List.map_cons, List.map_nil, List.nodup_cons, List.mem_cons,
      List.not_mem_nil, or_self, not_false_eq_true, List.nodup_nil, and_self, implies_true,
      MarketOf, clearCall, or_false, not_or, and_imp, ClearPosition.Call.mkt,
      ClearPosition.Call.pfl, ClearPosition.Call.dex]
    apply And.intro
    · rfl
    · apply And.intro
      · rfl
      · rfl
  have notVault : vault ∉ [mkt, p] :=
    by
    have h_use := h.ready.token
    have h_use_1 := is.2.1
    have h_use_2 := h.is.2.1
    have h_lem := @clear_nodup
    have h_lem_1 := @clear_worthless_outside
    simp_all only [Rec.Market.size, UInt64.reduceToNat, Rec.Portfolio.accountSize, UInt64.toNat_add,
      UInt64.toNat_mul, Nat.reducePow, Nat.add_mod_mod, ne_eq, List.map_cons, List.map_nil,
      List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_false_eq_true, List.nodup_nil,
      and_self, and_true, MarketOf, not_or, and_imp]
    obtain ⟨left, right⟩ := keys
    obtain ⟨left_1, right⟩ := right
    (grind [clear_nodup, clear_worthless_outside, MarketOf, PortfolioOf])
  have counts : ExactCounts (clearCall h is).after pid dex :=
    by
    have h_use := Proofs.Exact.clear_keeps (clearCall h is) done
    have h_use_1 := h.ready.exact
    have h_lem := @clear_nodup
    have h_lem_1 := @clear_worthless_outside
    simp_all only [List.mem_cons, List.not_mem_nil, or_false, not_or, ne_eq, List.map_cons,
      List.map_nil, List.nodup_cons, not_false_eq_true, List.nodup_nil, and_self, and_true,
      MarketOf, and_imp]
    obtain ⟨left, right⟩ := keys
    obtain ⟨left_1, right_1⟩ := notVault
    obtain ⟨left_2, right⟩ := right
    have fwd : (List.map TxAccMeta.key [writable vault, writable p]).Nodup := clear_nodup right_1
    have fwd_1 : (List.map TxAccMeta.key [writable vault, writable mkt]).Nodup := clear_nodup left_1
    simp_all only [List.map_cons, List.map_nil, List.nodup_cons, List.mem_cons, not_false_eq_true,
      List.not_mem_nil, or_self, List.nodup_nil, and_self]
    apply h_use
    exact h_use_1
  have booked : MoneyBooked pid dex vault [mkt, p] c (clearCall h is).after :=
    by
    have h_use := (Proofs.ClearPosition.closesOnePosition (clearCall h is) done).2.1
    have h_lem := @clear_nodup
    have h_lem_1 := @clear_worthless_outside
    simp_all only [List.mem_cons, List.not_mem_nil, or_false, not_or, and_imp, ne_eq, List.map_cons,
      List.map_nil, List.nodup_cons, not_false_eq_true, List.nodup_nil, and_self, and_true,
      MarketOf]
    obtain ⟨left, right⟩ := keys
    obtain ⟨left_1, right_1⟩ := notVault
    obtain ⟨left_2, right⟩ := right
    have fwd : (List.map TxAccMeta.key [writable vault, writable p]).Nodup := clear_nodup right_1
    have fwd_1 : (List.map TxAccMeta.key [writable vault, writable mkt]).Nodup := clear_nodup left_1
    simp_all only [List.map_cons, List.map_nil, List.nodup_cons, List.mem_cons, not_false_eq_true,
      List.not_mem_nil, or_self, List.nodup_nil, and_self]
    apply h_use
    · simp_all only [not_false_eq_true]
    · simp_all only [not_false_eq_true]
  have sane' : Sane (clearCall h is).after pid dex :=
    by
    have h_use := (Proofs.ClearPosition.closesOnePosition (clearCall h is) done).2.2.2.2.2.2.2
    have h_lem := @clear_nodup
    have h_lem_1 := @clear_worthless_outside
    simp_all only [List.mem_cons, List.not_mem_nil, or_false, not_or, ne_eq, List.map_cons,
      List.map_nil, List.nodup_cons, not_false_eq_true, List.nodup_nil, and_self, and_true,
      MarketOf, and_imp]
    obtain ⟨left, right⟩ := keys
    obtain ⟨left_1, right_1⟩ := notVault
    obtain ⟨left_2, right⟩ := right
    have fwd : (List.map TxAccMeta.key [writable vault, writable p]).Nodup := clear_nodup right_1
    have fwd_1 : (List.map TxAccMeta.key [writable vault, writable mkt]).Nodup := clear_nodup left_1
    simp_all only [List.map_cons, List.map_nil, List.nodup_cons, List.mem_cons, not_false_eq_true,
      List.not_mem_nil, or_self, List.nodup_nil, and_self]
    exact h_use
  have mkt' : MarketOf (clearCall h is).after pid dex mkt :=
    by
    have h_use := (clear_worthless_mkt_iff h is done mkt).mpr is
    have h_lem := @clear_nodup
    have h_lem_1 := @clear_worthless_outside
    simp_all only [List.mem_cons, List.not_mem_nil, or_false, not_or, MarketOf, ne_eq,
      List.map_cons, List.map_nil, List.nodup_cons, not_false_eq_true, List.nodup_nil, and_self,
      and_true, and_imp]
  have pfl' : PortfolioOf (clearCall h is).after pid dex p :=
    by
    have h_use := (clear_worthless_pfl_iff h is done p).mpr h.is
    have h_lem := @clear_nodup
    have h_lem_1 := @clear_worthless_outside
    simp_all only [List.mem_cons, List.not_mem_nil, or_false, not_or, MarketOf, PortfolioOf,
      UInt64.toNat_add, UInt64.toNat_mul, Nat.reducePow, Nat.add_mod_mod, ne_eq, List.map_cons,
      List.map_nil, List.nodup_cons, not_false_eq_true, List.nodup_nil, and_self, and_true, and_imp]
  have h_use :
    ∀ {x_0 : List Pubkey} {x_1 : Chain},
      x_0.Nodup →
        (∀ (k : Pubkey), k ∈ x_0 → MarketOf c pid dex k ∨ PortfolioOf c pid dex k) →
          (∀ (k : Pubkey), ¬k ∈ x_0 → x_1.acctOrEmpty k = c.acctOrEmpty k) →
            (∀ (k : Pubkey),
                k ∈ x_0 → (x_1.acctOrEmpty k).data.size = (c.acctOrEmpty k).data.size) →
              Sane x_1 pid dex →
                ExactCounts x_1 pid dex →
                  MoneyBooked pid dex vault x_0 c x_1 → Ready x_1 pid dex vault :=
    h.ready.step
  have h_use_1 := is
  have h_use_2 := h.is
  have h_lem := @clear_nodup
  have h_lem_1 := @clear_worthless_outside
  simp_all only [List.mem_cons, List.not_mem_nil, or_false, not_or, MarketOf, PortfolioOf,
    UInt64.toNat_add, UInt64.toNat_mul, Nat.reducePow, Nat.add_mod_mod, ne_eq, List.map_cons,
    List.map_nil, List.nodup_cons, not_false_eq_true, List.nodup_nil, and_self, and_true, and_imp]
  obtain ⟨left, right⟩ := keys
  obtain ⟨left_1, right_1⟩ := notVault
  obtain ⟨left_2, right_2⟩ := mkt'
  obtain ⟨left_3, right_3⟩ := pfl'
  obtain ⟨left_4, right_4⟩ := h_use_1
  obtain ⟨left_5, right_5⟩ := h_use_2
  obtain ⟨left_6, right⟩ := right
  obtain ⟨left_7, right_2⟩ := right_2
  obtain ⟨left_8, right_3⟩ := right_3
  obtain ⟨left_9, right_4⟩ := right_4
  obtain ⟨left_10, right_5⟩ := right_5
  obtain ⟨left_11, right_2⟩ := right_2
  obtain ⟨left_12, right_3⟩ := right_3
  obtain ⟨left_13, right_4⟩ := right_4
  obtain ⟨left_14, right_5⟩ := right_5
  subst left_4 right_4
  have fwd : (List.map TxAccMeta.key [writable vault, writable p]).Nodup := clear_nodup right_1
  have fwd_1 : (List.map TxAccMeta.key [writable vault, writable mkt]).Nodup := clear_nodup left_1
  simp_all only [List.map_cons, List.map_nil, List.nodup_cons, List.mem_cons, not_false_eq_true,
    List.not_mem_nil, or_self, List.nodup_nil, and_self]
  (grind [clear_nodup, clear_worthless_outside, MarketOf, PortfolioOf])

theorem clear_worthless_calm {c : Chain} {pid dex vault p mkt : Pubkey} (h : Holder c pid dex vault p)
    (is : MarketOf c pid dex mkt) (ok : (clearCall h is).ok) (done : (clearCall h is).Happened)
    (k : Pubkey) (isK : MarketOf c pid dex k) :
    Calm (marketAt c k) (marketAt (clearCall h is).after k) := by
  have ne : mkt ≠ p := by
    have h_use := is.2.1
    have h_use_1 := h.is.2.1
    have h_lem := @Calm.refl
    simp_all only [Rec.Market.size, UInt64.reduceToNat, Rec.Portfolio.accountSize, UInt64.toNat_add,
      UInt64.toNat_mul, Nat.reducePow, Nat.add_mod_mod, Calm, true_or, index, implies_true,
      and_self, ne_eq]
    apply Not.intro
    intro a
    subst a
    simp_all only
    exact absurd h_use (by decide)
  have neP : k ≠ p := by
    have h_use := isK.2.1
    have h_use_1 := h.is.2.1
    have h_lem := @Calm.refl
    simp_all only [ne_eq, Rec.Market.size, UInt64.reduceToNat, Rec.Portfolio.accountSize,
      UInt64.toNat_add, UInt64.toNat_mul, Nat.reducePow, Nat.add_mod_mod, Calm, true_or, index,
      implies_true, and_self]
    apply Not.intro
    intro a
    subst a
    simp_all only
    exact absurd h_use (by decide)
  have m_eq :
    (clearCall h is).m = marketAt c mkt ∧
      (clearCall h is).m' = marketAt (clearCall h is).after mkt :=
    by
    have h_lem := @Calm.refl
    simp_all only [clearCall, writable, ne_eq, Calm, true_or, index, implies_true, and_self,
      ClearPosition.Call.m, ClearPosition.Call.mkt, marketAt, ClearPosition.Call.m']
    apply And.intro
    · rfl
    · rfl
  have same :
    (clearCall h is).m'.markPrice = (clearCall h is).m.markPrice ∧
      (clearCall h is).m'.lastOracleSlot = (clearCall h is).m.lastOracleSlot ∧
        (clearCall h is).m'.maxStaleness = (clearCall h is).m.maxStaleness ∧
          (clearCall h is).m'.marketId = (clearCall h is).m.marketId ∧
            (clearCall h is).m'.status = (clearCall h is).m.status ∧
              (clearCall h is).m'.kLong = (clearCall h is).m.kLong ∧
                (clearCall h is).m'.kShort = (clearCall h is).m.kShort :=
    by
    have h_use := (Proofs.ClearPosition.closesOnePosition (clearCall h is) done).1
    have h_lem := @Calm.refl
    obtain ⟨left, right⟩ := m_eq
    obtain ⟨w, h_1⟩ := h_use
    obtain ⟨left_1, right_1⟩ := h_1
    obtain ⟨left_2, right_1⟩ := right_1
    (grind [Audit.ClearPosition.OthersKeepTheirs, Calm.refl, Calm, index, marketAt])
  have out : k ≠ mkt → (clearCall h is).after.acctOrEmpty k = c.acctOrEmpty k :=
    by
    intro _
    have h_use := clear_worthless_outside h is done
    have h_lem := @Calm.refl
    simp_all only [ne_eq, marketAt, List.mem_cons, List.not_mem_nil, or_false, not_or, and_imp,
      Calm, true_or, index, implies_true, and_self, not_false_eq_true]
  by_cases h_case_15 : k = mkt
  · have h_lem := @Calm.refl
    subst h_case_15
    simp_all only [ne_eq, not_false_eq_true, Calm, true_or, index, implies_true, and_self, marketAt,
      not_true_eq_false, false_implies]
  · have h_lem := @Calm.refl
    have fwd : (Attempt.after (clearCall h is)).acctOrEmpty k = c.acctOrEmpty k := out h_case_15
    simp_all only [ne_eq, marketAt, not_false_eq_true, imp_self, Calm, true_or, index, implies_true,
      and_self]

theorem clear_worthless_move {c : Chain} {pid dex vault p mkt : Pubkey} (h : Holder c pid dex vault p)
    (is : MarketOf c pid dex mkt) (ok : (clearCall h is).ok) (done : (clearCall h is).Happened) :
    Move c (clearCall h is).after pid dex p := by
  have diff : Rec.Market.size.toNat ≠ Rec.Portfolio.accountSize.toNat :=
    by
    have h_lem := @Move.mk
    have h_lem_1 := @clear_worthless_mkt_iff
    have h_lem_2 := @clear_worthless_pfl_iff
    have h_lem_3 := @clear_worthless_calm
    simp_all only [ne_eq, Rec.Market.size, UInt64.reduceToNat, Rec.Portfolio.accountSize,
      UInt64.toNat_add, UInt64.toNat_mul, Nat.reducePow, Nat.add_mod_mod]
    decide
  have neM : ∀ q, PortfolioOf c pid dex q → q ≠ mkt :=
    by
    intro q
    intro _
    have h_use := is.2.1
    have h_lem := @Move.mk
    have h_lem_1 := @clear_worthless_mkt_iff
    have h_lem_2 := @clear_worthless_pfl_iff
    have h_lem_3 := @clear_worthless_calm
    rename_i a
    simp_all only [UInt64.toNat_add, UInt64.toNat_mul, Nat.reducePow, Nat.add_mod_mod, ne_eq,
      PortfolioOf, and_imp]
    obtain ⟨left, right⟩ := a
    obtain ⟨left_1, right⟩ := right
    obtain ⟨left_2, right⟩ := right
    subst left right
    apply Not.intro
    intro a
    subst a
    simp_all only
  have notDex : dex ≠ mkt ∧ dex ≠ p :=
    by
    have h_use := h.there.2.1
    have h_use_1 := is.2.1
    have h_use_2 := h.is.2.1
    have h_lem := @Move.mk
    have h_lem_1 := @clear_worthless_mkt_iff
    have h_lem_2 := @clear_worthless_pfl_iff
    have h_lem_3 := @clear_worthless_calm
    simp_all only [Rec.Market.size, UInt64.reduceToNat, Rec.Portfolio.accountSize, UInt64.toNat_add,
      UInt64.toNat_mul, Nat.reducePow, Nat.add_mod_mod, ne_eq, Rec.Dex.size]
    have fwd : Calm (marketAt c mkt) (marketAt (Attempt.after (clearCall h is)) mkt) :=
      clear_worthless_calm h is ok done mkt is
    simp_all only
    have fwd : MarketOf (Attempt.after (clearCall h is)) pid dex vault ↔ MarketOf c pid dex vault :=
      clear_worthless_mkt_iff h is done vault
    have fwd_1 : MarketOf (Attempt.after (clearCall h is)) pid dex mkt ↔ MarketOf c pid dex mkt :=
      clear_worthless_mkt_iff h is done mkt
    have fwd_2 : MarketOf (Attempt.after (clearCall h is)) pid dex pid ↔ MarketOf c pid dex pid :=
      clear_worthless_mkt_iff h is done pid
    have fwd_3 : MarketOf (Attempt.after (clearCall h is)) pid dex p ↔ MarketOf c pid dex p :=
      clear_worthless_mkt_iff h is done p
    have fwd_4 : MarketOf (Attempt.after (clearCall h is)) pid dex dex ↔ MarketOf c pid dex dex :=
      clear_worthless_mkt_iff h is done dex
    simp_all only
    have fwd :
      PortfolioOf (Attempt.after (clearCall h is)) pid dex vault ↔ PortfolioOf c pid dex vault :=
      clear_worthless_pfl_iff h is done vault
    have fwd_1 :
      PortfolioOf (Attempt.after (clearCall h is)) pid dex mkt ↔ PortfolioOf c pid dex mkt :=
      clear_worthless_pfl_iff h is done mkt
    have fwd_2 : PortfolioOf (Attempt.after (clearCall h is)) pid dex p ↔ PortfolioOf c pid dex p :=
      clear_worthless_pfl_iff h is done p
    have fwd_3 :
      PortfolioOf (Attempt.after (clearCall h is)) pid dex dex ↔ PortfolioOf c pid dex dex :=
      clear_worthless_pfl_iff h is done dex
    have fwd_4 :
      PortfolioOf (Attempt.after (clearCall h is)) pid dex pid ↔ PortfolioOf c pid dex pid :=
      clear_worthless_pfl_iff h is done pid
    simp_all only
    (grind [Move.mk, clear_worthless_mkt_iff, clear_worthless_pfl_iff, clear_worthless_calm])
  have slot : (clearCall h is).after.slot = c.slot :=
    by
    have h_use := Exit.slot_after (clearCall h is) ok
    have h_lem := @Move.mk
    have h_lem_1 := @clear_worthless_mkt_iff
    have h_lem_2 := @clear_worthless_pfl_iff
    have h_lem_3 := @clear_worthless_calm
    simp_all only [UInt64.toNat_add, UInt64.toNat_mul, Nat.reducePow, Nat.add_mod_mod, ne_eq]
    obtain ⟨left, right⟩ := notDex
    rfl
  have dexSame : (clearCall h is).after.acctOrEmpty dex = c.acctOrEmpty dex :=
    by
    have h_use := clear_worthless_outside h is done
    have h_lem := @Move.mk
    have h_lem_1 := @clear_worthless_mkt_iff
    have h_lem_2 := @clear_worthless_pfl_iff
    have h_lem_3 := @clear_worthless_calm
    simp_all only [UInt64.toNat_add, UInt64.toNat_mul, Nat.reducePow, Nat.add_mod_mod, ne_eq,
      List.mem_cons, List.not_mem_nil, or_false, not_or, and_imp, not_false_eq_true]
  have others :
    ∀ q, q ≠ p → PortfolioOf c pid dex q → (clearCall h is).after.acctOrEmpty q = c.acctOrEmpty q :=
    by
    intro q
    intro _
    intro _
    have h_use := clear_worthless_outside h is done
    have h_lem := @Move.mk
    have h_lem_1 := @clear_worthless_mkt_iff
    have h_lem_2 := @clear_worthless_pfl_iff
    have h_lem_3 := @clear_worthless_calm
    rename_i a_1
    have fwd : q ≠ mkt := neM q a_1
    simp_all only [UInt64.toNat_add, UInt64.toNat_mul, Nat.reducePow, Nat.add_mod_mod, ne_eq,
      List.mem_cons, List.not_mem_nil, or_self, not_false_eq_true, or_false, not_or, and_imp]
  have h_lem := @Move.mk
  have h_lem_1 := @clear_worthless_mkt_iff
  have h_lem_2 := @clear_worthless_pfl_iff
  have h_lem_3 := @clear_worthless_calm
  simp_all only [UInt64.toNat_add, UInt64.toNat_mul, Nat.reducePow, Nat.add_mod_mod, ne_eq,
    not_false_eq_true, and_self, implies_true]

theorem clear_worthless_state {c : Chain} {pid dex vault p mkt : Pubkey} (h : Holder c pid dex vault p)
    (is : MarketOf c pid dex mkt) (ok : (clearCall h is).ok) :
    Ready (clearCall h is).after pid dex vault ∧ Move c (clearCall h is).after pid dex p := by
  have done : (clearCall h is).Happened :=
    by
    have h_use := ok
    have h_use_1 := h.ready.sane
    have h_use_2 := h.is.2.2.2
    have h_lem := @clear_worthless_ready
    have h_lem_1 := @clear_worthless_move
    subst h_use_2
    simp_all only [ClearPosition.Call.Happened, clearCall, ClearPosition.Call.dex, and_imp,
      true_and]
    exact h_use_1
  have h_lem := @clear_worthless_ready
  have h_lem_1 := @clear_worthless_move
  simp_all only [and_self]

theorem clear_keys {c : Chain} {pid dex vault p mkt : Pubkey} (h : Holder c pid dex vault p)
    (is : MarketOf c pid dex mkt) :
    (clearCall h is).mkt.key = mkt ∧ (clearCall h is).pfl.key = p := by
  simp_all only [ClearPosition.Call.mkt, clearCall, writable, ClearPosition.Call.pfl]
  apply And.intro
  · rfl
  · rfl

theorem clear_close1 {c : Chain} {pid dex vault p mkt : Pubkey} (h : Holder c pid dex vault p)
    (is : MarketOf c pid dex mkt) (done : (clearCall h is).Happened) :
    ∃ l', Audit.ClearPosition.OnlyDeadOrWindingDown (clearCall h is) l' ∧
      Audit.ClearPosition.MyMoneyIsFree (clearCall h is) l' := by
  have h_use := (Proofs.ClearPosition.closesOnePosition (clearCall h is) done).1
  obtain ⟨w, h_1⟩ := h_use
  obtain ⟨left, right⟩ := h_1
  obtain ⟨left_1, right⟩ := right
  (grind [])

theorem clear_only_dead (r : Audit.ClearPosition.Call) {l' : Rec.Leg}
    (only : Audit.ClearPosition.OnlyDeadOrWindingDown r l') :
    l' ∈ positions r.c r.pfl.key ∧ l'.market = r.mkt.key := by
  simp_all only [ClearPosition.OnlyDeadOrWindingDown, ne_eq, and_self]

theorem clear_my_money_free (r : Audit.ClearPosition.Call) {l' : Rec.Leg}
    (free : Audit.ClearPosition.MyMoneyIsFree r l') :
    ∀ x, x ∈ positions r.after r.pfl.key →
      (x ∈ positions r.c r.pfl.key ∧ x.marketId ≠ l'.marketId) ∨ (x.side = SIDE_FLAT ∧ x.lockedMm = 0) := by
  intro x
  intro _
  simp_all only [ClearPosition.MyMoneyIsFree, ne_eq]
  obtain ⟨left, right⟩ := free
  obtain ⟨left_1, right⟩ := right
  (grind [Audit.ClearPosition.MyMoneyIsFree])

theorem clear_worthless_l_mkt {c : Chain} {pid dex vault p mkt : Pubkey} (h : Holder c pid dex vault p)
    (is : MarketOf c pid dex mkt) (done : (clearCall h is).Happened) :
    ∃ l', l' ∈ positions c p ∧ l'.market = mkt ∧ ∀ x, x ∈ positions (clearCall h is).after p →
      (x ∈ positions c p ∧ x.marketId ≠ l'.marketId) ∨ (x.side = SIDE_FLAT ∧ x.lockedMm = 0) := by
  have h_use := clear_keys h is
  have h_use_1 := clear_close1 h is done
  have h_lem := @clear_only_dead
  have h_lem_1 := @clear_my_money_free
  obtain ⟨left, right⟩ := h_use
  obtain ⟨w, h_1⟩ := h_use_1
  obtain ⟨left_1, right_1⟩ := h_1
  have fwd :
    w ∈ positions (clearCall h is).c (clearCall h is).pfl.key ∧
      w.market = (clearCall h is).mkt.key :=
    clear_only_dead (clearCall h is) left_1
  obtain ⟨left_2, right_2⟩ := fwd
  apply Exists.intro
  · apply And.intro
    · exact left_2
    · apply And.intro
      · exact right_2
      · intro x a
        have h_fwd := @h_lem_1 (clearCall h is) _ right_1 x a
        exact h_fwd

theorem clear_worthless_freed {c : Chain} {pid dex vault p mkt : Pubkey} (h : Holder c pid dex vault p)
    (is : MarketOf c pid dex mkt) (done : (clearCall h is).Happened) :
    Freed (clearCall h is).after mkt p := by
  intro l
  intro _
  intro _
  have h_use :
    ∀ {x_0 : Rec.Leg},
      x_0 ∈ positions c p →
        MarketOf c pid dex x_0.market ∧ x_0.marketId = (marketAt c x_0.market).marketId :=
    h.leg
  have h_lem := @clear_worthless_l_mkt
  rename_i a_1
  subst a_1
  simp_all only [ne_eq]
  (grind [clear_worthless_l_mkt, Freed])

theorem clear_worthless_money {c : Chain} {pid dex vault p mkt : Pubkey} (h : Holder c pid dex vault p)
    (is : MarketOf c pid dex mkt) (done : (clearCall h is).Happened) :
    Headline.money (clearCall h is).after p = Headline.money c p := by
  have keys :
    (clearCall h is).mkt.key = mkt ∧ (clearCall h is).pfl.key = p ∧ (clearCall h is).dex = dex :=
    by
    have h_use := h.is.2.2.2
    subst h_use
    simp_all only [clearCall, writable, ClearPosition.Call.mkt, ClearPosition.Call.pfl,
      ClearPosition.Call.dex]
    apply And.intro
    · rfl
    · apply And.intro
      · rfl
      · rfl
  have notVault : vault ∉ [mkt, p] :=
    by
    have h_use := h.ready.token
    have h_use_1 := is.2.1
    have h_use_2 := h.is.2.1
    simp_all only [Rec.Market.size, UInt64.reduceToNat, Rec.Portfolio.accountSize, UInt64.toNat_add,
      UInt64.toNat_mul, Nat.reducePow, Nat.add_mod_mod, List.mem_cons, List.not_mem_nil, or_false,
      not_or]
    obtain ⟨left, right⟩ := keys
    obtain ⟨left_1, right⟩ := right
    (grind [MoneyBooked, owedByAll, tokens])
  have booked : MoneyBooked pid dex vault [mkt, p] c (clearCall h is).after :=
    by
    have h_use := (Proofs.ClearPosition.closesOnePosition (clearCall h is) done).2.1
    simp_all only [List.mem_cons, List.not_mem_nil, or_false, not_or, MoneyBooked, owedByAll,
      List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero, tokens, and_imp]
    obtain ⟨left, right⟩ := keys
    obtain ⟨left_1, right_1⟩ := notVault
    obtain ⟨left_2, right⟩ := right
    apply h_use
    · simp_all only [not_false_eq_true]
    · simp_all only [not_false_eq_true]
  have sameMoney :
    (clearCall h is).m'.realizedPool = (clearCall h is).m.realizedPool ∧
      (clearCall h is).m'.insurance = (clearCall h is).m.insurance ∧
        (clearCall h is).m'.rewardAccrued = (clearCall h is).m.rewardAccrued ∧
          (clearCall h is).m'.buffer = (clearCall h is).m.buffer :=
    by
    have h_use := (Proofs.ClearPosition.closesOnePosition (clearCall h is) done).1
    obtain ⟨left, right⟩ := keys
    obtain ⟨w, h_1⟩ := h_use
    obtain ⟨left_1, right⟩ := right
    obtain ⟨left_2, right_1⟩ := h_1
    obtain ⟨left_3, right_1⟩ := right_1
    (grind [Audit.ClearPosition.OthersKeepTheirs, MoneyBooked, owedByAll, tokens])
  have m_eq :
    (clearCall h is).m = marketAt c mkt ∧
      (clearCall h is).m' = marketAt (clearCall h is).after mkt :=
    by
    simp_all only [clearCall, writable, ClearPosition.Call.mkt, List.mem_cons, List.not_mem_nil,
      or_false, not_or, MoneyBooked, owedByAll, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, Nat.add_zero, tokens, and_imp, ClearPosition.Call.m', ClearPosition.Call.m]
    obtain ⟨left, right⟩ := keys
    obtain ⟨left_1, right_1⟩ := notVault
    obtain ⟨left_2, right_2⟩ := booked
    obtain ⟨left_3, right_3⟩ := sameMoney
    obtain ⟨left_4, right⟩ := right
    obtain ⟨left_5, right_3⟩ := right_3
    obtain ⟨left_6, right_3⟩ := right_3
    apply And.intro
    · rfl
    · rfl
  have mkt' : MarketOf (clearCall h is).after pid dex mkt :=
    by
    have h_use := (clear_worthless_mkt_iff h is done mkt).mpr is
    simp_all only [List.mem_cons, List.not_mem_nil, or_false, not_or, MoneyBooked, owedByAll,
      List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero, tokens, and_imp]
  have pfl' : PortfolioOf (clearCall h is).after pid dex p :=
    by
    have h_use := (clear_worthless_pfl_iff h is done p).mpr h.is
    simp_all only [List.mem_cons, List.not_mem_nil, or_false, not_or, MoneyBooked, owedByAll,
      List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero, tokens, and_imp]
  have outside : (clearCall h is).after.acctOrEmpty vault = c.acctOrEmpty vault :=
    by
    have h_use := clear_worthless_outside h is done
    have fwd : (Attempt.after (clearCall h is)).acctOrEmpty vault = c.acctOrEmpty vault :=
      h_use vault notVault
    simp_all only [List.mem_cons, List.not_mem_nil, or_false, not_or, MoneyBooked, owedByAll,
      List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero, tokens, or_self,
      not_false_eq_true, Nat.add_right_cancel_iff, and_imp]
  have owedM : owedBy (clearCall h is).after pid dex mkt = owedBy c pid dex mkt :=
    by
    have h_use := is
    have h_lem := @Booked.owedBy_market
    have fwd :
      owedBy (Attempt.after (clearCall h is)) pid pid mkt =
        if dex = pid then
          (marketAt (Attempt.after (clearCall h is)) mkt).realizedPool.toNat +
                (marketAt (Attempt.after (clearCall h is)) mkt).insurance.toNat +
              (marketAt (Attempt.after (clearCall h is)) mkt).rewardAccrued.toNat +
            (marketAt (Attempt.after (clearCall h is)) mkt).buffer.toNat
        else 0 :=
      Booked.owedBy_market mkt'
    have fwd_1 :
      owedBy (Attempt.after (clearCall h is)) pid dex mkt =
        if dex = dex then
          (marketAt (Attempt.after (clearCall h is)) mkt).realizedPool.toNat +
                (marketAt (Attempt.after (clearCall h is)) mkt).insurance.toNat +
              (marketAt (Attempt.after (clearCall h is)) mkt).rewardAccrued.toNat +
            (marketAt (Attempt.after (clearCall h is)) mkt).buffer.toNat
        else 0 :=
      Booked.owedBy_market mkt'
    have fwd_2 :
      owedBy c pid dex mkt =
        if dex = dex then
          (marketAt c mkt).realizedPool.toNat + (marketAt c mkt).insurance.toNat +
              (marketAt c mkt).rewardAccrued.toNat +
            (marketAt c mkt).buffer.toNat
        else 0 :=
      Booked.owedBy_market is
    have fwd_3 :
      owedBy c pid pid mkt =
        if dex = pid then
          (marketAt c mkt).realizedPool.toNat + (marketAt c mkt).insurance.toNat +
              (marketAt c mkt).rewardAccrued.toNat +
            (marketAt c mkt).buffer.toNat
        else 0 :=
      Booked.owedBy_market is
    have fwd_4 :
      owedBy (Attempt.after (clearCall h is)) pid p mkt =
        if dex = p then
          (marketAt (Attempt.after (clearCall h is)) mkt).realizedPool.toNat +
                (marketAt (Attempt.after (clearCall h is)) mkt).insurance.toNat +
              (marketAt (Attempt.after (clearCall h is)) mkt).rewardAccrued.toNat +
            (marketAt (Attempt.after (clearCall h is)) mkt).buffer.toNat
        else 0 :=
      Booked.owedBy_market mkt'
    have fwd_5 :
      owedBy c pid vault mkt =
        if dex = vault then
          (marketAt c mkt).realizedPool.toNat + (marketAt c mkt).insurance.toNat +
              (marketAt c mkt).rewardAccrued.toNat +
            (marketAt c mkt).buffer.toNat
        else 0 :=
      Booked.owedBy_market is
    have fwd_6 :
      owedBy c pid p mkt =
        if dex = p then
          (marketAt c mkt).realizedPool.toNat + (marketAt c mkt).insurance.toNat +
              (marketAt c mkt).rewardAccrued.toNat +
            (marketAt c mkt).buffer.toNat
        else 0 :=
      Booked.owedBy_market is
    have fwd_7 :
      owedBy (Attempt.after (clearCall h is)) pid vault mkt =
        if dex = vault then
          (marketAt (Attempt.after (clearCall h is)) mkt).realizedPool.toNat +
                (marketAt (Attempt.after (clearCall h is)) mkt).insurance.toNat +
              (marketAt (Attempt.after (clearCall h is)) mkt).rewardAccrued.toNat +
            (marketAt (Attempt.after (clearCall h is)) mkt).buffer.toNat
        else 0 :=
      Booked.owedBy_market mkt'
    have fwd_8 :
      owedBy (Attempt.after (clearCall h is)) pid mkt mkt =
        if dex = mkt then
          (marketAt (Attempt.after (clearCall h is)) mkt).realizedPool.toNat +
                (marketAt (Attempt.after (clearCall h is)) mkt).insurance.toNat +
              (marketAt (Attempt.after (clearCall h is)) mkt).rewardAccrued.toNat +
            (marketAt (Attempt.after (clearCall h is)) mkt).buffer.toNat
        else 0 :=
      Booked.owedBy_market mkt'
    have fwd_9 :
      owedBy c pid mkt mkt =
        if dex = mkt then
          (marketAt c mkt).realizedPool.toNat + (marketAt c mkt).insurance.toNat +
              (marketAt c mkt).rewardAccrued.toNat +
            (marketAt c mkt).buffer.toNat
        else 0 :=
      Booked.owedBy_market is
    simp_all only [List.mem_cons, List.not_mem_nil, or_false, not_or, MoneyBooked, owedByAll,
      List.map_cons, ↓reduceIte, marketAt, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero,
      tokens, Nat.add_right_cancel_iff, and_imp]
  have owedP0 : owedBy c pid dex p = Headline.money c p :=
    by
    have h_use :
      ∀ {x_0 : Pubkey},
        owedBy c pid x_0 p =
          if dex = x_0 then (portfolioAt c p).capital.toNat + (portfolioAt c p).totalLockedMm.toNat
          else 0 :=
      Booked.owedBy_portfolio h.is
    simp_all only [List.mem_cons, List.not_mem_nil, or_false, not_or, MoneyBooked, owedByAll,
      List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero, tokens, ↓reduceIte,
      portfolioAt, Nat.add_right_cancel_iff, Nat.add_left_cancel_iff, and_imp, Headline.money]
  have owedP1 : owedBy (clearCall h is).after pid dex p = Headline.money (clearCall h is).after p :=
    by
    have h_use :
      ∀ {x_0 : Pubkey},
        owedBy (Attempt.after (clearCall h is)) pid x_0 p =
          if dex = x_0 then
            (portfolioAt (Attempt.after (clearCall h is)) p).capital.toNat +
              (portfolioAt (Attempt.after (clearCall h is)) p).totalLockedMm.toNat
          else 0 :=
      Booked.owedBy_portfolio pfl'
    simp_all only [List.mem_cons, List.not_mem_nil, or_false, not_or, MoneyBooked, owedByAll,
      List.map_cons, ↓reduceIte, portfolioAt, List.map_nil, List.sum_cons, List.sum_nil,
      Nat.add_zero, tokens, Headline.money, Nat.add_right_cancel_iff, Nat.add_left_cancel_iff,
      and_imp]
  simp_all only [List.mem_cons, List.not_mem_nil, or_false, not_or, MoneyBooked, owedByAll,
    List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero, tokens,
    Nat.add_right_cancel_iff, Nat.add_left_cancel_iff, and_imp]

theorem clear_worthless_none {c : Chain} {pid dex vault p mkt : Pubkey} (h : Holder c pid dex vault p)
    (is : MarketOf c pid dex mkt) (none : NoContracts (marketAt c mkt)) (done : (clearCall h is).Happened) :
    NoContracts (marketAt (clearCall h is).after mkt) := by
  have m_eq :
    (clearCall h is).m = marketAt c mkt ∧
      (clearCall h is).m' = marketAt (clearCall h is).after mkt :=
    by
    simp_all only [NoContracts, clearCall, writable, ClearPosition.Call.m, ClearPosition.Call.mkt,
      ClearPosition.Call.m']
    obtain ⟨left, right⟩ := none
    obtain ⟨left_1, right⟩ := right
    apply And.intro
    · rfl
    · rfl
  have active : (clearCall h is).m.status = STATUS_ACTIVE :=
    by
    have h_use := none.1
    simp_all only [NoContracts, true_and]
  have oi0 : (clearCall h is).m.oiLong = 0 ∧ (clearCall h is).m.oiShort = 0 :=
    by
    have h_use := none.2
    simp_all only [NoContracts, and_self, and_true]
  have others : ∃ l', Audit.ClearPosition.OthersKeepTheirs (clearCall h is) l' :=
    by
    have h_use := (Proofs.ClearPosition.closesOnePosition (clearCall h is) done).1
    obtain ⟨left, right⟩ := m_eq
    obtain ⟨left_1, right_1⟩ := oi0
    obtain ⟨w, h_1⟩ := h_use
    obtain ⟨left_2, right_2⟩ := h_1
    obtain ⟨left_3, right_2⟩ := right_2
    (grind [Audit.ClearPosition.OthersKeepTheirs, NoContracts, UInt64.toNat_inj])
  have diff : STATUS_ACTIVE ≠ STATUS_WINDDOWN := by
    simp_all [NoContracts, STATUS_ACTIVE, and_self, ClearPosition.OthersKeepTheirs, STATUS_WINDDOWN,
      ↓reduceIte, Nat.add_zero, UInt64.toNat_zero, exists_and_left, ne_eq, not_false_eq_true]
  obtain ⟨left, right⟩ := m_eq
  obtain ⟨left_1, right_1⟩ := oi0
  obtain ⟨w, h_1⟩ := others
  (grind [Audit.ClearPosition.OthersKeepTheirs, NoContracts, UInt64.toNat_inj])

theorem clear_worthless_end {c : Chain} {pid dex vault p mkt : Pubkey} (h : Holder c pid dex vault p)
    (is : MarketOf c pid dex mkt) (none : NoContracts (marketAt c mkt)) (ok : (clearCall h is).ok) :
    Freed (clearCall h is).after mkt p ∧ Headline.money (clearCall h is).after p = Headline.money c p ∧
      NoContracts (marketAt (clearCall h is).after mkt) := by
  have done : (clearCall h is).Happened :=
    by
    have h_use := ok
    have h_use_1 := h.ready.sane
    have h_use_2 := h.is.2.2.2
    have h_lem := @clear_worthless_freed
    have h_lem_1 := @clear_worthless_money
    have h_lem_2 := @clear_worthless_none
    subst h_use_2
    simp_all only [ClearPosition.Call.Happened, clearCall, ClearPosition.Call.dex, and_imp,
      true_and]
    exact h_use_1
  have h_lem := @clear_worthless_freed
  have h_lem_1 := @clear_worthless_money
  have h_lem_2 := @clear_worthless_none
  simp_all only [and_self]

/-- Warm-up 2, one call: a settled position in a market without contracts can be cleared by anybody. Hint: `clear` in
    ExitRelease.lean, with `worthless` where it uses that the market winds down. -/
theorem clear_worthless {c : Chain} {pid dex vault p mkt : Pubkey} (h : Holder c pid dex vault p)
    (is : MarketOf c pid dex mkt) (none : NoContracts (marketAt c mkt)) (legs : Legs c p)
    {l : Rec.Leg} (inside : l ∈ positions c p) (here : l.market = mkt) (open_ : l.side ≠ SIDE_FLAT) :
    ∃ c', (∀ m c'', Unsigned pid c' m c'' → Unsigned pid c (m + 1) c'') ∧ Ready c' pid dex vault ∧
      Move c c' pid dex p ∧ Freed c' mkt p ∧ Headline.money c' p = Headline.money c p ∧
      NoContracts (marketAt c' mkt) := by
  have ok : (clearCall h is).ok := by
    have h_lem := @clear_ok
    have h_lem_1 := @clear_worthless_state
    have h_lem_2 := @clear_worthless_end
    subst here
    simp_all only [ne_eq]
    (grind [clear_ok, clear_worthless_state, clear_worthless_end])
  have h_use :
    ∀ {x_0 : Nat} {x_1 : Chain},
      Unsigned (clearCall h is).pid (Attempt.after (clearCall h is)) x_0 x_1 →
        Unsigned (clearCall h is).pid (clearCall h is).c (x_0 + 1) x_1 :=
    Exit.of_call Percolator.Core.itself (clearCall h is) rfl ok
  have h_lem := @clear_worthless_state
  have h_lem_1 := @clear_worthless_end
  subst here
  simp_all only [ne_eq]
  have fwd :
    Ready (Attempt.after (clearCall h is)) pid dex vault ∧
      Move c (Attempt.after (clearCall h is)) pid dex p :=
    clear_worthless_state h is ok
  simp_all only [and_self]
  (refine ⟨(clearCall h is).after, ?_⟩)
  simp_all only [and_self, and_true]
  intro m c'' a
  apply @h_use
  exact a

end Percolator.Core.Proofs.DeadSideEnds
