import Percolator.Core.Proofs.EverybodyOut
import Percolator.Core.Proofs.ExitRelease

/-! # Everybody gets out of a dead market

`NobodyStuckEver` says that nobody can hold up the release of a dead market, and `EverybodyCanLeave` that everybody
without an open position can take their money out. The goal joins them: all holders of a dead market get their money.

Issue #429. Close the two `sorry`s here; what `EverybodyOut.lean` states may be used as it is (issue #428). Allowed
axioms: propext, Classical.choice, Quot.sound. No native_decide, no bv_decide. -/
set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace Percolator.Core.Proofs.EverybodyOut
open LeanSVM LeanSVM.Verify Percolator Percolator.Core
open Percolator.Core.Audit Percolator.Core.Audit.Positions
open Percolator.Core.Audit.Never (vaultOf)
open Percolator.Core.Audit.Exit (Unsigned DeadMarket Holders Released PaidOut NoGainCut free Leave asking paidTo
  TokenInOrder CanReceive Leavers NoOpenPosition)

open Percolator.Core.Proofs (MoneyBooked)

/-- `ClosesOnePosition` with the sentence about the money, which the page now leaves to `Headline`. -/
private theorem closes_with_money (r : Audit.ClearPosition.Call) (done : r.Happened) :
    (∃ l, Audit.ClearPosition.OnlyDeadOrWindingDown r l ∧ Audit.ClearPosition.MyMoneyIsFree r l ∧
      Audit.ClearPosition.OthersKeepTheirs r l) ∧
    (∀ dex vault, vault ∉ [r.mkt.key, r.pfl.key] → MoneyBooked r.pid dex vault [r.mkt.key, r.pfl.key] r.c r.after) ∧
    MarketOf r.after r.pid r.dex r.mkt.key ∧ PortfolioOf r.after r.pid r.dex r.pfl.key ∧
    r.mkt.OnlyDataChanges ∧ r.pfl.OnlyDataChanges ∧ r.OnlyChanges [r.mkt.key, r.pfl.key] ∧
    Sane r.after r.pid r.dex :=
  have h := Proofs.ClearPosition.closesOnePosition r done
  ⟨h.1, fun dex vault out => Proofs.ClearPosition.moneyIsThere r done dex vault out, h.2⟩

/-- **Everybody gets out of a dead market.** First at most
`2 + 3 * holders.length` calls that nobody signs release the market and pay every gain there as `PaidOut` says. Then
each holder has no position left and takes all their money out, with one withdrawal, in any order, in the same slot.
`into` is the token account that each holder names. All premises speak of the chain before the first call. What the
holders will get is not known then, so each account is asked to have room for all that is in the vault; on Solana it
always has.
WARNING: this is about holders who have positions in this market only. Who has an open position in another market too
keeps money there as its margin: they can take out what `Withdraw.Works` allows. -/
def EverybodyLeavesADeadMarket : Prop := ∀ (dep : Deployment) (c : Chain) (dex mkt : Pubkey) (holders : List Pubkey)
    (into : Pubkey → Pubkey),
  DeadMarket dep c dex mkt → Holders c dep.progId dex mkt holders →
  (∀ p ∈ holders, ∀ l ∈ positions c p, l.market = mkt) →
  TokenInOrder c dex → (∀ p ∈ holders, CanReceive c dex p (into p) ∧
    tokens c (into p) + tokens c (vaultOf c dex) < 2 ^ 64) →
  let leavers := holders.map fun p => (p, into p)
  ∃ calls c₁ c', calls ≤ 2 + 3 * holders.length ∧ Unsigned dep.progId c calls c₁ ∧ Released c₁ dep.progId dex mkt ∧
    (NoGainCut c mkt holders → PaidOut c c₁ mkt holders) ∧
    Leave dep.progId dex c₁ (asking c₁ leavers) c' ∧ c'.slot = c.slot ∧
    ∀ p ∈ holders, positions c' p = [] ∧ Headline.money c' p = 0 ∧ free c₁ p = Headline.money c₁ p ∧
      tokens c' (into p) = tokens c (into p) + paidTo c₁ leavers (into p)

/-! ### To prove -/

private structure WayInv (c c' : Chain) (pid dex : Pubkey) : Prop where
  slot : c'.slot = c.slot
  marketIff : ∀ k, MarketOf c' pid dex k ↔ MarketOf c pid dex k
  portfolioIff : ∀ k, PortfolioOf c' pid dex k ↔ PortfolioOf c pid dex k
  untouched : ∀ k, ¬ MarketOf c pid dex k → ¬ PortfolioOf c pid dex k →
    c'.acctOrEmpty k = c.acctOrEmpty k
  owners : ∀ q, PortfolioOf c pid dex q → (portfolioAt c' q).owner = (portfolioAt c q).owner
  positionsSub : ∀ q, PortfolioOf c pid dex q →
    ∀ l' ∈ positions c' q, ∃ l ∈ positions c q, l.market = l'.market

private theorem WayInv.refl (c : Chain) (pid dex : Pubkey) : WayInv c c pid dex := by
  have h_lem := @WayInv.mk
  (grind [WayInv.mk])

private theorem WayInv.trans {a b c : Chain} {pid dex : Pubkey}
    (x : WayInv a b pid dex) (y : WayInv b c pid dex) : WayInv a c pid dex := by
  have h_use := x.slot
  have h_use_1 := y.slot
  have h_use_2 := x.marketIff
  have h_use_3 := y.marketIff
  have h_use_4 := x.portfolioIff
  have h_use_5 := y.portfolioIff
  have h_use_6 := x.untouched
  have h_use_7 := y.untouched
  have h_use_8 := x.owners
  have h_use_9 := y.owners
  have h_use_10 := x.positionsSub
  have h_use_11 := y.positionsSub
  have h_lem := @WayInv.mk
  simp_all only [implies_true, not_false_eq_true]
  have fwd : WayInv a b pid dex :=
    { slot := h_use, marketIff := h_use_2, portfolioIff := h_use_4, untouched := h_use_6,
      owners := h_use_8, positionsSub := h_use_10 }
  simp_all only [implies_true, not_false_eq_true]
  (grind [WayInv.mk])

private theorem wayInv_payable {c c₁ : Chain} {pid dex : Pubkey}
    (pay₀ : Payable c pid dex (vaultOf c dex)) (ready₁ : Exit.Ready c₁ pid dex (vaultOf c dex))
    (inv : WayInv c c₁ pid dex) : Payable c₁ pid dex (vaultOf c dex) := by
  have hv_size : (c.acctOrEmpty (vaultOf c dex)).data.size = 165 :=
    by
    have h_use := pay₀.usable.1.2.1
    have h_lem := @Payable.mk
    simp_all only [vaultOf, Headline.VaultUsable, ne_eq, and_imp, forall_apply_eq_imp_iff]
  have hv_eq : c₁.acctOrEmpty (vaultOf c dex) = c.acctOrEmpty (vaultOf c dex) :=
    by
    have h_use := inv.untouched (vaultOf c dex)
    have h_use_1 := hv_size
    have h_lem := @Payable.mk
    simp_all only [MarketOf, not_and, PortfolioOf, UInt64.toNat_add, UInt64.toNat_mul,
      Nat.reducePow, Nat.add_mod_mod, ne_eq, forall_apply_eq_imp_iff]
    (grind [MarketOf, PortfolioOf, Payable.mk, DexOf, dexAt, vaultOf])
  have hdex_eq : c₁.acctOrEmpty dex = c.acctOrEmpty dex :=
    by
    have h_use := inv.untouched dex
    have h_use_1 := pay₀.dexIs.2.1
    have h_lem := @Payable.mk
    simp_all only [MarketOf, not_and, PortfolioOf, UInt64.toNat_add, UInt64.toNat_mul,
      Nat.reducePow, Nat.add_mod_mod, DexOf, ne_eq, and_imp]
    (grind [DexOf, MarketOf, PortfolioOf, Payable.mk, DexOf, dexAt, vaultOf])
  have hmint_eq : c₁.acctOrEmpty (dexAt c dex).quoteMint = c.acctOrEmpty (dexAt c dex).quoteMint :=
    by
    have h_use := inv.untouched (dexAt c dex).quoteMint
    have h_use_1 := pay₀.order.mint.2.1
    have h_lem := @Payable.mk
    simp_all only [MarketOf, not_and, PortfolioOf, UInt64.toNat_add, UInt64.toNat_mul,
      Nat.reducePow, Nat.add_mod_mod, ne_eq, forall_apply_eq_imp_iff]
    (grind [MarketOf, PortfolioOf, Payable.mk, DexOf, dexAt, vaultOf])
  have horder : TokenInOrder c₁ dex :=
    by
    have h_use := pay₀.order.mint
    have h_use_1 := pay₀.order.vault
    have h_use_2 := ready₁.sizes
    have h_use_3 := hdex_eq
    have h_use_4 := hv_eq
    have h_use_5 := hmint_eq
    have h_lem := @Payable.mk
    simp_all only [vaultOf, dexAt, ne_eq, forall_apply_eq_imp_iff]
    obtain ⟨left, right⟩ := h_use
    obtain ⟨left_1, right⟩ := right
    obtain ⟨left_2, right⟩ := right
    (grind [TokenInOrder, dexAt, vaultOf, Payable.mk, DexOf, dexAt, vaultOf])
  have husable : Headline.VaultUsable c₁ dex :=
    by
    have h_use := pay₀.usable
    have h_use_1 := hdex_eq
    have h_use_2 := hv_eq
    have h_lem := @Payable.mk
    simp_all only [vaultOf, dexAt, Headline.VaultUsable, ne_eq, and_imp, forall_apply_eq_imp_iff,
      and_self]
  have h_use := pay₀.dexIs
  have h_use_1 := pay₀.named
  have h_use_2 := ready₁.sane
  have h_use_3 := ready₁.backed
  have h_use_4 := husable
  have h_use_5 := pay₀.lives
  have h_use_6 := pay₀.address
  have h_use_7 := horder
  have h_use_8 := hdex_eq
  have h_use_9 := hv_eq
  have h_lem := @Payable.mk
  simp_all only [ne_eq, forall_apply_eq_imp_iff]
  (grind [Payable.mk, DexOf, dexAt, vaultOf])

private theorem wayInv_positions_empty {c c₁ : Chain} {pid dex mkt p : Pubkey}
    (inv : WayInv c c₁ pid dex) (isP : PortfolioOf c pid dex p)
    (here : ∀ l ∈ positions c p, l.market = mkt) (rel : Released c₁ pid dex mkt) :
    positions c₁ p = [] := by
  have h_use := inv.positionsSub
  have h_use_1 := inv.portfolioIff
  have h_use_2 := here
  have h_use_3 := rel.2.2
  have h_lem := @List.eq_nil_iff_forall_not_mem.{0}
  simp_all only [implies_true, ne_eq, List.eq_nil_iff_forall_not_mem]
  intro a
  apply Not.intro
  intro a_1
  have fwd : ∃ (l : Rec.Leg), l ∈ positions c p ∧ l.market = a.market := h_use p isP a a_1
  simp_all only
  (grind [])

private theorem windDown_marketIff (c c' : Chain) (pid dex mkt k : Pubkey)
    (is : MarketOf c pid dex mkt) (is' : MarketOf c' pid dex mkt)
    (out : ∀ j, j ≠ mkt → c'.acctOrEmpty j = c.acctOrEmpty j) :
    MarketOf c' pid dex k ↔ MarketOf c pid dex k := by
  have h_use := is
  have h_use_1 := is'
  have h_use_2 := out k
  by_cases h_case_2 : k = mkt
  · subst h_case_2
    simp_all only [MarketOf, marketAt, ne_eq, and_self, not_true_eq_false, implies_true]
  · have fwd : c'.acctOrEmpty k = c.acctOrEmpty k := out k h_case_2
    simp_all only [MarketOf, marketAt, ne_eq, and_self, not_false_eq_true, imp_self]

private theorem windDown_wayInv {c c' : Chain} {pid dex mkt : Pubkey}
    (is : MarketOf c pid dex mkt) (is' : MarketOf c' pid dex mkt) (slot : c'.slot = c.slot)
    (out : ∀ k, k ≠ mkt → c'.acctOrEmpty k = c.acctOrEmpty k) : WayInv c c' pid dex := by
  have hne : ∀ k, PortfolioOf c pid dex k → k ≠ mkt :=
    by
    intro k
    intro _
    have h_use := is.2.1
    have h_lem := @WayInv.mk
    rename_i a
    simp_all only [MarketOf, true_and, ne_eq, PortfolioOf, UInt64.toNat_add, UInt64.toNat_mul,
      Nat.reducePow, Nat.add_mod_mod, not_and, and_imp]
    obtain ⟨left, right⟩ := is
    obtain ⟨left_1, right_1⟩ := is'
    obtain ⟨left_2, right_2⟩ := a
    obtain ⟨left_3, right⟩ := right
    obtain ⟨left_4, right_1⟩ := right_1
    obtain ⟨left_5, right_2⟩ := right_2
    obtain ⟨left_6, right_1⟩ := right_1
    obtain ⟨left_7, right_2⟩ := right_2
    subst left right
    apply Not.intro
    intro a
    subst a
    simp_all only
    exact absurd left_5 (by decide)
  have hne' : ∀ k, PortfolioOf c' pid dex k → k ≠ mkt :=
    by
    intro k
    intro _
    have h_use := is'.2.1
    have h_lem := @WayInv.mk
    rename_i a
    simp_all only [MarketOf, true_and, ne_eq, PortfolioOf, UInt64.toNat_add, UInt64.toNat_mul,
      Nat.reducePow, Nat.add_mod_mod, and_imp, not_and]
    obtain ⟨left, right⟩ := is
    obtain ⟨left_1, right_1⟩ := is'
    obtain ⟨left_2, right_2⟩ := a
    obtain ⟨left_3, right⟩ := right
    obtain ⟨left_4, right_1⟩ := right_1
    obtain ⟨left_5, right_2⟩ := right_2
    obtain ⟨left_6, right⟩ := right
    obtain ⟨left_7, right_2⟩ := right_2
    subst left right_1
    apply Not.intro
    intro a
    subst a
    simp_all only
    exact absurd left_5 (by decide)
  have hpfl_iff : ∀ k, PortfolioOf c' pid dex k ↔ PortfolioOf c pid dex k :=
    by
    intro k
    have h_use := hne
    have h_use_1 := hne'
    have h_use_2 := out
    have h_lem := @WayInv.mk
    simp_all only [ne_eq, not_false_eq_true, implies_true, PortfolioOf, UInt64.toNat_add,
      UInt64.toNat_mul, Nat.reducePow, Nat.add_mod_mod, portfolioAt, and_imp, not_and]
    (grind [PortfolioOf, portfolioAt, WayInv.mk, portfolioAt, positions])
  have h_use := slot
  have h_use_1 : ∀ {x_0 : Pubkey}, MarketOf c' pid dex x_0 ↔ MarketOf c pid dex x_0 :=
    windDown_marketIff c c' pid dex mkt _ is is' out
  have h_use_2 := hpfl_iff
  have h_use_3 := out
  have h_use_4 := hne
  have h_lem := @WayInv.mk
  simp_all only [ne_eq, not_false_eq_true, implies_true]
  (grind [WayInv.mk, portfolioAt, positions])

private theorem windDown_price_owed (c c' : Chain) (mkt k : Pubkey)
    (after : marketAt c' mkt = { marketAt c mkt with status := STATUS_WINDDOWN })
    (out : ∀ j, j ≠ mkt → c'.acctOrEmpty j = c.acctOrEmpty j) :
    (∀ side, index (marketAt c' k) side = index (marketAt c k) side) ∧
      (marketAt c' k).totalPosPnl = (marketAt c k).totalPosPnl := by
  have h_use := after
  have h_use_1 := out k
  by_cases h_case_14 : k = mkt
  · subst h_case_14
    simp_all only [marketAt, ne_eq, not_true_eq_false, implies_true, index, and_self]
  · have fwd : c'.acctOrEmpty k = c.acctOrEmpty k := out k h_case_14
    simp_all only [marketAt, ne_eq, not_false_eq_true, imp_self, index, implies_true, and_self]

private theorem windDown_numbers (c c' : Chain) (pid dex mkt k : Pubkey)
    (is : MarketOf c pid dex mkt) (is' : MarketOf c' pid dex mkt)
    (after : marketAt c' mkt = { marketAt c mkt with status := STATUS_WINDDOWN })
    (out : ∀ j, j ≠ mkt → c'.acctOrEmpty j = c.acctOrEmpty j)
    (numbers : Exit.Numbers c pid dex) (h : MarketOf c' pid dex k) :
    (marketAt c' k).marketId ≠ 0 := by
  have h_use := after
  have h_use_1 := numbers
  have h_use_2 := is
  have h_use_3 := out k
  have h_use_4 := h
  by_cases h_case_2 : k = mkt
  · subst h_case_2
    simp_all only [Exit.Numbers, MarketOf, marketAt, ne_eq, and_imp, not_false_eq_true,
      implies_true, and_self, not_true_eq_false]
  · have fwd : c'.acctOrEmpty k = c.acctOrEmpty k := out k h_case_2
    simp_all only [MarketOf, marketAt, ne_eq, Exit.Numbers, and_imp, not_false_eq_true,
      implies_true, and_self, imp_self]

private theorem windDown_money_p (c c' : Chain) (pid dex mkt : Pubkey)
    (is : MarketOf c pid dex mkt)
    (out : ∀ j, j ≠ mkt → c'.acctOrEmpty j = c.acctOrEmpty j)
    (hprice : ∀ k side, index (marketAt c' k) side = index (marketAt c k) side)
    (howed : ∀ k, (marketAt c' k).totalPosPnl = (marketAt c k).totalPosPnl)
    (p : Pubkey) (isP : PortfolioOf c pid dex p) :
    Headline.money c' p = Headline.money c p ∧
      Audit.Exit.lossNow c' p = Audit.Exit.lossNow c p ∧
      Audit.Exit.gainNow c' mkt p = Audit.Exit.gainNow c mkt p ∧
      Exit.rawRise c' mkt p = Exit.rawRise c mkt p ∧
      Audit.Exit.gainKept c' mkt p = Audit.Exit.gainKept c mkt p := by
  have hpfl : c'.acctOrEmpty p = c.acctOrEmpty p :=
    by
    have h_use := out p
    have h_use_1 := isP.2.1
    have h_use_2 := is.2.1
    simp_all only [MarketOf, true_and, ne_eq, PortfolioOf, UInt64.toNat_add, UInt64.toNat_mul,
      Nat.reducePow, Nat.add_mod_mod, portfolioAt, not_false_eq_true, implies_true]
    obtain ⟨left, right⟩ := is
    obtain ⟨left_1, right_1⟩ := isP
    obtain ⟨left_2, right⟩ := right
    obtain ⟨left_3, right_1⟩ := right_1
    subst left right
    (grind [PortfolioOf, MarketOf, Headline.money, portfolioAt, Audit.Exit.gainKept])
  have hpos : positions c' p = positions c p :=
    by
    have h_use := hpfl
    simp_all only [ne_eq, positions, decide_not]
  have hloss : Audit.Exit.lossNow c' p = Audit.Exit.lossNow c p :=
    by
    have h_use := Exit.lossNow_same hpos
    have h_use_1 := hprice
    simp_all only [ne_eq, implies_true, forall_const]
  have hgain : Audit.Exit.gainNow c' mkt p = Audit.Exit.gainNow c mkt p :=
    by
    have h_use := hpos
    have h_use_1 := hprice
    have h_use_2 := howed
    have h_lem := @List.map_congr_left.{0, 0}
    simp_all only [ne_eq, implies_true, List.map_inj_left, Exit.gainNow, Headline.booked,
      Headline.result, PortfolioText.resultOf, List.mem_filter, decide_eq_true_eq, and_imp,
      List.map_congr_left]
  have hrise : Exit.rawRise c' mkt p = Exit.rawRise c mkt p :=
    by
    have h_use := hpos
    have h_use_1 := hprice
    have h_lem := @List.map_congr_left.{0, 0}
    simp_all only [ne_eq, implies_true, List.map_inj_left, Exit.rawRise, Exit.rawResult,
      List.mem_filter, decide_eq_true_eq, and_imp]
  have h_use := hpfl
  have h_use_1 := hpos
  have h_use_2 := hloss
  have h_use_3 := hgain
  have h_use_4 := hrise
  simp_all only [ne_eq, Headline.money, portfolioAt, Nat.add_left_cancel_iff, Exit.gainKept,
    and_self]

private theorem windDown_money (c c' : Chain) (pid dex mkt : Pubkey)
    (is : MarketOf c pid dex mkt)
    (after : marketAt c' mkt = { marketAt c mkt with status := STATUS_WINDDOWN })
    (out : ∀ j, j ≠ mkt → c'.acctOrEmpty j = c.acctOrEmpty j) :
    (∀ p, PortfolioOf c pid dex p → Headline.money c' p = Headline.money c p ∧
      Audit.Exit.lossNow c' p = Audit.Exit.lossNow c p ∧
      Audit.Exit.gainNow c' mkt p = Audit.Exit.gainNow c mkt p ∧
      Exit.rawRise c' mkt p = Exit.rawRise c mkt p ∧
      Audit.Exit.gainKept c' mkt p = Audit.Exit.gainKept c mkt p) ∧
      (marketAt c' mkt).totalPosPnl = (marketAt c mkt).totalPosPnl ∧
      (marketAt c' mkt).realizedPool = (marketAt c mkt).realizedPool := by
  have howed : ∀ k, (marketAt c' k).totalPosPnl = (marketAt c k).totalPosPnl :=
    by
    intro k
    have h_use :
      ∀ {x_0 : Pubkey},
        (∀ (side : UInt8), index (marketAt c' x_0) side = index (marketAt c x_0) side) ∧
          (marketAt c' x_0).totalPosPnl = (marketAt c x_0).totalPosPnl :=
      windDown_price_owed c c' mkt _ after out
    simp_all only [ne_eq]
  have h_use := windDown_money_p c c' pid dex mkt is out
  have h_use_1 :
    ∀ {x_0 : Pubkey},
      (∀ (side : UInt8), index (marketAt c' x_0) side = index (marketAt c x_0) side) ∧
        (marketAt c' x_0).totalPosPnl = (marketAt c x_0).totalPosPnl :=
    windDown_price_owed c c' mkt _ after out
  have h_use_2 := howed
  have h_use_3 := after
  simp_all only [ne_eq, implies_true, forall_const, and_true, and_self]

private theorem windsDown_step {c : Chain} {pid dex vault mkt : Pubkey}
    (there : DexOf c pid dex) (lives : (c.acctOrEmpty dex).lamports ≠ 0)
    (numbers : Exit.Numbers c pid dex) (is : MarketOf c pid dex mkt)
    (holders : List Pubkey) (each : ∀ p ∈ holders, PortfolioOf c pid dex p)
    (here : ∀ p ∈ holders, ∀ l ∈ positions c p, l.market = mkt)
    (d : Audit.Cranks.WindDown) (atC : d.c = c) (atPid : d.pid = pid) (nobody : d.sg = [])
    (ok : d.ok) (ready₁ : Exit.Ready d.after pid dex vault) (slot₁ : d.after.slot = c.slot)
    (is₁ : MarketOf d.after pid dex mkt)
    (after : marketAt d.after mkt = { marketAt c mkt with status := STATUS_WINDDOWN })
    (out : ∀ k, k ≠ mkt → d.after.acctOrEmpty k = c.acctOrEmpty k) :
    ∃ n c₁, n ≤ 1 ∧ (∀ m c'', Unsigned pid c₁ m c'' → Unsigned pid c (n + m) c'') ∧
      Exit.Ready c₁ pid dex vault ∧ MarketOf c₁ pid dex mkt ∧
      (marketAt c₁ mkt).status = STATUS_WINDDOWN ∧ DexOf c₁ pid dex ∧
      (c₁.acctOrEmpty dex).lamports ≠ 0 ∧ Exit.Numbers c₁ pid dex ∧
      WayInv c c₁ pid dex ∧ (∀ p ∈ holders, Exit.Settles c₁ p) ∧
      (∀ p, PortfolioOf c pid dex p → Headline.money c₁ p = Headline.money c p ∧
        Audit.Exit.lossNow c₁ p = Audit.Exit.lossNow c p ∧
        Audit.Exit.gainNow c₁ mkt p = Audit.Exit.gainNow c mkt p ∧
        Exit.rawRise c₁ mkt p = Exit.rawRise c mkt p ∧
        Audit.Exit.gainKept c₁ mkt p = Audit.Exit.gainKept c mkt p) ∧
      (marketAt c₁ mkt).totalPosPnl = (marketAt c mkt).totalPosPnl ∧
      (marketAt c₁ mkt).realizedPool = (marketAt c mkt).realizedPool := by
  have hinv : WayInv c d.after pid dex :=
    by
    have h_use := windDown_wayInv is is₁ slot₁ out
    have h_lem := @Nat.add_comm
    subst atC atPid
    simp_all only [ne_eq]
  have hdex : d.after.acctOrEmpty dex = c.acctOrEmpty dex :=
    by
    have h_use := out dex
    have h_use_1 := there.2.1
    have h_use_2 := is.2.1
    have h_lem := @Nat.add_comm
    subst atC atPid
    simp_all only [ne_eq, not_false_eq_true, implies_true, MarketOf, DexOf, true_and, and_true]
    obtain ⟨left, right⟩ := is₁
    obtain ⟨left_1, right_1⟩ := there
    obtain ⟨left_2, right_2⟩ := is
    obtain ⟨left_3, right⟩ := right
    obtain ⟨left_4, right⟩ := right
    subst right
    (grind [DexOf, MarketOf, Nat.add_comm, DexOf])
  have hpfl : ∀ p, PortfolioOf c pid dex p → d.after.acctOrEmpty p = c.acctOrEmpty p :=
    by
    intro p
    intro _
    have h_use := out
    have h_use_1 := is.2.1
    have h_lem := @Nat.add_comm
    rename_i a
    subst atC atPid
    simp_all only [ne_eq, not_false_eq_true, implies_true, MarketOf, and_true, true_and,
      PortfolioOf, UInt64.toNat_add, UInt64.toNat_mul, Nat.reducePow, Nat.mod_add_mod]
    obtain ⟨left, right⟩ := is₁
    obtain ⟨left_1, right_1⟩ := is
    obtain ⟨left_2, right_2⟩ := a
    obtain ⟨left_3, right⟩ := right
    obtain ⟨left_4, right_2⟩ := right_2
    obtain ⟨left_5, right⟩ := right
    obtain ⟨left_6, right_2⟩ := right_2
    subst right
    (grind [PortfolioOf, MarketOf, Nat.add_comm, DexOf])
  have hnums : Exit.Numbers d.after pid dex := by
    intro k
    intro _
    have h_use :
      ∀ {x_0 : Pubkey},
        MarketOf (Attempt.after d) pid dex x_0 → (marketAt (Attempt.after d) x_0).marketId ≠ 0 :=
      windDown_numbers c d.after pid dex mkt _ is is₁ after out numbers
    have h_use_1 := atC
    have h_use_2 := atPid
    have h_lem := @Nat.add_comm
    subst atC atPid
    simp_all only [ne_eq, Exit.Numbers, not_false_eq_true]
  have hset : ∀ p ∈ holders, Exit.Settles d.after p :=
    by
    intro p
    intro _
    intro l
    intro _
    have h_use := each
    have h_use_1 := hpfl
    have h_use_2 := here
    have h_use_3 := after
    have h_lem := @Nat.add_comm
    rename_i a a_1
    subst atC atPid
    have fwd : PortfolioOf d.c d.pid dex p := each p a
    simp_all only [positions, ne_eq, decide_not, List.mem_filter, List.mem_map, List.mem_range,
      Bool.not_eq_eq_eq_not, Bool.not_true, decide_eq_false_iff_not, and_imp, forall_exists_index,
      forall_apply_eq_imp_iff₂, not_false_eq_true, implies_true]
    obtain ⟨left, right⟩ := a_1
    obtain ⟨w, h⟩ := left
    obtain ⟨left, right_1⟩ := h
    subst right_1
    simp_all only [not_false_eq_true, true_or]
  have hmoney :
    (∀ p,
        PortfolioOf c pid dex p →
          Headline.money d.after p = Headline.money c p ∧
            Audit.Exit.lossNow d.after p = Audit.Exit.lossNow c p ∧
              Audit.Exit.gainNow d.after mkt p = Audit.Exit.gainNow c mkt p ∧
                Exit.rawRise d.after mkt p = Exit.rawRise c mkt p ∧
                  Audit.Exit.gainKept d.after mkt p = Audit.Exit.gainKept c mkt p) ∧
      (marketAt d.after mkt).totalPosPnl = (marketAt c mkt).totalPosPnl ∧
        (marketAt d.after mkt).realizedPool = (marketAt c mkt).realizedPool :=
    by
    have h_use := windDown_money c d.after pid dex mkt is after out
    have h_lem := @Nat.add_comm
    subst atC atPid
    simp_all only [ne_eq, and_self, and_true, implies_true]
  have h_use :
    ∀ {x_0 : Nat} {x_1 : Chain},
      Unsigned d.pid (Attempt.after d) x_0 x_1 → Unsigned d.pid d.c (x_0 + 1) x_1 :=
    Exit.of_call Percolator.Core.itself d nobody ok
  have h_use_1 := atC
  have h_use_2 := atPid
  have h_use_3 := ready₁
  have h_use_4 := is₁
  have h_use_5 := after
  have h_use_6 := hdex
  have h_use_7 := lives
  have h_use_8 := hnums
  have h_use_9 := hinv
  have h_use_10 := hset
  have h_use_11 := hmoney
  have h_lem := @Nat.add_comm
  subst atC atPid
  simp_all only [implies_true, ne_eq, not_false_eq_true, and_self, and_true, exists_and_left]
  (refine ⟨1, ?_⟩)
  simp_all only [Std.le_refl, true_and]
  (grind [Nat.add_comm, DexOf])

private theorem windsDown_zero {c : Chain} {pid dex vault mkt : Pubkey}
    (ready : Exit.Ready c pid dex vault) (there : DexOf c pid dex)
    (lives : (c.acctOrEmpty dex).lamports ≠ 0) (numbers : Exit.Numbers c pid dex)
    (is : MarketOf c pid dex mkt) (winding : (marketAt c mkt).status = STATUS_WINDDOWN)
    (holders : List Pubkey) (here : ∀ p ∈ holders, ∀ l ∈ positions c p, l.market = mkt) :
    ∃ n c₁, n ≤ 1 ∧ (∀ m c'', Unsigned pid c₁ m c'' → Unsigned pid c (n + m) c'') ∧
      Exit.Ready c₁ pid dex vault ∧ MarketOf c₁ pid dex mkt ∧
      (marketAt c₁ mkt).status = STATUS_WINDDOWN ∧ DexOf c₁ pid dex ∧
      (c₁.acctOrEmpty dex).lamports ≠ 0 ∧ Exit.Numbers c₁ pid dex ∧
      WayInv c c₁ pid dex ∧ (∀ p ∈ holders, Exit.Settles c₁ p) ∧
      (∀ p, PortfolioOf c pid dex p → Headline.money c₁ p = Headline.money c p ∧
        Audit.Exit.lossNow c₁ p = Audit.Exit.lossNow c p ∧
        Audit.Exit.gainNow c₁ mkt p = Audit.Exit.gainNow c mkt p ∧
        Exit.rawRise c₁ mkt p = Exit.rawRise c mkt p ∧
        Audit.Exit.gainKept c₁ mkt p = Audit.Exit.gainKept c mkt p) ∧
      (marketAt c₁ mkt).totalPosPnl = (marketAt c mkt).totalPosPnl ∧
      (marketAt c₁ mkt).realizedPool = (marketAt c mkt).realizedPool := by
  have h_use := ready
  have h_use_1 := is
  have h_use_2 := winding
  have h_use_3 := there
  have h_use_4 := lives
  have h_use_5 := numbers
  have h_use_6 := here
  have h_lem := @Nat.zero_le
  have h_lem_1 := @Nat.zero_add
  have h_lem_2 := @WayInv.refl
  simp_all only [ne_eq, not_false_eq_true, Nat.zero_le, implies_true, Nat.zero_add, exists_and_left]
  (refine ⟨0, ?_⟩)
  simp_all only [Nat.zero_le, Nat.zero_add, true_and]
  (grind [WayInv.refl, Exit.Settles])

private theorem windsDown_active {c : Chain} {pid dex vault mkt : Pubkey}
    (ready : Exit.Ready c pid dex vault) (there : DexOf c pid dex)
    (lives : (c.acctOrEmpty dex).lamports ≠ 0) (numbers : Exit.Numbers c pid dex)
    (is : MarketOf c pid dex mkt) (active : (marketAt c mkt).status = STATUS_ACTIVE)
    (stale : (marketAt c mkt).lastOracleSlot.toNat + (marketAt c mkt).maxStaleness.toNat < c.slot.toNat)
    (holders : List Pubkey) (each : ∀ p ∈ holders, PortfolioOf c pid dex p)
    (here : ∀ p ∈ holders, ∀ l ∈ positions c p, l.market = mkt) :
    ∃ n c₁, n ≤ 1 ∧ (∀ m c'', Unsigned pid c₁ m c'' → Unsigned pid c (n + m) c'') ∧
      Exit.Ready c₁ pid dex vault ∧ MarketOf c₁ pid dex mkt ∧
      (marketAt c₁ mkt).status = STATUS_WINDDOWN ∧ DexOf c₁ pid dex ∧
      (c₁.acctOrEmpty dex).lamports ≠ 0 ∧ Exit.Numbers c₁ pid dex ∧
      WayInv c c₁ pid dex ∧ (∀ p ∈ holders, Exit.Settles c₁ p) ∧
      (∀ p, PortfolioOf c pid dex p → Headline.money c₁ p = Headline.money c p ∧
        Audit.Exit.lossNow c₁ p = Audit.Exit.lossNow c p ∧
        Audit.Exit.gainNow c₁ mkt p = Audit.Exit.gainNow c mkt p ∧
        Exit.rawRise c₁ mkt p = Exit.rawRise c mkt p ∧
        Audit.Exit.gainKept c₁ mkt p = Audit.Exit.gainKept c mkt p) ∧
      (marketAt c₁ mkt).totalPosPnl = (marketAt c mkt).totalPosPnl ∧
      (marketAt c₁ mkt).realizedPool = (marketAt c mkt).realizedPool := by
  set_option tactic.hygienic false in cases h_case_52 : Exit.windDown ready is active stale
  have h_lem := @windsDown_step
  simp_all only [ne_eq, exists_and_left, not_false_eq_true, implies_true]
  simp_all only [ne_eq, not_false_eq_true, implies_true]
  obtain ⟨left, right⟩ := h
  obtain ⟨left_1, right⟩ := right
  obtain ⟨left_2, right⟩ := right
  obtain ⟨left_3, right⟩ := right
  obtain ⟨left_4, right⟩ := right
  obtain ⟨left_5, right⟩ := right
  obtain ⟨left_6, right⟩ := right
  obtain ⟨left_7, right⟩ := right
  subst left left_1
  apply @h_lem
  · simp_all only
  · simp_all only [not_false_eq_true]
  · simp_all only
  · simp_all only
  · intro p a
    have fwd : PortfolioOf w.c w.pid dex p := each p a
    simp_all only
  · intro p a l a_1
    have fwd : PortfolioOf w.c w.pid dex p := each p a
    simp_all only
    (grind [])
  (rotate_left 1;
    (focus { rfl
      });
    rotate_right 1)
  · simp_all only
  · simp_all only
  · simp_all only
  · simp_all only
  · simp_all only
  · simp_all only
  · simp_all only
  · intro k a
    simp_all only [not_false_eq_true]

private theorem windsDown_inv {c : Chain} {pid dex vault mkt : Pubkey}
    (ready : Exit.Ready c pid dex vault) (there : DexOf c pid dex)
    (lives : (c.acctOrEmpty dex).lamports ≠ 0) (numbers : Exit.Numbers c pid dex)
    (is : MarketOf c pid dex mkt)
    (state : (marketAt c mkt).status = STATUS_WINDDOWN ∨ ((marketAt c mkt).status = STATUS_ACTIVE ∧
      (marketAt c mkt).lastOracleSlot.toNat + (marketAt c mkt).maxStaleness.toNat < c.slot.toNat))
    (holders : List Pubkey) (each : ∀ p ∈ holders, PortfolioOf c pid dex p)
    (here : ∀ p ∈ holders, ∀ l ∈ positions c p, l.market = mkt) :
    ∃ n c₁, n ≤ 1 ∧ (∀ m c'', Unsigned pid c₁ m c'' → Unsigned pid c (n + m) c'') ∧
      Exit.Ready c₁ pid dex vault ∧ MarketOf c₁ pid dex mkt ∧
      (marketAt c₁ mkt).status = STATUS_WINDDOWN ∧ DexOf c₁ pid dex ∧
      (c₁.acctOrEmpty dex).lamports ≠ 0 ∧ Exit.Numbers c₁ pid dex ∧
      WayInv c c₁ pid dex ∧ (∀ p ∈ holders, Exit.Settles c₁ p) ∧
      (∀ p, PortfolioOf c pid dex p → Headline.money c₁ p = Headline.money c p ∧
        Audit.Exit.lossNow c₁ p = Audit.Exit.lossNow c p ∧
        Audit.Exit.gainNow c₁ mkt p = Audit.Exit.gainNow c mkt p ∧
        Exit.rawRise c₁ mkt p = Exit.rawRise c mkt p ∧
        Audit.Exit.gainKept c₁ mkt p = Audit.Exit.gainKept c mkt p) ∧
      (marketAt c₁ mkt).totalPosPnl = (marketAt c mkt).totalPosPnl ∧
      (marketAt c₁ mkt).realizedPool = (marketAt c mkt).realizedPool := by
  set_option tactic.hygienic false in cases h_case_55 : state
  · have h_lem := @windsDown_zero
    have h_lem_1 := @windsDown_active
    subst h_case_55
    simp_all only [ne_eq, exists_and_left, not_false_eq_true]
    apply @h_lem
    · simp_all only [not_false_eq_true]
    · simp_all only [not_false_eq_true]
    · simp_all only [not_false_eq_true]
    · simp_all only [not_false_eq_true]
    · simp_all only [not_false_eq_true]
    · simp_all only [not_false_eq_true]
    · intro p a l a_1
      have fwd : PortfolioOf c pid dex p := each p a
      have fwd_1 : l.market = mkt := here p a l a_1
      subst fwd_1
      simp_all only [not_false_eq_true]
  · have h_lem := @windsDown_zero
    have h_lem_1 := @windsDown_active
    subst h_case_55
    simp_all only [ne_eq, exists_and_left, not_false_eq_true, implies_true]
    obtain ⟨left, right⟩ := h
    apply @h_lem_1
    · simp_all only [not_false_eq_true]
    · simp_all only [not_false_eq_true]
    · simp_all only [not_false_eq_true]
    · simp_all only [not_false_eq_true]
    · simp_all only [not_false_eq_true]
    · simp_all only [not_false_eq_true]
    · simp_all only [not_false_eq_true]
    · intro p a
      have fwd : PortfolioOf c pid dex p := each p a
      simp_all only [not_false_eq_true]
    · intro p a l a_1
      have fwd : PortfolioOf c pid dex p := each p a
      have fwd_1 : l.market = mkt := here p a l a_1
      subst fwd_1
      simp_all only [not_false_eq_true]

private theorem single_ix_ok (op : UInt8) :
    (⟨#[op]⟩ : ByteArray).size ≤ 2 ∧ (0 : UInt64).toNat < (⟨#[op]⟩ : ByteArray).size ∧
      byteArrayRead ⟨#[op]⟩ 0 = op := by
  apply And.intro
  · (grind [ByteArray.size, byteArrayRead])
  · apply And.intro
    · (grind [ByteArray.size, byteArrayRead])
    · rfl

private theorem moved_owner {op : UInt8} {vault : Pubkey} (r : Audit.PortfolioText.Call op)
    (h : Exit.Holder r.c r.pid r.dex.key vault r.portfolio.key)
    (which : r.isRefresh ∨ r.isClose) (happ : r.Happened)
    (q : Pubkey) (isQ : PortfolioOf r.c r.pid r.dex.key q) :
    (portfolioAt r.after q).owner = (portfolioAt r.c q).owner := by
  have h_use := (Proofs.PortfolioSane.headerStays r which happ).1
  have h_use_1 := Proofs.PortfolioSane.other_portfolio which happ isQ
  by_cases h_case_46 : q = r.portfolio.key
  · subst h_case_46
    (simp only [Audit.PortfolioText.Call.h, Audit.PortfolioText.Call.h', OnlySums,
        Audit.PortfolioText.Call.portfolio, Attempt.account, Attempt.accountAt,
        AttemptAccount.after, AttemptAccount.before, portfolioAt] at *)
    (grind [Audit.PortfolioText.Call.h, Audit.PortfolioText.Call.h', OnlySums, Attempt.account,
        Attempt.accountAt, AttemptAccount.after, AttemptAccount.before, portfolioAt])
  · have fwd : (Attempt.after r).acctOrEmpty q = r.c.acctOrEmpty q := h_use_1 h_case_46
    simp_all only [Attempt.account, Attempt.accountAt, Fin.val_zero, PortfolioText.Call.portfolio,
      Fin.val_one, OnlySums, PortfolioText.Call.h', AttemptAccount.after, PortfolioText.Call.h,
      AttemptAccount.before, ne_eq, implies_true, portfolioAt]

private theorem moved_pos {op : UInt8} {vault : Pubkey} (r : Audit.PortfolioText.Call op)
    (h : Exit.Holder r.c r.pid r.dex.key vault r.portfolio.key)
    (which : r.isRefresh ∨ r.isClose) (happ : r.Happened)
    (q : Pubkey) (isQ : PortfolioOf r.c r.pid r.dex.key q) :
    ∀ l' ∈ positions r.after q, ∃ l ∈ positions r.c q, l.market = l'.market := by
  intro l'
  intro _
  have h_use := Proofs.PortfolioSane.other_portfolio which happ isQ
  by_cases h_case_52 : q = r.portfolio.key
  · set_option tactic.hygienic false in cases h_case_53 : Proofs.PortfolioThen.table which happ
    have h_lem := @Proofs.PortfolioThen.Table.back
    have h_lem_1 := @Proofs.PortfolioThen.Now.id
    rename_i a
    subst h_case_52
    simp_all only [PortfolioText.Call.mine', positions, ne_eq, decide_not, List.mem_filter,
      List.mem_map, List.mem_range, Bool.not_eq_eq_eq_not, Bool.not_true, decide_eq_false_iff_not,
      PortfolioText.Call.mine, and_imp, forall_exists_index, forall_apply_eq_imp_iff₂,
      not_true_eq_false, false_implies]
    obtain ⟨w_1, h_1⟩ := h_1
    obtain ⟨left, right⟩ := a
    obtain ⟨w_2, h_2⟩ := left
    obtain ⟨left, right_1⟩ := h_2
    subst right_1
    (grind [Audit.PortfolioText.Call.mine, Audit.PortfolioText.Call.mine',
        Proofs.PortfolioThen.Table.back, Proofs.PortfolioThen.Now.id, positions])
  · set_option tactic.hygienic false in cases h_case_53 : Proofs.PortfolioThen.table which happ
    have h_lem := @Proofs.PortfolioThen.Table.back
    have h_lem_1 := @Proofs.PortfolioThen.Now.id
    rename_i a
    have fwd : (Attempt.after r).acctOrEmpty q = r.c.acctOrEmpty q := h_use h_case_52
    simp_all only [positions, ne_eq, decide_not, not_false_eq_true, List.mem_filter, List.mem_map,
      List.mem_range, Bool.not_eq_eq_eq_not, Bool.not_true, decide_eq_false_iff_not, imp_self,
      PortfolioText.Call.mine', PortfolioText.Call.mine, and_imp, forall_exists_index,
      forall_apply_eq_imp_iff₂]
    obtain ⟨w_1, h_1⟩ := h_1
    obtain ⟨left, right⟩ := a
    obtain ⟨w_2, h_2⟩ := left
    obtain ⟨left, right_1⟩ := h_2
    subst right_1
    (grind [Audit.PortfolioText.Call.mine, Audit.PortfolioText.Call.mine',
        Proofs.PortfolioThen.Table.back, Proofs.PortfolioThen.Now.id, positions])

private theorem moved_inv_of {op : UInt8} {vault : Pubkey} (r : Audit.PortfolioText.Call op)
    (h : Exit.Holder r.c r.pid r.dex.key vault r.portfolio.key)
    (which : r.isRefresh ∨ r.isClose) (ok : r.ok)
    (atKeys : r.markets.map (·.key) = Exit.keysOf r.c r.portfolio.key) :
    WayInv r.c r.after r.pid r.dex.key := by
  have hhapp : r.Happened := by
    have h_use := ok
    have h_use_1 := h.ready.sane
    have h_lem := @WayInv.mk
    simp_all only [PortfolioText.Call.Happened, and_self]
  have honly : r.OnlyChanges (r.portfolio.key :: r.markets.map (·.key)) :=
    by
    have h_use := Proofs.PortfolioRan.onlyTheseAccounts r which ok
    have h_lem := @WayInv.mk
    simp_all only
  have hout :
    ∀ k,
      ¬MarketOf r.c r.pid r.dex.key k →
        ¬PortfolioOf r.c r.pid r.dex.key k → r.after.acctOrEmpty k = r.c.acctOrEmpty k :=
    by
    intro k
    intro _
    intro _
    have h_use :
      ∀ {x_0 : Pubkey},
        ¬x_0 ∈
              r.portfolio.key :: List.map (fun (x : AttemptAccount Rec.Market) => x.key) r.markets →
          (Attempt.after r).acctOrEmpty x_0 = r.c.acctOrEmpty x_0 :=
      r.after_of_onlyChanges ok honly
    have h_use_1 := h.is
    have h_use_2 :
      ∀ {x_0 : Pubkey},
        x_0 ∈ Exit.keysOf r.c r.portfolio.key →
          ∃ (l : Rec.Leg), l ∈ positions r.c r.portfolio.key ∧ l.market = x_0 :=
      h.mem_keys
    have h_use_3 :
      ∀ {x_0 : Rec.Leg},
        x_0 ∈ positions r.c r.portfolio.key →
          MarketOf r.c r.pid r.dex.key x_0.market ∧
            x_0.marketId = (marketAt r.c x_0.market).marketId :=
      h.leg
    have h_use_4 := atKeys
    have h_lem := @WayInv.mk
    simp_all only [List.mem_cons, not_or, and_imp]
    (grind [WayInv.mk])
  have h_use := Exit.slot_after r ok
  have h_use_1 := Proofs.PortfolioSane.market_iff which hhapp
  have h_use_2 := Proofs.PortfolioSane.portfolio_iff which hhapp
  have h_use_3 := hout
  have h_use_4 := moved_owner r h which hhapp
  have h_use_5 := moved_pos r h which hhapp
  have h_lem := @WayInv.mk
  have fwd : WayInv r.c (Attempt.after r) r.pid r.dex.key :=
    { slot := h_use, marketIff := h_use_1, portfolioIff := h_use_2, untouched := hout,
      owners := h_use_4, positionsSub := h_use_5 }
  simp_all only [not_false_eq_true, implies_true]

private theorem settle_writable {c : Chain} {pid dex vault p : Pubkey}
    (h : Exit.Holder c pid dex vault p) (op : UInt8) (ix : ByteArray) (small : ix.size ≤ 2)
    (long : (0 : UInt64).toNat < ix.size) (byte : byteArrayRead ix 0 = op) :
    let r := h.call op ix small long byte
    r.portfolio.writable ∧ (∀ m ∈ r.markets, m.writable ∧ (marketAt r.c m.key).marketId ≠ 0) ∧
      r.markets.map (·.key) = Exit.keysOf c p := by
  intro r
  have h_use :
    ∀ {x_0 : Pubkey}, x_0 ∈ Exit.keysOf c p → ∃ (l : Rec.Leg), l ∈ positions c p ∧ l.market = x_0 :=
    h.mem_keys
  have h_use_1 :
    ∀ {x_0 : Rec.Leg},
      x_0 ∈ positions c p →
        MarketOf c pid dex x_0.market ∧ x_0.marketId = (marketAt c x_0.market).marketId :=
    h.leg
  have h_use_2 := h.numbered
  have h_lem := @List.mem_map.{0, 0}
  have h_lem_1 := @List.mem_of_mem_drop.{0}
  subst byte
  simp_all only [ne_eq, List.mem_map, implies_true, PortfolioText.Call.portfolio, Attempt.account,
    Attempt.accountAt, Exit.Holder.call, Exit.metasOf, Exit.writable, Fin.val_one,
    List.getElem_cons_succ, List.getElem_cons_zero, List.not_mem_nil, metaIsWritable, List.any_cons,
    Bool.and_false, BEq.rfl, Bool.and_self, List.any_map, Bool.true_or, Bool.or_true,
    PortfolioText.Call.markets, Attempt.passed, Bool.and_true, Bool.false_or, Bool.or_eq_true,
    beq_iff_eq, List.any_eq_true, Function.comp_apply, exists_eq_right, List.drop_succ_cons,
    List.drop_zero, List.map_map, forall_exists_index, and_imp, or_true, forall_apply_eq_imp_iff₂,
    true_and, r]
  apply And.intro
  · intro a a_1
    have fwd : ∃ (l : Rec.Leg), l ∈ positions c p ∧ l.market = a := h_use a_1
    simp_all only
    apply Not.intro
    intro a_2
    (grind [Exit.Holder.call, Exit.metasOf, Exit.writable, metaIsWritable, Attempt.account,
        Attempt.accountAt, Attempt.passed, List.mem_of_mem_drop, Exit.keysOf])
  · ext i a : 2
    simp_all only [List.getElem?_map, Option.map_eq_some_iff, Function.comp_apply, Exit.writable,
      exists_eq_right]

private theorem settle_call_fields {c : Chain} {pid dex vault p : Pubkey}
    (h : Exit.Holder c pid dex vault p) (op : UInt8) (ix : ByteArray) (small : ix.size ≤ 2)
    (long : (0 : UInt64).toNat < ix.size) (byte : byteArrayRead ix 0 = op) :
    let r := h.call op ix small long byte
    r.c = c ∧ r.pid = pid ∧ r.dex.key = dex ∧ r.portfolio.key = p ∧ r.mine = positions c p := by
  intro r
  subst byte
  simp_all only [Exit.Holder.call, Exit.metasOf, Exit.writable, PortfolioText.Call.dex,
    Attempt.account, Attempt.accountAt, Fin.val_zero, List.getElem_cons_zero, List.not_mem_nil,
    PortfolioText.Call.portfolio, Fin.val_one, List.getElem_cons_succ, PortfolioText.Call.mine,
    and_self, r]

private theorem settle_works {c : Chain} {pid dex vault p : Pubkey}
    (h : Exit.Holder c pid dex vault p) (op : UInt8) (ix : ByteArray) (small : ix.size ≤ 2)
    (long : (0 : UInt64).toNat < ix.size) (byte : byteArrayRead ix 0 = op) :
    let r := h.call op ix small long byte
    (ix = ⟨#[IxOp.refreshLeg]⟩ → (∀ l ∈ r.mine, ¬ r.Broke l) → r.ok) ∧
      (ix = ⟨#[IxOp.liquidate]⟩ → (∃ l ∈ r.mine, r.Broke l) → (∀ l ∈ r.mine, r.Broke l →
        (r.m l).status = STATUS_WINDDOWN ∨
        ((r.m l).status = STATUS_ACTIVE ∧ Young r.c (r.m l))) → r.ok) := by
  intro r
  have hw :
    (h.call op ix small long byte).portfolio.writable ∧
      (∀ m ∈ (h.call op ix small long byte).markets,
          m.writable ∧ (marketAt (h.call op ix small long byte).c m.key).marketId ≠ 0) ∧
        (h.call op ix small long byte).markets.map (·.key) = Exit.keysOf c p :=
    by
    have h_use := settle_writable h op ix small long byte
    subst byte
    simp_all only [ne_eq, not_false_eq_true, and_self, implies_true]
  have hf :
    (h.call op ix small long byte).c = c ∧
      (h.call op ix small long byte).pid = pid ∧
        (h.call op ix small long byte).dex.key = dex ∧
          (h.call op ix small long byte).portfolio.key = p ∧
            (h.call op ix small long byte).mine = positions c p :=
    by
    have h_use := settle_call_fields h op ix small long byte
    subst byte
    simp_all only [ne_eq, and_self]
  have hcomp :
    (List.map (fun k : AttemptAccount Rec.Market => (marketAt c k.key).marketId.toNat)
        (h.call op ix small long byte).markets) =
      List.map (fun k => (marketAt c k).marketId.toNat) (Exit.keysOf c p) :=
    by
    have h_use := hw.2.2
    have h_lem := @List.map_map.{0, 0, 0}
    have h_lem_1 := @Function.comp_def.{1, 1, 1}
    have h_lem_2 := @Function.comp_def.{1, 1, 0}
    subst byte
    simp_all only [List.map_map, implies_true, Function.comp_def, ne_eq, and_true]
    obtain ⟨left, right⟩ := hw
    obtain ⟨left_1, right_1⟩ := hf
    obtain ⟨left_2, right_1⟩ := right_1
    obtain ⟨left_3, right_1⟩ := right_1
    obtain ⟨left_4, right_1⟩ := right_1
    (grind [List.map_map, Function.comp_def])
  have hrising :
    ((h.call op ix small long byte).markets.map fun k =>
          (marketAt (h.call op ix small long byte).c k.key).marketId.toNat).Pairwise
      (· < ·) :=
    by
    have h_use := h.rising
    have h_use_1 := hcomp
    have h_use_2 := hf.1
    subst byte
    simp_all only [ne_eq, true_and]
  have hperm :
    ((h.call op ix small long byte).markets.map (·.key)).Perm
      ((h.call op ix small long byte).mine.map (·.market)) :=
    by
    have h_use := hw.2.2
    have h_use_1 := hf.2.2.2.2
    have h_lem := @Exit.Holder.keys_perm
    subst byte
    simp_all only [ne_eq, and_true]
  have h_use := Proofs.PortfolioWorkable.oneOfThemWorks (h.call op ix small long byte) vault
  have h_use_1 := hw
  have h_use_2 := h.ready.sane
  have h_use_3 := h.ready.backed
  have h_use_4 := h.ready.few
  have h_use_5 := h.there
  have h_use_6 := h.is
  have h_use_7 := hperm
  have h_use_8 := hrising
  have h_use_9 := hf
  subst byte
  simp_all only [ne_eq, true_and, and_true, and_self, implies_true, forall_exists_index, and_imp,
    forall_const, not_false_eq_true, r]
  obtain ⟨left, right⟩ := h_use
  obtain ⟨left_1, right_1⟩ := h_use_1
  obtain ⟨left_2, right_2⟩ := h_use_9
  obtain ⟨left_3, right_1⟩ := right_1
  obtain ⟨left_4, right_2⟩ := right_2
  obtain ⟨left_5, right_2⟩ := right_2
  obtain ⟨left_6, right_2⟩ := right_2
  apply And.intro
  · intro a a_1
    subst a
    simp_all only [not_false_eq_true, implies_true, forall_const, false_implies]
    apply left
    rfl
  · intro a x a_1 a_2 a_3
    subst a
    simp_all only [implies_true, forall_const]
    apply right
    · rfl
    (rotate_left 1;
      (focus { exact a_2
        });
      rotate_right 1)
    · simp_all only

private theorem settle_of_call {op : UInt8} {c : Chain} {pid dex vault p : Pubkey}
    (keeps : Exit.KeepsCounts) (h : Exit.Holder c pid dex vault p)
    (r : Audit.PortfolioText.Call op) (which : r.isRefresh ∨ r.isClose) (nobody : r.sg = [])
    (ok : r.ok) (atC : r.c = c) (atPid : r.pid = pid) (atDex : r.dex.key = dex)
    (atP : r.portfolio.key = p) (atKeys : r.markets.map (·.key) = Exit.keysOf c p) :
    ∃ c', (∀ m c'', Unsigned pid c' m c'' → Unsigned pid c (m + 1) c'') ∧
      Exit.Ready c' pid dex vault ∧ Exit.Move c c' pid dex p ∧ Exit.Legs c' p ∧
      Headline.money c p ≤ Headline.money c' p + Audit.Exit.lossNow c p ∧
      (∀ mkt, MarketOf c pid dex mkt → (marketAt c mkt).status = STATUS_WINDDOWN →
        Exit.Paid c c' mkt p) ∧ WayInv c c' pid dex := by
  have hmoved :
    Exit.Ready r.after r.pid r.dex.key vault ∧
      Exit.Move r.c r.after r.pid r.dex.key r.portfolio.key ∧
        Exit.Legs r.after r.portfolio.key ∧
          Headline.money r.c r.portfolio.key ≤
              Headline.money r.after r.portfolio.key + Audit.Exit.lossNow r.c r.portfolio.key ∧
            (∀ mkt,
              MarketOf r.c r.pid r.dex.key mkt →
                (marketAt r.c mkt).status = STATUS_WINDDOWN →
                  Exit.Paid r.c r.after mkt r.portfolio.key) :=
    by
    have h_use :
      r.c = c →
        r.pid = pid →
          r.dex.key = dex →
            r.portfolio.key = p →
              Exit.Ready (Attempt.after r) pid dex vault ∧
                Exit.Move c (Attempt.after r) pid dex p ∧
                  Exit.Legs (Attempt.after r) p ∧
                    Headline.money c p ≤ Headline.money (Attempt.after r) p + Exit.lossNow c p ∧
                      ∀ (mkt : Pubkey),
                        MarketOf c pid dex mkt →
                          (marketAt c mkt).status = STATUS_WINDDOWN →
                            Exit.Paid c (Attempt.after r) mkt p :=
      fun (x_0 : r.c = c) (x_1 : r.pid = pid) (x_2 : r.dex.key = dex) (x_3 : r.portfolio.key = p) =>
      Exit.moved (fun {op : UInt8} => keeps) h r which ok x_0 x_1 x_2 x_3 atKeys
    subst atC atPid atDex atP
    simp_all only [forall_const, implies_true, and_self]
  have hinv : WayInv r.c r.after r.pid r.dex.key :=
    by
    have h_lem := @moved_inv_of
    subst atC atPid atDex atP
    have fwd : WayInv r.c (Attempt.after r) r.pid r.dex.key := moved_inv_of r h which ok atKeys
    simp_all only
  have h_use :
    ∀ {x_0 : Nat} {x_1 : Chain},
      Unsigned r.pid (Attempt.after r) x_0 x_1 → Unsigned r.pid r.c (x_0 + 1) x_1 :=
    Exit.of_call Percolator.Core.itself r nobody ok
  have h_use_1 := hmoved
  have h_use_2 := hinv
  set_option tactic.hygienic false in cases h_case_54 : atC
  set_option tactic.hygienic false in cases h_case_55 : atPid
  set_option tactic.hygienic false in cases h_case_56 : atDex
  subst atP h_case_54 h_case_55 h_case_56
  simp_all only [implies_true, and_self]
  obtain ⟨left, right⟩ := h_use_1
  obtain ⟨left_1, right⟩ := right
  obtain ⟨left_2, right⟩ := right
  obtain ⟨left_3, right⟩ := right
  (grind [])

private theorem settle_pos_ok {c : Chain} {pid dex vault p : Pubkey}
    (h : Exit.Holder c pid dex vault p) (can : Exit.Settles c p)
    (small : (⟨#[IxOp.liquidate]⟩ : ByteArray).size ≤ 2)
    (long : (0 : UInt64).toNat < (⟨#[IxOp.liquidate]⟩ : ByteArray).size)
    (byte : byteArrayRead ⟨#[IxOp.liquidate]⟩ 0 = IxOp.liquidate)
    (broke : ∃ l ∈ positions c p,
      (h.call IxOp.liquidate ⟨#[IxOp.liquidate]⟩ small long byte).Broke l) :
    (h.call IxOp.liquidate ⟨#[IxOp.liquidate]⟩ small long byte).ok := by
  have hw :
    (h.call IxOp.liquidate ⟨#[IxOp.liquidate]⟩ small long byte).markets.map (·.key) =
      Exit.keysOf c p :=
    by
    have h_lem := @settle_writable
    have h_lem_1 := @Exit.flat_not_broke
    have fwd :
      have r := h.call IxOp.liquidate { data := #[IxOp.liquidate] : ByteArray } small long byte;
      r.portfolio.writable ∧
        (∀ (m : AttemptAccount Rec.Market),
            m ∈ r.markets → m.writable ∧ (marketAt r.c m.key).marketId ≠ 0) ∧
          List.map (fun (x : AttemptAccount Rec.Market) => x.key) r.markets = Exit.keysOf c p :=
      settle_writable h IxOp.liquidate { data := #[IxOp.liquidate] } small long byte
    simp_all only [Exit.Settles, UInt64.toNat_zero, ne_eq]
  have hf :
    (h.call IxOp.liquidate ⟨#[IxOp.liquidate]⟩ small long byte).c = c ∧
      (h.call IxOp.liquidate ⟨#[IxOp.liquidate]⟩ small long byte).pid = pid ∧
        (h.call IxOp.liquidate ⟨#[IxOp.liquidate]⟩ small long byte).dex.key = dex ∧
          (h.call IxOp.liquidate ⟨#[IxOp.liquidate]⟩ small long byte).portfolio.key = p ∧
            (h.call IxOp.liquidate ⟨#[IxOp.liquidate]⟩ small long byte).mine = positions c p :=
    by
    have h_lem := @settle_call_fields
    have h_lem_1 := @Exit.flat_not_broke
    have fwd :
      have r := h.call IxOp.liquidate { data := #[IxOp.liquidate] : ByteArray } small long byte;
      r.c = c ∧ r.pid = pid ∧ r.dex.key = dex ∧ r.portfolio.key = p ∧ r.mine = positions c p :=
      settle_call_fields h IxOp.liquidate { data := #[IxOp.liquidate] } small long byte
    simp_all only [Exit.Settles, UInt64.toNat_zero, and_self]
  have h_use := (settle_works h IxOp.liquidate ⟨#[IxOp.liquidate]⟩ small long byte).2 rfl
  have h_use_1 := h.ready.sane.2.1 p h.is
  have h_use_2 := can
  have h_use_3 := broke
  have h_lem := @Exit.flat_not_broke
  simp_all only [Exit.Settles, PortfolioText.Call.m, forall_const, ne_eq, Nat.reducePow,
    implies_true]
  obtain ⟨left, right⟩ := hf
  obtain ⟨left_1, right_1⟩ := h_use_1
  obtain ⟨w, h_1⟩ := h_use_3
  obtain ⟨left_2, right⟩ := right
  obtain ⟨left_3, right_1⟩ := right_1
  obtain ⟨left_4, right_2⟩ := h_1
  obtain ⟨left_5, right⟩ := right
  obtain ⟨left_6, right_1⟩ := right_1
  obtain ⟨left_7, right⟩ := right
  (grind [Exit.flat_not_broke, Exit.Settles, Audit.PortfolioText.Call.m, AttemptAccount.before])

private theorem settle_pos (keeps : Exit.KeepsCounts) {c : Chain} {pid dex vault p : Pubkey}
    (h : Exit.Holder c pid dex vault p) (can : Exit.Settles c p)
    (small : (⟨#[IxOp.liquidate]⟩ : ByteArray).size ≤ 2)
    (long : (0 : UInt64).toNat < (⟨#[IxOp.liquidate]⟩ : ByteArray).size)
    (byte : byteArrayRead ⟨#[IxOp.liquidate]⟩ 0 = IxOp.liquidate)
    (broke : ∃ l ∈ positions c p,
      (h.call IxOp.liquidate ⟨#[IxOp.liquidate]⟩ small long byte).Broke l) :
    ∃ c', (∀ m c'', Unsigned pid c' m c'' → Unsigned pid c (m + 1) c'') ∧
      Exit.Ready c' pid dex vault ∧ Exit.Move c c' pid dex p ∧ Exit.Legs c' p ∧
      Headline.money c p ≤ Headline.money c' p + Audit.Exit.lossNow c p ∧
      (∀ mkt, MarketOf c pid dex mkt → (marketAt c mkt).status = STATUS_WINDDOWN →
        Exit.Paid c c' mkt p) ∧ WayInv c c' pid dex := by
  have hok : (h.call IxOp.liquidate ⟨#[IxOp.liquidate]⟩ small long byte).ok :=
    by
    have h_use := can
    have h_use_1 := broke
    have h_lem := @settle_pos_ok
    simp_all only [UInt64.toNat_zero, forall_exists_index, and_imp]
    obtain ⟨w, h_1⟩ := h_use_1
    obtain ⟨left, right⟩ := h_1
    (grind [settle_pos_ok])
  have hw :
    (h.call IxOp.liquidate ⟨#[IxOp.liquidate]⟩ small long byte).markets.map (·.key) =
      Exit.keysOf c p :=
    by
    have h_lem := @settle_writable
    have fwd :
      have r := h.call IxOp.liquidate { data := #[IxOp.liquidate] : ByteArray } small long byte;
      r.portfolio.writable ∧
        (∀ (m : AttemptAccount Rec.Market),
            m ∈ r.markets → m.writable ∧ (marketAt r.c m.key).marketId ≠ 0) ∧
          List.map (fun (x : AttemptAccount Rec.Market) => x.key) r.markets = Exit.keysOf c p :=
      settle_writable h IxOp.liquidate { data := #[IxOp.liquidate] } small long byte
    simp_all only [UInt64.toNat_zero, ne_eq]
  have hf :
    (h.call IxOp.liquidate ⟨#[IxOp.liquidate]⟩ small long byte).c = c ∧
      (h.call IxOp.liquidate ⟨#[IxOp.liquidate]⟩ small long byte).pid = pid ∧
        (h.call IxOp.liquidate ⟨#[IxOp.liquidate]⟩ small long byte).dex.key = dex ∧
          (h.call IxOp.liquidate ⟨#[IxOp.liquidate]⟩ small long byte).portfolio.key = p ∧
            (h.call IxOp.liquidate ⟨#[IxOp.liquidate]⟩ small long byte).mine = positions c p :=
    by
    have h_lem := @settle_call_fields
    have fwd :
      have r := h.call IxOp.liquidate { data := #[IxOp.liquidate] : ByteArray } small long byte;
      r.c = c ∧ r.pid = pid ∧ r.dex.key = dex ∧ r.portfolio.key = p ∧ r.mine = positions c p :=
      settle_call_fields h IxOp.liquidate { data := #[IxOp.liquidate] } small long byte
    simp_all only [UInt64.toNat_zero, and_self]
  have hsg : (h.call IxOp.liquidate ⟨#[IxOp.liquidate]⟩ small long byte).sg = [] := by
    simp_all only [Exit.Holder.call, true_and]
  have h_use :=
    settle_of_call keeps h (h.call IxOp.liquidate ⟨#[IxOp.liquidate]⟩ small long byte) (.inr rfl)
      hsg hok hf.1 hf.2.1 hf.2.2.1 hf.2.2.2.1 hw
  simp_all only

private theorem settle_neg (keeps : Exit.KeepsCounts) {c : Chain} {pid dex vault p : Pubkey}
    (h : Exit.Holder c pid dex vault p)
    (small0 : (⟨#[IxOp.refreshLeg]⟩ : ByteArray).size ≤ 2)
    (long0 : (0 : UInt64).toNat < (⟨#[IxOp.refreshLeg]⟩ : ByteArray).size)
    (byte0 : byteArrayRead ⟨#[IxOp.refreshLeg]⟩ 0 = IxOp.refreshLeg)
    (small1 : (⟨#[IxOp.liquidate]⟩ : ByteArray).size ≤ 2)
    (long1 : (0 : UInt64).toNat < (⟨#[IxOp.liquidate]⟩ : ByteArray).size)
    (byte1 : byteArrayRead ⟨#[IxOp.liquidate]⟩ 0 = IxOp.liquidate)
    (none_ : ¬ ∃ l ∈ positions c p,
      (h.call IxOp.liquidate ⟨#[IxOp.liquidate]⟩ small1 long1 byte1).Broke l) :
    ∃ c', (∀ m c'', Unsigned pid c' m c'' → Unsigned pid c (m + 1) c'') ∧
      Exit.Ready c' pid dex vault ∧ Exit.Move c c' pid dex p ∧ Exit.Legs c' p ∧
      Headline.money c p ≤ Headline.money c' p + Audit.Exit.lossNow c p ∧
      (∀ mkt, MarketOf c pid dex mkt → (marketAt c mkt).status = STATUS_WINDDOWN →
        Exit.Paid c c' mkt p) ∧ WayInv c c' pid dex := by
  have hw :
    (h.call IxOp.refreshLeg ⟨#[IxOp.refreshLeg]⟩ small0 long0 byte0).markets.map (·.key) =
      Exit.keysOf c p :=
    by
    have h_use := (settle_writable h IxOp.refreshLeg ⟨#[IxOp.refreshLeg]⟩ small0 long0 byte0).2.2
    simp_all only [not_exists, not_and]
  have hf0 :
    (h.call IxOp.refreshLeg ⟨#[IxOp.refreshLeg]⟩ small0 long0 byte0).c = c ∧
      (h.call IxOp.refreshLeg ⟨#[IxOp.refreshLeg]⟩ small0 long0 byte0).pid = pid ∧
        (h.call IxOp.refreshLeg ⟨#[IxOp.refreshLeg]⟩ small0 long0 byte0).dex.key = dex ∧
          (h.call IxOp.refreshLeg ⟨#[IxOp.refreshLeg]⟩ small0 long0 byte0).portfolio.key = p ∧
            (h.call IxOp.refreshLeg ⟨#[IxOp.refreshLeg]⟩ small0 long0 byte0).mine = positions c p :=
    by
    have h_use := settle_call_fields h IxOp.refreshLeg ⟨#[IxOp.refreshLeg]⟩ small0 long0 byte0
    simp_all only [not_exists, not_and, and_self]
  have hf1 :
    (h.call IxOp.liquidate ⟨#[IxOp.liquidate]⟩ small1 long1 byte1).c = c ∧
      (h.call IxOp.liquidate ⟨#[IxOp.liquidate]⟩ small1 long1 byte1).pid = pid ∧
        (h.call IxOp.liquidate ⟨#[IxOp.liquidate]⟩ small1 long1 byte1).dex.key = dex ∧
          (h.call IxOp.liquidate ⟨#[IxOp.liquidate]⟩ small1 long1 byte1).portfolio.key = p ∧
            (h.call IxOp.liquidate ⟨#[IxOp.liquidate]⟩ small1 long1 byte1).mine = positions c p :=
    by
    have h_use := settle_call_fields h IxOp.liquidate ⟨#[IxOp.liquidate]⟩ small1 long1 byte1
    simp_all only [not_exists, not_and, and_self]
  have hsg : (h.call IxOp.refreshLeg ⟨#[IxOp.refreshLeg]⟩ small0 long0 byte0).sg = [] := by
    simp_all only [Exit.Holder.call, not_exists, not_and, true_and]
  have hok : (h.call IxOp.refreshLeg ⟨#[IxOp.refreshLeg]⟩ small0 long0 byte0).ok :=
    by
    have h_use := (settle_works h IxOp.refreshLeg ⟨#[IxOp.refreshLeg]⟩ small0 long0 byte0).1 rfl
    have h_use_1 := none_
    have h_use_2 := hf0
    have h_use_3 := hf1
    have h_lem := @Exit.broke_same
    simp_all only [not_false_eq_true, and_self, not_exists, not_and]
    obtain ⟨left, right⟩ := h_use_2
    obtain ⟨left_1, right_1⟩ := h_use_3
    obtain ⟨left_2, right⟩ := right
    obtain ⟨left_3, right_1⟩ := right_1
    obtain ⟨left_4, right⟩ := right
    obtain ⟨left_5, right_1⟩ := right_1
    obtain ⟨left_6, right⟩ := right
    obtain ⟨left_7, right_1⟩ := right_1
    (grind [Exit.broke_same])
  have h_use :=
    settle_of_call keeps h (h.call IxOp.refreshLeg ⟨#[IxOp.refreshLeg]⟩ small0 long0 byte0)
      (.inl rfl) hsg hok hf0.1 hf0.2.1 hf0.2.2.1 hf0.2.2.2.1 hw
  simp_all only [not_exists, not_and]

private theorem settle_inv (keeps : Exit.KeepsCounts) {c : Chain} {pid dex vault p : Pubkey}
    (h : Exit.Holder c pid dex vault p) (can : Exit.Settles c p) :
    ∃ c', (∀ m c'', Unsigned pid c' m c'' → Unsigned pid c (m + 1) c'') ∧
      Exit.Ready c' pid dex vault ∧ Exit.Move c c' pid dex p ∧ Exit.Legs c' p ∧
      Headline.money c p ≤ Headline.money c' p + Audit.Exit.lossNow c p ∧
      (∀ mkt, MarketOf c pid dex mkt → (marketAt c mkt).status = STATUS_WINDDOWN →
        Exit.Paid c c' mkt p) ∧ WayInv c c' pid dex := by
  have h0 :
    (⟨#[IxOp.refreshLeg]⟩ : ByteArray).size ≤ 2 ∧
      (0 : UInt64).toNat < (⟨#[IxOp.refreshLeg]⟩ : ByteArray).size ∧
        byteArrayRead ⟨#[IxOp.refreshLeg]⟩ 0 = IxOp.refreshLeg :=
    by
    have h_use := single_ix_ok IxOp.refreshLeg
    simp_all only [UInt64.toNat_zero, and_self]
  have h1 :
    (⟨#[IxOp.liquidate]⟩ : ByteArray).size ≤ 2 ∧
      (0 : UInt64).toNat < (⟨#[IxOp.liquidate]⟩ : ByteArray).size ∧
        byteArrayRead ⟨#[IxOp.liquidate]⟩ 0 = IxOp.liquidate :=
    by
    have h_use := single_ix_ok IxOp.liquidate
    simp_all only [UInt64.toNat_zero, and_self]
  have h_use := settle_pos keeps h can h1.1 h1.2.1 h1.2.2
  have h_use_1 := settle_neg keeps h h0.1 h0.2.1 h0.2.2 h1.1 h1.2.1 h1.2.2
  by_cases h_case_78 :
    ∃ l ∈ positions c p, (h.call IxOp.liquidate ⟨#[IxOp.liquidate]⟩ h1.1 h1.2.1 h1.2.2).Broke l
  · have fwd :
      ∃ (c' : Chain),
        (∀ (m : Nat) (c'' : Chain), Unsigned pid c' m c'' → Unsigned pid c (m + 1) c'') ∧
          Exit.Ready c' pid dex vault ∧
            Exit.Move c c' pid dex p ∧
              Exit.Legs c' p ∧
                Headline.money c p ≤ Headline.money c' p + Exit.lossNow c p ∧
                  (∀ (mkt : Pubkey),
                      MarketOf c pid dex mkt →
                        (marketAt c mkt).status = STATUS_WINDDOWN → Exit.Paid c c' mkt p) ∧
                    WayInv c c' pid dex :=
      h_use h_case_78
    simp_all only [UInt64.toNat_zero, imp_self, not_true_eq_false, implies_true]
  · have fwd :
      ∃ (c' : Chain),
        (∀ (m : Nat) (c'' : Chain), Unsigned pid c' m c'' → Unsigned pid c (m + 1) c'') ∧
          Exit.Ready c' pid dex vault ∧
            Exit.Move c c' pid dex p ∧
              Exit.Legs c' p ∧
                Headline.money c p ≤ Headline.money c' p + Exit.lossNow c p ∧
                  (∀ (mkt : Pubkey),
                      MarketOf c pid dex mkt →
                        (marketAt c mkt).status = STATUS_WINDDOWN → Exit.Paid c c' mkt p) ∧
                    WayInv c c' pid dex :=
      h_use_1 h_case_78
    simp_all only [UInt64.toNat_zero, not_true_eq_false, implies_true, not_false_eq_true, imp_self,
      not_exists, not_and]

private theorem clear_fits {c : Chain} {pid dex vault p mkt : Pubkey}
    (h : Exit.Holder c pid dex vault p) (is : MarketOf c pid dex mkt) :
    AgaveTxBounds c [Exit.writable mkt, Exit.writable p] [] ⟨#[IxOp.clearDeadLeg]⟩ := by
  have hne : mkt ≠ p := by
    have h_use := is.2.1
    have h_use_1 := h.is.2.1
    simp_all only [MarketOf, true_and, UInt64.toNat_add, UInt64.toNat_mul, Nat.reducePow,
      Nat.add_mod_mod, ne_eq]
    obtain ⟨left, right⟩ := is
    obtain ⟨left_1, right⟩ := right
    subst left right
    apply Not.intro
    intro a
    subst a
    simp_all only
    exact absurd h_use (by decide)
  have hnodup : ([Exit.writable mkt, Exit.writable p].map TxAccMeta.key).Nodup :=
    by
    have h_use := hne
    simp_all only [ne_eq, not_false_eq_true, Exit.writable, List.map_cons, List.map_nil,
      List.nodup_cons, List.mem_cons, List.not_mem_nil, or_self, List.nodup_nil, and_self]
  have h_use :
    ∀ {x_0 : List TxAccMeta} {x_1 : ByteArray},
      x_0.length ≤ 2 →
        x_1.size ≤ 2 → (List.map TxAccMeta.key x_0).Nodup → AgaveTxBounds c x_0 [] x_1 :=
    Exit.setup (pid := pid) h.ready.sizes
  have h_use_1 := hnodup
  simp_all only [ne_eq, List.map_cons, List.map_nil, List.nodup_cons, List.mem_cons,
    List.not_mem_nil, or_false, not_false_eq_true, List.nodup_nil, and_self, and_true, or_self,
    List.length_cons, List.length_nil, Nat.zero_add, Nat.reduceAdd, Std.le_refl]
  (grind [ByteArray.size])

private theorem clear_opcode :
    (0 : UInt64).toNat < (⟨#[IxOp.clearDeadLeg]⟩ : ByteArray).size ∧
      byteArrayRead ⟨#[IxOp.clearDeadLeg]⟩ 0 = IxOp.clearDeadLeg := by
  decide

private def clearCall {c : Chain} {pid dex vault p mkt : Pubkey}
    (h : Exit.Holder c pid dex vault p) (is : MarketOf c pid dex mkt) :
    Audit.ClearPosition.Call :=
  { c := c, pid := pid, sg := [], ix := ⟨#[IxOp.clearDeadLeg]⟩,
    metas := [Exit.writable mkt, Exit.writable p], cpi := defaultCpiHandler, linked := [],
    returns := fun _ _ => none, enough := Nat.le_refl _, fits := clear_fits h is,
    opcode := clear_opcode, policy := defaultCpiHandler_satisfies_cpiPolicyNested _,
    unlinked := unlinked_nil }

private theorem clearCall_ok {c : Chain} {pid dex vault p mkt : Pubkey}
    (h : Exit.Holder c pid dex vault p) (is : MarketOf c pid dex mkt)
    (winding : (marketAt c mkt).status = STATUS_WINDDOWN) (legs : Exit.Legs c p)
    {l : Rec.Leg} (inside : l ∈ positions c p) (here : l.market = mkt)
    (open_ : l.side ≠ SIDE_FLAT) :
    (clearCall h is).ok := by
  have hdex : (clearCall h is).dex = dex :=
    by
    have h_use := h.is.2.2.2
    subst here h_use
    simp_all only [ne_eq, ClearPosition.Call.dex, ClearPosition.Call.h, AttemptAccount.before,
      ClearPosition.Call.pfl, Attempt.account, Attempt.accountAt, clearCall, Fin.val_one,
      List.getElem_cons_succ, List.getElem_cons_zero, List.not_mem_nil]
    rfl
  have hw0 : (clearCall h is).mkt.writable :=
    by
    subst here
    simp_all only [ne_eq, clearCall, Exit.writable, ClearPosition.Call.mkt, Attempt.account,
      Attempt.accountAt, Fin.val_zero, List.getElem_cons_zero, List.not_mem_nil, metaIsWritable,
      List.any_cons, BEq.rfl, Bool.and_self, Bool.and_true, List.any_nil, Bool.or_false,
      Bool.true_or]
  have hw1 : (clearCall h is).pfl.writable :=
    by
    subst here
    simp_all only [ne_eq, clearCall, Exit.writable, Attempt.account, Attempt.accountAt,
      Fin.val_zero, List.getElem_cons_zero, List.not_mem_nil, metaIsWritable, List.any_cons,
      BEq.rfl, Bool.and_self, Bool.and_true, List.any_nil, Bool.or_false, Bool.true_or,
      ClearPosition.Call.pfl, Fin.val_one, List.getElem_cons_succ, Bool.or_true]
  have hfields :
    (clearCall h is).c = c ∧
      (clearCall h is).pid = pid ∧
        (clearCall h is).mkt.key = mkt ∧
          (clearCall h is).pfl.key = p ∧
            (clearCall h is).metas.length = 2 ∧ (clearCall h is).ix.size = 1 :=
    by
    subst here
    simp_all only [ne_eq, clearCall, Exit.writable, ClearPosition.Call.mkt, Attempt.account,
      Attempt.accountAt, Fin.val_zero, List.getElem_cons_zero, List.not_mem_nil,
      ClearPosition.Call.pfl, Fin.val_one, List.getElem_cons_succ, List.length_cons,
      List.length_nil, Nat.zero_add, Nat.reduceAdd, ByteArray.size, List.size_toArray, and_self]
  have honly : Audit.ClearPosition.OnlyDeadOrWindingDown (clearCall h is) l :=
    by
    have h_use := hfields
    have h_use_1 := hdex
    have h_use_2 := is
    have h_use_3 := inside
    have h_use_4 := here
    have h_use_5 := open_
    have h_use_6 := (legs l inside).2 open_
    have h_use_7 := winding
    subst here
    simp_all only [ne_eq, not_false_eq_true, ClearPosition.Call.mkt, Attempt.account,
      Attempt.accountAt, Fin.val_zero, Fin.val_one, and_self, and_true, true_and,
      ClearPosition.OnlyDeadOrWindingDown, ClearPosition.Call.m, AttemptAccount.before]
    obtain ⟨left, right⟩ := hfields
    obtain ⟨left_1, right_1⟩ := h_use
    obtain ⟨left_2, right_1⟩ := right_1
    obtain ⟨left_3, right_1⟩ := right_1
    apply And.intro
    · rfl
    · apply Or.inl
      exact h_use_7
  have h_use := Proofs.ClearPosition.itWorks (clearCall h is) l vault
  have h_use_1 := hfields
  have h_use_2 := hw0
  have h_use_3 := hw1
  have h_use_4 := hdex
  have h_use_5 := h.ready.sane
  have h_use_6 := h.ready.backed
  have h_use_7 := h.is
  have h_use_8 := honly
  subst here
  simp_all only [ne_eq, and_self, forall_const]

private theorem clearCall_iff {c c' : Chain} {pid dex mkt p : Pubkey}
    (is : MarketOf c pid dex mkt) (is' : MarketOf c' pid dex mkt)
    (isP : PortfolioOf c pid dex p) (isP' : PortfolioOf c' pid dex p)
    (out : ∀ k, k ≠ mkt → k ≠ p → c'.acctOrEmpty k = c.acctOrEmpty k) (k : Pubkey) :
    (MarketOf c' pid dex k ↔ MarketOf c pid dex k) ∧
      (PortfolioOf c' pid dex k ↔ PortfolioOf c pid dex k) := by
  have hne : mkt ≠ p := by
    have h_use := is.2.1
    have h_use_1 := isP.2.1
    simp_all only [MarketOf, marketAt, true_and, PortfolioOf, UInt64.toNat_add, UInt64.toNat_mul,
      Nat.reducePow, Nat.add_mod_mod, portfolioAt, ne_eq]
    obtain ⟨left, right⟩ := is
    obtain ⟨left_1, right_1⟩ := is'
    obtain ⟨left_2, right_2⟩ := isP
    obtain ⟨left_3, right_3⟩ := isP'
    obtain ⟨left_4, right⟩ := right
    obtain ⟨left_5, right_1⟩ := right_1
    obtain ⟨left_6, right_2⟩ := right_2
    obtain ⟨left_7, right_3⟩ := right_3
    obtain ⟨left_8, right_1⟩ := right_1
    obtain ⟨left_9, right_3⟩ := right_3
    subst left right
    apply Not.intro
    intro a
    subst a
    simp_all only [not_false_eq_true, forall_const]
    exact absurd h_use (by decide)
  have h_use := is
  have h_use_1 := is'
  have h_use_2 := isP
  have h_use_3 := isP'
  have h_use_4 := out k
  by_cases h_case_101 : k = mkt
  · by_cases h_case_102 : k = p
    · subst h_case_101 h_case_102
      simp_all only [MarketOf, marketAt, and_self, PortfolioOf, UInt64.toNat_add, UInt64.toNat_mul,
        Nat.reducePow, Nat.add_mod_mod, portfolioAt, true_and, ne_eq, not_false_eq_true,
        forall_const, not_true_eq_false]
    · subst h_case_101
      simp_all only [PortfolioOf, UInt64.toNat_add, UInt64.toNat_mul, Nat.reducePow,
        Nat.add_mod_mod, portfolioAt, and_self, not_false_eq_true, MarketOf, marketAt, ne_eq,
        not_true_eq_false, imp_self, implies_true, true_and, and_congr_right_iff]
      intro a a_1
      simp_all only
      obtain ⟨left, right⟩ := isP
      obtain ⟨left_1, right_1⟩ := isP'
      obtain ⟨left_2, right_2⟩ := is
      obtain ⟨left_3, right_3⟩ := is'
      obtain ⟨left_4, right⟩ := right
      obtain ⟨left_5, right_1⟩ := right_1
      obtain ⟨left_6, right_2⟩ := right_2
      obtain ⟨left_7, right_3⟩ := right_3
      obtain ⟨left_8, right⟩ := right
      obtain ⟨left_9, right_1⟩ := right_1
      obtain ⟨left_10, right_2⟩ := right_2
      obtain ⟨left_11, right_3⟩ := right_3
      subst left right
      exact absurd a (by decide)
  · by_cases h_case_102 : k = p
    · subst h_case_102
      simp_all only [MarketOf, marketAt, and_self, PortfolioOf, UInt64.toNat_add, UInt64.toNat_mul,
        Nat.reducePow, Nat.add_mod_mod, portfolioAt, ne_eq, not_false_eq_true, not_true_eq_false,
        implies_true, imp_self, true_and, and_congr_right_iff, and_true]
      intro a a_1
      simp_all only [not_false_eq_true]
      obtain ⟨left, right⟩ := is
      obtain ⟨left_1, right_1⟩ := is'
      obtain ⟨left_2, right_2⟩ := isP
      obtain ⟨left_3, right_3⟩ := isP'
      obtain ⟨left_4, right⟩ := right
      obtain ⟨left_5, right_1⟩ := right_1
      obtain ⟨left_6, right_2⟩ := right_2
      obtain ⟨left_7, right_3⟩ := right_3
      obtain ⟨left_8, right⟩ := right
      obtain ⟨left_9, right_1⟩ := right_1
      obtain ⟨left_10, right_2⟩ := right_2
      obtain ⟨left_11, right_3⟩ := right_3
      subst left right
      exact absurd a (by decide)
    · have fwd : c'.acctOrEmpty k = c.acctOrEmpty k := out k h_case_101 h_case_102
      simp_all only [MarketOf, marketAt, PortfolioOf, UInt64.toNat_add, UInt64.toNat_mul,
        Nat.reducePow, Nat.add_mod_mod, portfolioAt, ne_eq, and_self, not_false_eq_true, imp_self]

private theorem calm_of_others_eq (m m' : Rec.Market) (a b c d e : UInt64)
    (h : m' = { m with oiLong := a, oiShort := b, rawBasisLong := c, rawBasisShort := d, activeLegs := e }) :
    Exit.Calm m m' := by
  subst h
  simp_all only [Exit.Calm, true_or, index, implies_true, and_self]

private theorem others_fields (m m' : Rec.Market) (a b c d e : UInt64)
    (h : m' = { m with oiLong := a, oiShort := b, rawBasisLong := c, rawBasisShort := d, activeLegs := e }) :
    m'.realizedPool = m.realizedPool ∧ m'.insurance = m.insurance ∧
      m'.rewardAccrued = m.rewardAccrued ∧ m'.buffer = m.buffer ∧
      m'.totalPosPnl = m.totalPosPnl := by
  subst h
  simp_all only [and_self]

private theorem market_ne_portfolio {c : Chain} {pid dex m p : Pubkey}
    (hm : MarketOf c pid dex m) (hp : PortfolioOf c pid dex p) : m ≠ p := by
  have h_use := hm.2.1
  have h_use_1 := hp.2.1
  simp_all only [UInt64.toNat_add, UInt64.toNat_mul, Nat.reducePow, Nat.add_mod_mod, ne_eq]
  apply Not.intro
  intro a
  subst a
  simp_all only
  exact absurd h_use (by decide)

private theorem dex_ne_market' {c : Chain} {pid dex m : Pubkey}
    (hd : DexOf c pid dex) (hm : MarketOf c pid dex m) : dex ≠ m := by
  have h_use := hd.2.1
  have h_use_1 := hm.2.1
  simp_all only [ne_eq]
  apply Not.intro
  intro a
  subst a
  simp_all only
  exact absurd h_use (by decide)

private theorem dex_ne_portfolio' {c : Chain} {pid dex p : Pubkey}
    (hd : DexOf c pid dex) (hp : PortfolioOf c pid dex p) : dex ≠ p := by
  have h_use := hd.2.1
  have h_use_1 := hp.2.1
  simp_all only [UInt64.toNat_add, UInt64.toNat_mul, Nat.reducePow, Nat.add_mod_mod, ne_eq]
  apply Not.intro
  intro a
  subst a
  simp_all only
  exact absurd h_use (by decide)

private theorem onlySums_owner {h h' : Rec.Portfolio} (s : OnlySums h h') :
    h'.owner = h.owner := by
  (grind [OnlySums])

private theorem onlyDataChanges_size {R : Type} {a : AttemptAccount R}
    (h : a.OnlyDataChanges) : a.new.data.size = a.old.data.size := by
  (grind [AttemptAccount.OnlyDataChanges])

private theorem clearCall_mkt_size (r : Audit.ClearPosition.Call)
    (h : r.mkt.OnlyDataChanges) :
    (r.after.acctOrEmpty r.mkt.key).data.size = (r.c.acctOrEmpty r.mkt.key).data.size := by
  have h_use := onlyDataChanges_size h
  simp_all only [ClearPosition.Call.mkt, Attempt.account, Attempt.accountAt, Fin.val_zero]

private theorem clearCall_pfl_size (r : Audit.ClearPosition.Call)
    (h : r.pfl.OnlyDataChanges) :
    (r.after.acctOrEmpty r.pfl.key).data.size = (r.c.acctOrEmpty r.pfl.key).data.size := by
  have h_use := onlyDataChanges_size h
  simp_all only [ClearPosition.Call.pfl, Attempt.account, Attempt.accountAt, Fin.val_one]

private theorem othersKeep_owed_eq (r : Audit.ClearPosition.Call) (l : Rec.Leg)
    (h : Audit.ClearPosition.OthersKeepTheirs r l) :
    r.m'.realizedPool = r.m.realizedPool ∧ r.m'.insurance = r.m.insurance ∧
      r.m'.rewardAccrued = r.m.rewardAccrued ∧ r.m'.buffer = r.m.buffer ∧
      r.m'.totalPosPnl = r.m.totalPosPnl := by
  have h_lem := @others_fields
  (grind [others_fields, Audit.ClearPosition.OthersKeepTheirs])

private theorem clearCall_calm_mkt (r : Audit.ClearPosition.Call) (l : Rec.Leg)
    (h : Audit.ClearPosition.OthersKeepTheirs r l) :
    Exit.Calm (marketAt r.c r.mkt.key) (marketAt r.after r.mkt.key) := by
  have h_lem := @calm_of_others_eq
  (simp only [Audit.ClearPosition.OthersKeepTheirs, Audit.ClearPosition.Call.m,
      Audit.ClearPosition.Call.m', AttemptAccount.before, AttemptAccount.after, marketAt] at *)
  obtain ⟨left, right⟩ := h
  obtain ⟨left_1, right⟩ := right
  have fwd : Exit.Calm (r.mkt.read r.mkt.old.data) (r.mkt.read r.mkt.new.data) :=
    calm_of_others_eq (r.mkt.read r.mkt.old.data) (r.mkt.read r.mkt.new.data)
      (r.mkt.read r.mkt.new.data).oiLong (r.mkt.read r.mkt.new.data).oiShort
      (r.mkt.read r.mkt.new.data).rawBasisLong (r.mkt.read r.mkt.new.data).rawBasisShort
      (r.mkt.read r.mkt.new.data).activeLegs left
  exact fwd

private theorem clearCall_own_self (r : Audit.ClearPosition.Call) (l : Rec.Leg)
    (h : Audit.ClearPosition.MyMoneyIsFree r l) :
    (portfolioAt r.after r.pfl.key).owner = (portfolioAt r.c r.pfl.key).owner := by
  have h_lem := @onlySums_owner
  simp_all only [ClearPosition.MyMoneyIsFree, ClearPosition.Call.h', AttemptAccount.after,
    ClearPosition.Call.h, AttemptAccount.before, ne_eq, portfolioAt]
  obtain ⟨left, right⟩ := h
  obtain ⟨left_1, right⟩ := right
  have fwd : (r.pfl.read r.pfl.new.data).owner = (r.pfl.read r.pfl.old.data).owner :=
    onlySums_owner left_1
  exact fwd

private theorem clearCall_pos_self (r : Audit.ClearPosition.Call) (l : Rec.Leg)
    (only : Audit.ClearPosition.OnlyDeadOrWindingDown r l)
    (money : Audit.ClearPosition.MyMoneyIsFree r l) :
    ∀ l' ∈ positions r.after r.pfl.key,
      ∃ l0 ∈ positions r.c r.pfl.key, l0.market = l'.market := by
  intro l'
  intro _
  simp_all only [ClearPosition.OnlyDeadOrWindingDown, ne_eq, ClearPosition.MyMoneyIsFree]
  obtain ⟨left, right⟩ := only
  obtain ⟨left_1, right_1⟩ := money
  obtain ⟨left_2, right⟩ := right
  obtain ⟨left_3, right_1⟩ := right_1
  obtain ⟨left_4, right⟩ := right
  obtain ⟨left_5, right⟩ := right
  obtain ⟨left_6, right⟩ := right
  obtain ⟨left_7, right⟩ := right
  (grind [Audit.ClearPosition.OnlyDeadOrWindingDown, Audit.ClearPosition.MyMoneyIsFree])

private theorem clearCall_wayInv (r : Audit.ClearPosition.Call) {dex : Pubkey}
    (done : r.Happened) (is : MarketOf r.c r.pid dex r.mkt.key)
    (isP : PortfolioOf r.c r.pid dex r.pfl.key) (dexIs : r.dex = dex) :
    WayInv r.c r.after r.pid dex := by
  have hout : ∀ k, k ≠ r.mkt.key → k ≠ r.pfl.key → r.after.acctOrEmpty k = r.c.acctOrEmpty k :=
    by
    intro k
    intro _
    intro _
    have honly : r.OnlyChanges [r.mkt.key, r.pfl.key] :=
      by
      have h_use := (closes_with_money r done).2.2.2.2.2.2.1
      have h_lem := @WayInv.mk
      subst dexIs
      simp_all only [ne_eq]
    have h_use :
      ∀ {x_0 : Pubkey},
        ¬x_0 ∈ [r.mkt.key, r.pfl.key] → (Attempt.after r).acctOrEmpty x_0 = r.c.acctOrEmpty x_0 :=
      r.after_of_onlyChanges done.1 honly
    have h_lem := @WayInv.mk
    subst dexIs
    simp_all only [ne_eq, List.mem_cons, List.not_mem_nil, or_false, not_or, and_imp,
      not_false_eq_true]
  have hmkt' : MarketOf r.after r.pid dex r.mkt.key :=
    by
    have h_use := (closes_with_money r done).2.2.1
    have h_use_1 := dexIs
    have h_lem := @WayInv.mk
    subst dexIs
    simp_all only [ne_eq]
  have hpfl' : PortfolioOf r.after r.pid dex r.pfl.key :=
    by
    have h_use := (closes_with_money r done).2.2.2.1
    have h_use_1 := dexIs
    have h_lem := @WayInv.mk
    subst dexIs
    simp_all only [ne_eq]
  have hmkt_iff : ∀ k, MarketOf r.after r.pid dex k ↔ MarketOf r.c r.pid dex k :=
    by
    intro k
    have h_use := fun k => (clearCall_iff is hmkt' isP hpfl' hout k).1
    have h_lem := @WayInv.mk
    subst dexIs
    simp_all only [ne_eq]
  have hpfl_iff : ∀ k, PortfolioOf r.after r.pid dex k ↔ PortfolioOf r.c r.pid dex k :=
    by
    intro k
    have h_use := fun k => (clearCall_iff is hmkt' isP hpfl' hout k).2
    have h_lem := @WayInv.mk
    subst dexIs
    simp_all only [ne_eq]
  have hown_self : (portfolioAt r.after r.pfl.key).owner = (portfolioAt r.c r.pfl.key).owner :=
    by
    have h_use := (closes_with_money r done).1
    have h_lem := @clearCall_own_self
    have h_lem_1 := @WayInv.mk
    subst dexIs
    simp_all only [ne_eq]
    obtain ⟨w, h⟩ := h_use
    obtain ⟨left, right⟩ := h
    obtain ⟨left_1, right⟩ := right
    have fwd :
      (portfolioAt (Attempt.after r) r.pfl.key).owner = (portfolioAt r.c r.pfl.key).owner :=
      clearCall_own_self r w left_1
    simp_all only
  have hown :
    ∀ q, PortfolioOf r.c r.pid dex q → (portfolioAt r.after q).owner = (portfolioAt r.c q).owner :=
    by
    intro q
    intro _
    have h_use := hown_self
    have h_use_1 := hout
    have h_use_2 : ∀ {x_0 : Pubkey}, PortfolioOf r.c r.pid dex x_0 → r.mkt.key ≠ x_0 :=
      market_ne_portfolio is
    by_cases h_case_17 : q = r.pfl.key
    · have h_lem := @Ne.symm.{1}
      have h_lem_1 := @Ne.symm.{0}
      have h_lem_2 := @WayInv.mk
      subst dexIs h_case_17
      simp_all only [ne_eq, not_false_eq_true, implies_true, portfolioAt, not_true_eq_false,
        imp_self]
    · have h_lem := @Ne.symm.{1}
      have h_lem_1 := @Ne.symm.{0}
      have h_lem_2 := @WayInv.mk
      subst dexIs
      simp_all only [ne_eq, not_false_eq_true, implies_true, portfolioAt, not_true_eq_false,
        imp_self]
      (grind [portfolioAt, WayInv.mk])
  have hpos_self :
    ∀ l' ∈ positions r.after r.pfl.key, ∃ l0 ∈ positions r.c r.pfl.key, l0.market = l'.market :=
    by
    intro l'
    intro _
    have h_use := (closes_with_money r done).1
    have h_lem := @clearCall_pos_self
    have h_lem_1 := @WayInv.mk
    rename_i a
    subst dexIs
    simp_all only [ne_eq]
    obtain ⟨w, h⟩ := h_use
    obtain ⟨left, right⟩ := h
    obtain ⟨left_1, right⟩ := right
    have fwd : ∃ (l0 : Rec.Leg), l0 ∈ positions r.c r.pfl.key ∧ l0.market = l'.market :=
      clearCall_pos_self r w left left_1 l' a
    simp_all only
  have hpos :
    ∀ q,
      PortfolioOf r.c r.pid dex q →
        ∀ l' ∈ positions r.after q, ∃ l ∈ positions r.c q, l.market = l'.market :=
    by
    intro q
    intro _
    intro l'
    intro _
    have h_use := hpos_self
    have h_use_1 := hout
    have h_use_2 : ∀ {x_0 : Pubkey}, PortfolioOf r.c r.pid dex x_0 → r.mkt.key ≠ x_0 :=
      market_ne_portfolio is
    by_cases h_case_23 : q = r.pfl.key
    · have h_lem := @Ne.symm.{1}
      have h_lem_1 := @Ne.symm.{0}
      have h_lem_2 := @WayInv.mk
      rename_i a_1
      subst dexIs h_case_23
      have fwd : ∃ (l0 : Rec.Leg), l0 ∈ positions r.c r.pfl.key ∧ l0.market = l'.market :=
        hpos_self l' a_1
      simp_all only [ne_eq, not_false_eq_true, implies_true, positions, decide_not, List.mem_filter,
        List.mem_map, List.mem_range, Bool.not_eq_eq_eq_not, Bool.not_true, decide_eq_false_iff_not,
        and_imp, forall_exists_index, forall_apply_eq_imp_iff₂, not_true_eq_false, imp_self]
    · have h_lem := @Ne.symm.{1}
      have h_lem_1 := @Ne.symm.{0}
      have h_lem_2 := @WayInv.mk
      rename_i a_1
      subst dexIs
      simp_all only [ne_eq, not_false_eq_true, implies_true, positions, decide_not, List.mem_filter,
        List.mem_map, List.mem_range, Bool.not_eq_eq_eq_not, Bool.not_true, decide_eq_false_iff_not,
        and_imp, forall_exists_index, forall_apply_eq_imp_iff₂, not_true_eq_false, imp_self]
      obtain ⟨left, right⟩ := a_1
      obtain ⟨w, h⟩ := left
      obtain ⟨left, right_1⟩ := h
      subst right_1
      (grind [positions, WayInv.mk])
  have h_use := Exit.slot_after r done.1
  have h_use_1 := hmkt_iff
  have h_use_2 := hpfl_iff
  have h_use_3 := hout
  have h_use_4 := hown
  have h_use_5 := hpos
  have h_lem := @WayInv.mk
  subst dexIs
  simp_all only [ne_eq, not_false_eq_true, implies_true]
  apply @h_lem
  · simp_all only
  · intro k
    simp_all only
  · intro k
    simp_all only
  · intro k a a_1
    apply h_use_3
    · apply Not.intro
      intro a_2
      subst a_2
      simp_all only
    · apply Not.intro
      intro a_2
      subst a_2
      simp_all only
  · intro q a
    simp_all only
  · intro q a l' a_1
    simp_all only

private theorem clearCall_ready {vault : Pubkey} (r : Audit.ClearPosition.Call)
    (h : Exit.Holder r.c r.pid r.dex vault r.pfl.key) (done : r.Happened)
    (is : MarketOf r.c r.pid r.dex r.mkt.key) :
    Exit.Ready r.after r.pid r.dex vault := by
  have hnot_v : vault ∉ [r.mkt.key, r.pfl.key] :=
    by
    have h_use := h.ready.token
    have h_use_1 := is.2.1
    have h_use_2 := h.is.2.1
    simp_all only [UInt64.toNat_add, UInt64.toNat_mul, Nat.reducePow, Nat.add_mod_mod,
      List.mem_cons, List.not_mem_nil, or_false, not_or]
    (grind [])
  have hexact : Audit.Exact.ExactCounts r.after r.pid r.dex :=
    by
    have h_use := Proofs.Exact.clear_keeps r done h.ready.exact
    simp_all only [List.mem_cons, List.not_mem_nil, or_false, not_or]
  have hout : ∀ k ∉ [r.mkt.key, r.pfl.key], r.after.acctOrEmpty k = r.c.acctOrEmpty k :=
    by
    intro k
    intro _
    have honly : r.OnlyChanges [r.mkt.key, r.pfl.key] :=
      by
      have h_use := (closes_with_money r done).2.2.2.2.2.2.1
      simp_all only [List.mem_cons, List.not_mem_nil, or_false, not_or]
    have h_use :
      ∀ {x_0 : Pubkey},
        ¬x_0 ∈ [r.mkt.key, r.pfl.key] → (Attempt.after r).acctOrEmpty x_0 = r.c.acctOrEmpty x_0 :=
      r.after_of_onlyChanges done.1 honly
    rename_i a
    have fwd : (Attempt.after r).acctOrEmpty k = r.c.acctOrEmpty k := h_use a
    have fwd_1 : (Attempt.after r).acctOrEmpty vault = r.c.acctOrEmpty vault := h_use hnot_v
    simp_all only [List.mem_cons, List.not_mem_nil, or_false, not_or, and_imp, not_false_eq_true]
  have hsizes :
    ∀ k ∈ [r.mkt.key, r.pfl.key],
      (r.after.acctOrEmpty k).data.size = (r.c.acctOrEmpty k).data.size :=
    by
    intro k
    intro _
    have h_use := clearCall_mkt_size r (closes_with_money r done).2.2.2.2.1
    have h_use_1 := clearCall_pfl_size r (closes_with_money r done).2.2.2.2.2.1
    by_cases h_case_32 : k = r.mkt.key
    · subst h_case_32
      have fwd : (Attempt.after r).acctOrEmpty vault = r.c.acctOrEmpty vault := hout vault hnot_v
      simp_all only [List.mem_cons, List.not_mem_nil, or_false, not_or, and_imp, true_or,
        not_false_eq_true]
    · have fwd : (Attempt.after r).acctOrEmpty vault = r.c.acctOrEmpty vault := hout vault hnot_v
      simp_all only [List.mem_cons, List.not_mem_nil, or_false, not_or, and_imp, false_or,
        not_false_eq_true]
  have hsane : Sane r.after r.pid r.dex :=
    by
    have h_use := (closes_with_money r done).2.2.2.2.2.2.2
    have fwd : (Attempt.after r).acctOrEmpty vault = r.c.acctOrEmpty vault := hout vault hnot_v
    simp_all only [List.mem_cons, List.not_mem_nil, or_false, not_or, and_imp, forall_eq_or_imp,
      forall_eq, not_false_eq_true]
  have hbooked : MoneyBooked r.pid r.dex vault [r.mkt.key, r.pfl.key] r.c r.after :=
    by
    have h_use := (closes_with_money r done).2.1 r.dex vault hnot_v
    have fwd : (Attempt.after r).acctOrEmpty vault = r.c.acctOrEmpty vault := hout vault hnot_v
    simp_all only [List.mem_cons, List.not_mem_nil, or_false, not_or, and_imp, forall_eq_or_imp,
      forall_eq, not_false_eq_true]
  have hnodup : [r.mkt.key, r.pfl.key].Nodup :=
    by
    have h_use := market_ne_portfolio is h.is
    have fwd : (Attempt.after r).acctOrEmpty vault = r.c.acctOrEmpty vault := hout vault hnot_v
    simp_all only [List.mem_cons, List.not_mem_nil, or_false, not_or, and_imp, forall_eq_or_imp,
      forall_eq, ne_eq, not_false_eq_true, List.nodup_cons, or_self, List.nodup_nil, and_self]
  have h_use :
    (∀ (k : Pubkey),
        k ∈ [r.mkt.key, r.pfl.key] → MarketOf r.c r.pid r.dex k ∨ PortfolioOf r.c r.pid r.dex k) →
      Exit.Ready (Attempt.after r) r.pid r.dex vault :=
    fun
      (x_0 :
        ∀ (k : Pubkey),
          k ∈ [r.mkt.key, r.pfl.key] →
            MarketOf r.c r.pid r.dex k ∨ PortfolioOf r.c r.pid r.dex k) =>
    Exit.Ready.step h.ready hnodup x_0 hout hsizes hsane hexact hbooked
  have h_use_1 := is
  have h_use_2 := h.is
  have fwd : (Attempt.after r).acctOrEmpty vault = r.c.acctOrEmpty vault := hout vault hnot_v
  simp_all only [List.mem_cons, List.not_mem_nil, or_false, not_or, and_imp, forall_eq_or_imp,
    forall_eq, List.nodup_cons, not_false_eq_true, List.nodup_nil, and_self, and_true, true_or,
    or_true, implies_true, forall_const]

private theorem clearCall_calm (r : Audit.ClearPosition.Call) {dex : Pubkey}
    (done : r.Happened) (is : MarketOf r.c r.pid dex r.mkt.key)
    (isP : PortfolioOf r.c r.pid dex r.pfl.key) (dexIs : r.dex = dex) (k : Pubkey)
    (hk : MarketOf r.c r.pid r.dex k) :
    Exit.Calm (marketAt r.c k) (marketAt r.after k) := by
  have hout : ∀ q, q ≠ r.mkt.key → q ≠ r.pfl.key → r.after.acctOrEmpty q = r.c.acctOrEmpty q :=
    by
    intro q
    intro _
    intro _
    have honly : r.OnlyChanges [r.mkt.key, r.pfl.key] :=
      by
      have h_use := (closes_with_money r done).2.2.2.2.2.2.1
      have h_lem := @clearCall_calm_mkt
      have h_lem_1 := @Exit.Calm.refl
      subst dexIs
      simp_all only [ne_eq, marketAt]
    have h_use :
      ∀ {x_0 : Pubkey},
        ¬x_0 ∈ [r.mkt.key, r.pfl.key] → (Attempt.after r).acctOrEmpty x_0 = r.c.acctOrEmpty x_0 :=
      r.after_of_onlyChanges done.1 honly
    have h_lem := @clearCall_calm_mkt
    have h_lem_1 := @Exit.Calm.refl
    subst dexIs
    simp_all only [ne_eq, List.mem_cons, List.not_mem_nil, or_false, not_or, and_imp, marketAt,
      not_false_eq_true]
  have h_use := (closes_with_money r done).1
  have h_use_1 := hout
  have h_use_2 : ∀ (x_0 : Pubkey), MarketOf r.c r.pid dex x_0 → x_0 ≠ r.pfl.key :=
    fun (x_0 : Pubkey) (x_1 : MarketOf r.c r.pid dex x_0) => market_ne_portfolio x_1 isP
  have h_use_3 := dexIs
  have h_use_4 := hk
  by_cases h_case_48 : k = r.mkt.key
  · have h_lem := @clearCall_calm_mkt
    have h_lem_1 := @Exit.Calm.refl
    subst dexIs h_case_48
    simp_all only [ne_eq, not_false_eq_true, implies_true, marketAt]
    obtain ⟨w, h⟩ := h_use
    obtain ⟨left, right⟩ := h
    obtain ⟨left_1, right⟩ := right
    have fwd : Exit.Calm (marketAt r.c r.mkt.key) (marketAt (Attempt.after r) r.mkt.key) :=
      clearCall_calm_mkt r w right
    simp_all only [marketAt]
  · have h_lem := @clearCall_calm_mkt
    have h_lem_1 := @Exit.Calm.refl
    subst dexIs
    simp_all only [ne_eq, not_false_eq_true, implies_true, marketAt]

private theorem clearCall_move {vault : Pubkey} (r : Audit.ClearPosition.Call)
    (h : Exit.Holder r.c r.pid r.dex vault r.pfl.key) (done : r.Happened)
    (is : MarketOf r.c r.pid r.dex r.mkt.key) :
    Exit.Move r.c r.after r.pid r.dex r.pfl.key := by
  have hway : WayInv r.c r.after r.pid r.dex :=
    by
    have h_use := clearCall_wayInv r done is h.is rfl
    have h_lem := @Exit.Move.mk
    have h_lem_1 := @Ne.symm.{1}
    have h_lem_2 := @Ne.symm.{0}
    simp_all only [ne_eq, not_true_eq_false, implies_true, imp_self]
  have hcalm : ∀ k, MarketOf r.c r.pid r.dex k → Exit.Calm (marketAt r.c k) (marketAt r.after k) :=
    by
    intro k
    intro _
    have h_use := clearCall_calm r done is h.is rfl
    have h_lem := @Exit.Move.mk
    have h_lem_1 := @Ne.symm.{1}
    have h_lem_2 := @Ne.symm.{0}
    rename_i a
    have fwd : Exit.Calm (marketAt r.c k) (marketAt (Attempt.after r) k) := h_use k a
    have fwd_1 : Exit.Calm (marketAt r.c r.mkt.key) (marketAt (Attempt.after r) r.mkt.key) :=
      h_use r.mkt.key is
    simp_all only [ne_eq, not_true_eq_false, implies_true, imp_self]
  have hout : ∀ k, k ≠ r.mkt.key → k ≠ r.pfl.key → r.after.acctOrEmpty k = r.c.acctOrEmpty k :=
    by
    intro k
    intro _
    intro _
    have honly : r.OnlyChanges [r.mkt.key, r.pfl.key] :=
      by
      have h_use := (closes_with_money r done).2.2.2.2.2.2.1
      have h_lem := @Exit.Move.mk
      have h_lem_1 := @Ne.symm.{1}
      have h_lem_2 := @Ne.symm.{0}
      have fwd : Exit.Calm (marketAt r.c r.mkt.key) (marketAt (Attempt.after r) r.mkt.key) :=
        hcalm r.mkt.key is
      simp_all only [ne_eq, not_true_eq_false, implies_true, imp_self]
    have h_use :
      ∀ {x_0 : Pubkey},
        ¬x_0 ∈ [r.mkt.key, r.pfl.key] → (Attempt.after r).acctOrEmpty x_0 = r.c.acctOrEmpty x_0 :=
      r.after_of_onlyChanges done.1 honly
    have h_lem := @Exit.Move.mk
    have h_lem_1 := @Ne.symm.{1}
    have h_lem_2 := @Ne.symm.{0}
    have fwd : Exit.Calm (marketAt r.c r.mkt.key) (marketAt (Attempt.after r) r.mkt.key) :=
      hcalm r.mkt.key is
    simp_all only [ne_eq, List.mem_cons, List.not_mem_nil, or_false, not_or, and_imp,
      not_true_eq_false, implies_true, imp_self, not_false_eq_true]
  have h_use := hway.slot
  have h_use_1 := hway.marketIff
  have h_use_2 := hway.portfolioIff
  have h_use_3 := hcalm
  have h_use_4 := hway.untouched
  have h_use_5 := hout
  have h_use_6 : ∀ {x_0 : Pubkey}, PortfolioOf r.c r.pid r.dex x_0 → r.mkt.key ≠ x_0 :=
    market_ne_portfolio is
  have h_use_7 := dex_ne_market' h.there is
  have h_use_8 := dex_ne_portfolio' h.there h.is
  have h_lem := @Exit.Move.mk
  have h_lem_1 := @Ne.symm.{1}
  have h_lem_2 := @Ne.symm.{0}
  have fwd : Exit.Calm (marketAt r.c r.mkt.key) (marketAt (Attempt.after r) r.mkt.key) :=
    hcalm r.mkt.key is
  have fwd_1 : (Attempt.after r).acctOrEmpty r.dex = r.c.acctOrEmpty r.dex :=
    hout r.dex h_use_7 h_use_8
  simp_all only [implies_true, ne_eq, not_false_eq_true, not_true_eq_false, imp_self, and_self]
  have fwd : (Attempt.after r).acctOrEmpty r.dex = r.c.acctOrEmpty r.dex :=
    h_use_5 r.dex h_use_7 h_use_8
  simp_all only [not_false_eq_true, and_self, implies_true]
  apply @h_lem
  · simp_all only
  · intro k a
    have fwd : Exit.Calm (marketAt r.c k) (marketAt (Attempt.after r) k) := h_use_3 k a
    simp_all only [and_self]
  · intro k a
    simp_all only
  · intro k
    simp_all only
  · intro q a a_1
    have fwd : ¬r.mkt.key = q := h_use_6 a_1
    simp_all only [not_false_eq_true]
    (grind [Exit.Move.mk])
  · simp_all only [not_false_eq_true]

private theorem clearCall_money {vault : Pubkey} (r : Audit.ClearPosition.Call)
    (h : Exit.Holder r.c r.pid r.dex vault r.pfl.key) (done : r.Happened)
    (is : MarketOf r.c r.pid r.dex r.mkt.key) :
    Headline.money r.after r.pfl.key = Headline.money r.c r.pfl.key := by
  have hway : WayInv r.c r.after r.pid r.dex :=
    by
    have h_use := clearCall_wayInv r done is h.is rfl
    simp_all only
  have hnot_v : vault ∉ [r.mkt.key, r.pfl.key] :=
    by
    have h_use := h.ready.token
    have h_use_1 := is.2.1
    have h_use_2 := h.is.2.1
    simp_all only [UInt64.toNat_add, UInt64.toNat_mul, Nat.reducePow, Nat.add_mod_mod,
      List.mem_cons, List.not_mem_nil, or_false, not_or]
    (grind [owedByAll])
  have htok : tokens r.after vault = tokens r.c vault :=
    by
    have honly : r.OnlyChanges [r.mkt.key, r.pfl.key] :=
      by
      have h_use := (closes_with_money r done).2.2.2.2.2.2.1
      simp_all only [List.mem_cons, List.not_mem_nil, or_false, not_or]
    have h_use :
      ∀ {x_0 : Pubkey},
        ¬x_0 ∈ [r.mkt.key, r.pfl.key] → (Attempt.after r).acctOrEmpty x_0 = r.c.acctOrEmpty x_0 :=
      r.after_of_onlyChanges done.1 honly
    have h_use_1 := hnot_v
    have fwd : (Attempt.after r).acctOrEmpty vault = r.c.acctOrEmpty vault := h_use hnot_v
    simp_all only [not_false_eq_true, List.mem_cons, List.not_mem_nil, or_false, not_or, and_imp,
      tokens]
  have hm_eq :
    r.m'.realizedPool = r.m.realizedPool ∧
      r.m'.insurance = r.m.insurance ∧
        r.m'.rewardAccrued = r.m.rewardAccrued ∧
          r.m'.buffer = r.m.buffer ∧ r.m'.totalPosPnl = r.m.totalPosPnl :=
    by
    have h_use := (closes_with_money r done).1
    have h_lem := @othersKeep_owed_eq
    simp_all only [List.mem_cons, List.not_mem_nil, or_false, not_or]
    obtain ⟨left, right⟩ := hnot_v
    obtain ⟨w, h_1⟩ := h_use
    obtain ⟨left_1, right_1⟩ := h_1
    obtain ⟨left_2, right_1⟩ := right_1
    have fwd :
      r.m'.realizedPool = r.m.realizedPool ∧
        r.m'.insurance = r.m.insurance ∧
          r.m'.rewardAccrued = r.m.rewardAccrued ∧
            r.m'.buffer = r.m.buffer ∧ r.m'.totalPosPnl = r.m.totalPosPnl :=
      othersKeep_owed_eq r w right_1
    simp_all only [and_self]
  have hmkt_owed : owedBy r.after r.pid r.dex r.mkt.key = owedBy r.c r.pid r.dex r.mkt.key :=
    by
    have h_use := hway.marketIff
    have h_use_1 := is
    have h_use_2 := hm_eq
    simp_all only [Attempt.account, Attempt.accountAt, Fin.val_one, ClearPosition.Call.mkt,
      Fin.val_zero, List.mem_cons, List.not_mem_nil, or_false, not_or, ClearPosition.Call.m',
      AttemptAccount.after, ClearPosition.Call.m, AttemptAccount.before, and_self, owedBy,
      ↓reduceIte, marketAt, Nat.add_left_cancel_iff]
  have hbooked : MoneyBooked r.pid r.dex vault [r.mkt.key, r.pfl.key] r.c r.after :=
    by
    have h_use := (closes_with_money r done).2.1 r.dex vault hnot_v
    simp_all only [List.mem_cons, List.not_mem_nil, or_false, not_or]
  have howed_p : owedBy r.c r.pid r.dex r.pfl.key = Headline.money r.c r.pfl.key :=
    by
    have h_use :
      ∀ {x_0 : Pubkey},
        owedBy r.c r.pid x_0 r.pfl.key =
          if r.dex = x_0 then
            (portfolioAt r.c r.pfl.key).capital.toNat +
              (portfolioAt r.c r.pfl.key).totalLockedMm.toNat
          else 0 :=
      Booked.owedBy_portfolio h.is
    simp_all only [List.mem_cons, List.not_mem_nil, or_false, not_or, ↓reduceIte, Headline.money,
      Nat.add_left_cancel_iff]
  have howed_p' : owedBy r.after r.pid r.dex r.pfl.key = Headline.money r.after r.pfl.key :=
    by
    have h_use :
      ∀ {x_0 : Pubkey},
        owedBy (Attempt.after r) r.pid x_0 r.pfl.key =
          if r.dex = x_0 then
            (portfolioAt (Attempt.after r) r.pfl.key).capital.toNat +
              (portfolioAt (Attempt.after r) r.pfl.key).totalLockedMm.toNat
          else 0 :=
      Booked.owedBy_portfolio ((hway.portfolioIff r.pfl.key).mpr h.is)
    simp_all only [List.mem_cons, List.not_mem_nil, or_false, not_or, Headline.money, ↓reduceIte,
      Nat.add_left_cancel_iff]
  have h_use := hbooked.1
  have h_use_1 := howed_p
  have h_use_2 := howed_p'
  have h_use_3 := htok
  have h_use_4 := hmkt_owed
  simp_all only [List.mem_cons, List.not_mem_nil, or_false, not_or, owedByAll, List.map_cons,
    List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero, Nat.add_right_cancel_iff,
    Nat.add_left_cancel_iff]

private theorem clearCall_gain_filter_pos {c c' : Chain} {pid dex mkt p : Pubkey}
    (sane' : Sane c' pid dex) (is' : MarketOf c' pid dex mkt)
    (isP' : PortfolioOf c' pid dex p) (l' flat : Rec.Leg) (hflat_mkt : flat.market = mkt)
    (hpos : 0 < l'.posPnl)
    (hmem : ∀ x, x ∈ positions c' p ↔
      (x ∈ positions c p ∧ x.marketId ≠ l'.marketId) ∨ (x = flat ∧ 0 < l'.posPnl)) :
    (positions c' p).filter (·.market = mkt) = [flat] := by
  have hmem_f : flat ∈ positions c' p := by
    have h_use := hmem
    have h_use_1 := hpos
    subst hflat_mkt
    simp_all only [ne_eq, and_true, implies_true, or_true]
  have h_use := Exit.one_here sane' is' isP' hmem_f hflat_mkt
  subst hflat_mkt
  simp_all only [ne_eq, and_true, or_true]

private theorem clearCall_gain_filter_neg {c c' : Chain} {pid dex mkt p : Pubkey}
    (l' flat : Rec.Leg) (inside : l' ∈ positions c p) (here : l'.market = mkt)
    (hneg : ¬ 0 < l'.posPnl)
    (leg_id : ∀ x ∈ positions c p,
      MarketOf c pid dex x.market ∧ x.marketId = (marketAt c x.market).marketId)
    (hmem : ∀ x, x ∈ positions c' p ↔
      (x ∈ positions c p ∧ x.marketId ≠ l'.marketId) ∨ (x = flat ∧ 0 < l'.posPnl)) :
    (positions c' p).filter (·.market = mkt) = [] := by
  have h_use := hmem
  have h_use_1 := hneg
  have h_use_2 := leg_id
  have h_use_3 := inside
  have h_use_4 := here
  have h_lem := @List.filter_eq_nil_iff.{0}
  subst here
  have fwd : MarketOf c pid dex l'.market ∧ l'.marketId = (marketAt c l'.market).marketId :=
    leg_id l' inside
  simp_all only [not_false_eq_true, and_self, implies_true, ne_eq, and_false, or_false,
    UInt64.not_lt, UInt64.le_zero_iff, List.filter_eq_nil_iff, Bool.not_eq_true, decide_eq_true_eq,
    and_imp]
  intro a a_1 a_2
  have fwd : MarketOf c pid dex l'.market ∧ l'.marketId = (marketAt c l'.market).marketId :=
    h_use_2 l' h_use_3
  have fwd_1 : MarketOf c pid dex a.market ∧ a.marketId = (marketAt c a.market).marketId :=
    h_use_2 a a_1
  simp_all only [and_self]
  apply Not.intro
  intro a_3
  simp_all only [not_true_eq_false]

private theorem clearCall_gain_pos_pos {c c' : Chain} {pid dex mkt p : Pubkey}
    (sane : Sane c pid dex) (sane' : Sane c' pid dex)
    (is : MarketOf c pid dex mkt) (is' : MarketOf c' pid dex mkt)
    (isP : PortfolioOf c pid dex p) (isP' : PortfolioOf c' pid dex p)
    (l' flat : Rec.Leg) (inside : l' ∈ positions c p) (here : l'.market = mkt)
    (hflat_mkt : flat.market = mkt) (hflat_pnl : flat.posPnl = l'.posPnl)
    (hpos : 0 < l'.posPnl)
    (hmem : ∀ x, x ∈ positions c' p ↔
      (x ∈ positions c p ∧ x.marketId ≠ l'.marketId) ∨ (x = flat ∧ 0 < l'.posPnl)) :
    Audit.Exit.gainKept c' mkt p = Audit.Exit.gainKept c mkt p := by
  have hwas : (positions c p).filter (·.market = mkt) = [l'] :=
    by
    have h_use := Exit.one_here sane is isP inside here
    subst here
    simp_all only [ne_eq, and_true]
  have hfilt : (positions c' p).filter (·.market = mkt) = [flat] :=
    by
    have h_use := clearCall_gain_filter_pos sane' is' isP' l' flat hflat_mkt hpos hmem
    subst here
    simp_all only [ne_eq, and_true]
  have h_use := hwas
  have h_use_1 := hfilt
  have h_use_2 := hflat_pnl
  subst here
  simp_all only [ne_eq, and_true, Exit.gainKept, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, Nat.add_zero]

private theorem gainKept_zero_of_filter_nil {c c' : Chain} {mkt p : Pubkey} {l' : Rec.Leg}
    (hwas : (positions c p).filter (·.market = mkt) = [l'])
    (hfilt : (positions c' p).filter (·.market = mkt) = [])
    (hz : l'.posPnl.toNat = 0) :
    Audit.Exit.gainKept c' mkt p = Audit.Exit.gainKept c mkt p := by
  have hmap1 : ((positions c p).filter (·.market = mkt)).map (·.posPnl.toNat) = [l'.posPnl.toNat] :=
    by
    have h_use := congrArg (List.map (·.posPnl.toNat)) hwas
    simp_all only [List.filter_eq_nil_iff, decide_eq_true_eq, List.map_cons, List.map_nil]
  have hmap2 : ((positions c' p).filter (·.market = mkt)).map (·.posPnl.toNat) = [] :=
    by
    have h_use := congrArg (List.map (·.posPnl.toNat)) hfilt
    simp_all only [List.filter_eq_nil_iff, decide_eq_true_eq, List.map_cons, List.map_nil,
      List.map_eq_nil_iff, decide_false, Bool.false_eq_true, not_false_eq_true, implies_true]
  have hsum1 : Audit.Exit.gainKept c mkt p = l'.posPnl.toNat :=
    by
    have h_use := congrArg List.sum hmap1
    simp_all only [List.filter_eq_nil_iff, decide_eq_true_eq, List.map_cons, List.map_nil,
      List.map_eq_nil_iff, decide_false, Bool.false_eq_true, not_false_eq_true, implies_true,
      List.sum_cons, List.sum_nil, Nat.add_zero, Exit.gainKept]
  have hsum2 : Audit.Exit.gainKept c' mkt p = 0 :=
    by
    have h_use := congrArg List.sum hmap2
    simp_all only [List.filter_eq_nil_iff, decide_eq_true_eq, List.map_cons, List.map_nil,
      List.map_eq_nil_iff, decide_false, Bool.false_eq_true, not_false_eq_true, implies_true,
      Exit.gainKept, List.sum_cons, List.sum_nil, Nat.add_zero]
  have h_use := hsum1
  have h_use_1 := hsum2
  have h_use_2 := hz
  simp_all only [List.filter_eq_nil_iff, decide_eq_true_eq, List.map_cons, List.map_nil,
    List.map_eq_nil_iff, decide_false, Bool.false_eq_true, not_false_eq_true, implies_true]

private theorem clearCall_gain_pos_neg {c c' : Chain} {pid dex mkt p : Pubkey}
    (sane : Sane c pid dex) (is : MarketOf c pid dex mkt) (isP : PortfolioOf c pid dex p)
    (l' flat : Rec.Leg) (inside : l' ∈ positions c p) (here : l'.market = mkt)
    (hneg : ¬ 0 < l'.posPnl)
    (leg_id : ∀ x ∈ positions c p,
      MarketOf c pid dex x.market ∧ x.marketId = (marketAt c x.market).marketId)
    (hmem : ∀ x, x ∈ positions c' p ↔
      (x ∈ positions c p ∧ x.marketId ≠ l'.marketId) ∨ (x = flat ∧ 0 < l'.posPnl)) :
    Audit.Exit.gainKept c' mkt p = Audit.Exit.gainKept c mkt p := by
  have hwas : (positions c p).filter (·.market = mkt) = [l'] :=
    by
    have h_use := Exit.one_here sane is isP inside here
    subst here
    have fwd : MarketOf c pid dex l'.market ∧ l'.marketId = (marketAt c l'.market).marketId :=
      leg_id l' inside
    simp_all only [UInt64.not_lt, UInt64.le_zero_iff, ne_eq, UInt64.lt_irrefl, and_false, or_false,
      and_self]
  have hfilt : (positions c' p).filter (·.market = mkt) = [] :=
    by
    have h_use := clearCall_gain_filter_neg l' flat inside here hneg leg_id hmem
    subst here
    have fwd : MarketOf c pid dex l'.market ∧ l'.marketId = (marketAt c l'.market).marketId :=
      leg_id l' inside
    simp_all only [UInt64.not_lt, UInt64.le_zero_iff, ne_eq, UInt64.lt_irrefl, and_false, or_false,
      List.filter_eq_nil_iff, decide_eq_true_eq, and_imp, and_self, not_false_eq_true, implies_true]
  have hznat : l'.posPnl.toNat = 0 := by
    have h_use := hneg
    have h_lem := @UInt64.lt_iff_toNat_lt
    subst here
    have fwd : MarketOf c pid dex l'.market ∧ l'.marketId = (marketAt c l'.market).marketId :=
      leg_id l' inside
    simp_all only [not_false_eq_true, ne_eq, and_false, or_false, UInt64.toNat_zero, Nat.not_lt,
      Nat.le_zero_eq, List.filter_eq_nil_iff, decide_eq_true_eq, and_imp, and_self]
  have h_use := gainKept_zero_of_filter_nil hwas hfilt hznat
  subst here
  have fwd : MarketOf c pid dex l'.market ∧ l'.marketId = (marketAt c l'.market).marketId :=
    leg_id l' inside
  simp_all only [UInt64.not_lt, UInt64.le_zero_iff, ne_eq, UInt64.lt_irrefl, and_false, or_false,
    UInt64.toNat_zero, List.filter_eq_nil_iff, decide_eq_true_eq, and_imp, and_self]

private theorem clearCall_gain_pos {c c' : Chain} {pid dex mkt p : Pubkey}
    (sane : Sane c pid dex) (sane' : Sane c' pid dex)
    (is : MarketOf c pid dex mkt) (is' : MarketOf c' pid dex mkt)
    (isP : PortfolioOf c pid dex p) (isP' : PortfolioOf c' pid dex p)
    (l' flat : Rec.Leg) (inside : l' ∈ positions c p) (here : l'.market = mkt)
    (hflat_mkt : flat.market = mkt) (hflat_pnl : flat.posPnl = l'.posPnl)
    (leg_id : ∀ x ∈ positions c p,
      MarketOf c pid dex x.market ∧ x.marketId = (marketAt c x.market).marketId)
    (hmem : ∀ x, x ∈ positions c' p ↔
      (x ∈ positions c p ∧ x.marketId ≠ l'.marketId) ∨ (x = flat ∧ 0 < l'.posPnl)) :
    Audit.Exit.gainKept c' mkt p = Audit.Exit.gainKept c mkt p := by
  have h_use : 0 < l'.posPnl → Exit.gainKept c' mkt p = Exit.gainKept c mkt p :=
    fun (x_0 : 0 < l'.posPnl) =>
    clearCall_gain_pos_pos sane sane' is is' isP isP' l' flat inside here hflat_mkt hflat_pnl x_0
      hmem
  have h_use_1 : ¬0 < l'.posPnl → Exit.gainKept c' mkt p = Exit.gainKept c mkt p :=
    fun (x_0 : ¬0 < l'.posPnl) =>
    clearCall_gain_pos_neg sane is isP l' flat inside here x_0 leg_id hmem
  by_cases h_case_18 : 0 < l'.posPnl
  · have h_lem := @UInt64.lt_iff_toNat_lt
    subst here
    have fwd : MarketOf c pid dex l'.market ∧ l'.marketId = (marketAt c l'.market).marketId :=
      leg_id l' inside
    have fwd_1 : Exit.gainKept c' l'.market p = Exit.gainKept c l'.market p := h_use h_case_18
    simp_all only [ne_eq, and_true, UInt64.toNat_zero, imp_self, not_true_eq_false, implies_true,
      and_self]
  · have h_lem := @UInt64.lt_iff_toNat_lt
    subst here
    have fwd : MarketOf c pid dex l'.market ∧ l'.marketId = (marketAt c l'.market).marketId :=
      leg_id l' inside
    have fwd_1 : Exit.gainKept c' l'.market p = Exit.gainKept c l'.market p := h_use_1 h_case_18
    simp_all only [ne_eq, and_false, or_false, UInt64.toNat_zero, Nat.not_lt, Nat.le_zero_eq,
      Nat.lt_irrefl, not_true_eq_false, implies_true, not_false_eq_true, imp_self, and_self]

private theorem clearCall_gain_of {vault : Pubkey} (r : Audit.ClearPosition.Call)
    (h : Exit.Holder r.c r.pid r.dex vault r.pfl.key) (sane' : Sane r.after r.pid r.dex)
    (mkt' : MarketOf r.after r.pid r.dex r.mkt.key)
    (pfl' : PortfolioOf r.after r.pid r.dex r.pfl.key)
    (is : MarketOf r.c r.pid r.dex r.mkt.key) (l' : Rec.Leg)
    (only : Audit.ClearPosition.OnlyDeadOrWindingDown r l')
    (money : Audit.ClearPosition.MyMoneyIsFree r l') :
    Audit.Exit.gainKept r.after r.mkt.key r.pfl.key =
      Audit.Exit.gainKept r.c r.mkt.key r.pfl.key := by
  have hl' : l' ∈ positions r.c r.pfl.key ∧ l'.market = r.mkt.key :=
    by
    have h_use := only.2.2.1
    have h_use_1 := only.2.2.2.1
    simp_all only [and_self]
  have
    hmem :
    ∀
      x,
      x ∈ positions r.after r.pfl.key ↔
        (x ∈ positions r.c r.pfl.key ∧ x.marketId ≠ l'.marketId) ∨
          (x =
              {
                l' with
                side := SIDE_FLAT,
                rawBasis := 0,
                lockedMm := 0,
                cachedMm := 0,
                cachedIm := 0 } ∧
            0 < l'.posPnl) :=
    by
    intro x
    have h_use := money.2.2
    simp_all only [ne_eq]
  have h_use :=
    clearCall_gain_pos h.ready.sane sane' is mkt' h.is pfl' l'
      { l' with side := SIDE_FLAT, rawBasis := 0, lockedMm := 0, cachedMm := 0, cachedIm := 0 }
      hl'.1 hl'.2 hl'.2 rfl (fun x hx => h.leg hx) hmem
  simp_all only [ne_eq]

private theorem clearCall_gain {vault : Pubkey} (r : Audit.ClearPosition.Call)
    (h : Exit.Holder r.c r.pid r.dex vault r.pfl.key) (done : r.Happened)
    (is : MarketOf r.c r.pid r.dex r.mkt.key) :
    Audit.Exit.gainKept r.after r.mkt.key r.pfl.key =
      Audit.Exit.gainKept r.c r.mkt.key r.pfl.key := by
  have hsane' : Sane r.after r.pid r.dex :=
    by
    have h_use := (closes_with_money r done).2.2.2.2.2.2.2
    simp_all only
  have hmkt' : MarketOf r.after r.pid r.dex r.mkt.key :=
    by
    have h_use := (closes_with_money r done).2.2.1
    simp_all only
  have hpfl' : PortfolioOf r.after r.pid r.dex r.pfl.key :=
    by
    have h_use := (closes_with_money r done).2.2.2.1
    simp_all only
  have h_use := (closes_with_money r done).1
  have h_use_1 := clearCall_gain_of r h hsane' hmkt' hpfl' is
  obtain ⟨w, h_1⟩ := h_use
  obtain ⟨left, right⟩ := h_1
  obtain ⟨left_1, right⟩ := right
  have fwd :
    Exit.gainKept (Attempt.after r) r.mkt.key r.pfl.key = Exit.gainKept r.c r.mkt.key r.pfl.key :=
    h_use_1 w left left_1
  simp_all only [implies_true]

private theorem clearCall_freed_of {c c' : Chain} {pid dex mkt p : Pubkey}
    (l' flat : Rec.Leg) (inside : l' ∈ positions c p) (here : l'.market = mkt)
    (hflat_side : flat.side = SIDE_FLAT) (hflat_mm : flat.lockedMm = 0)
    (leg_id : ∀ x ∈ positions c p,
      MarketOf c pid dex x.market ∧ x.marketId = (marketAt c x.market).marketId)
    (hmem : ∀ x, x ∈ positions c' p ↔
      (x ∈ positions c p ∧ x.marketId ≠ l'.marketId) ∨ (x = flat ∧ 0 < l'.posPnl)) :
    Exit.Freed c' mkt p := by
  intro l
  intro _
  intro _
  have h_use := hmem
  have h_use_1 := leg_id
  have h_use_2 := inside
  have h_use_3 := here
  have h_use_4 := hflat_side
  have h_use_5 := hflat_mm
  subst here
  have fwd : MarketOf c pid dex l'.market ∧ l'.marketId = (marketAt c l'.market).marketId :=
    leg_id l' inside
  simp_all only [and_self, implies_true, ne_eq]
  have fwd : MarketOf c pid dex l'.market ∧ l'.marketId = (marketAt c l'.market).marketId :=
    h_use_1 l' h_use_2
  simp_all only [and_self]
  (grind [Exit.Freed])

private theorem clearCall_freed_of_call {vault : Pubkey} (r : Audit.ClearPosition.Call)
    (h : Exit.Holder r.c r.pid r.dex vault r.pfl.key) (l' : Rec.Leg)
    (only : Audit.ClearPosition.OnlyDeadOrWindingDown r l')
    (money : Audit.ClearPosition.MyMoneyIsFree r l') :
    Exit.Freed r.after r.mkt.key r.pfl.key := by
  have hl' : l' ∈ positions r.c r.pfl.key ∧ l'.market = r.mkt.key :=
    by
    have h_use := only.2.2.1
    have h_use_1 := only.2.2.2.1
    simp_all only [and_self]
  have
    hmem :
    ∀
      x,
      x ∈ positions r.after r.pfl.key ↔
        (x ∈ positions r.c r.pfl.key ∧ x.marketId ≠ l'.marketId) ∨
          (x =
              {
                l' with
                side := SIDE_FLAT,
                rawBasis := 0,
                lockedMm := 0,
                cachedMm := 0,
                cachedIm := 0 } ∧
            0 < l'.posPnl) :=
    by
    intro x
    have h_use := money.2.2
    simp_all only [ne_eq]
  have h_use :=
    clearCall_freed_of l'
      { l' with side := SIDE_FLAT, rawBasis := 0, lockedMm := 0, cachedMm := 0, cachedIm := 0 }
      hl'.1 hl'.2 rfl rfl (fun x hx => h.leg hx) hmem
  simp_all only [ne_eq]

private theorem clearCall_freed_gain {vault : Pubkey} (r : Audit.ClearPosition.Call)
    (h : Exit.Holder r.c r.pid r.dex vault r.pfl.key) (done : r.Happened)
    (is : MarketOf r.c r.pid r.dex r.mkt.key) :
    Exit.Freed r.after r.mkt.key r.pfl.key ∧
      Audit.Exit.gainKept r.after r.mkt.key r.pfl.key =
        Audit.Exit.gainKept r.c r.mkt.key r.pfl.key ∧
      (marketAt r.after r.mkt.key).totalPosPnl = (marketAt r.c r.mkt.key).totalPosPnl ∧
      (marketAt r.after r.mkt.key).realizedPool = (marketAt r.c r.mkt.key).realizedPool := by
  have hm_eq :
    r.m'.realizedPool = r.m.realizedPool ∧
      r.m'.insurance = r.m.insurance ∧
        r.m'.rewardAccrued = r.m.rewardAccrued ∧
          r.m'.buffer = r.m.buffer ∧ r.m'.totalPosPnl = r.m.totalPosPnl :=
    by
    have h_use := (closes_with_money r done).1
    have h_lem := @othersKeep_owed_eq
    simp_all only [Attempt.account, Attempt.accountAt, Fin.val_one, ClearPosition.Call.mkt,
      Fin.val_zero, ClearPosition.Call.m', AttemptAccount.after, ClearPosition.Call.m,
      AttemptAccount.before]
    obtain ⟨w, h_1⟩ := h_use
    obtain ⟨left, right⟩ := h_1
    obtain ⟨left_1, right⟩ := right
    have fwd :
      r.m'.realizedPool = r.m.realizedPool ∧
        r.m'.insurance = r.m.insurance ∧
          r.m'.rewardAccrued = r.m.rewardAccrued ∧
            r.m'.buffer = r.m.buffer ∧ r.m'.totalPosPnl = r.m.totalPosPnl :=
      othersKeep_owed_eq r w right
    simp_all only [ClearPosition.Call.m', AttemptAccount.after, ClearPosition.Call.mkt,
      Attempt.account, Attempt.accountAt, Fin.val_zero, ClearPosition.Call.m, AttemptAccount.before,
      and_self]
  have hfreed : Exit.Freed r.after r.mkt.key r.pfl.key :=
    by
    have h_use := (closes_with_money r done).1
    have h_use_1 := clearCall_freed_of_call r h
    simp_all only [Attempt.account, Attempt.accountAt, Fin.val_one, ClearPosition.Call.mkt,
      Fin.val_zero, ClearPosition.Call.m', AttemptAccount.after, ClearPosition.Call.m,
      AttemptAccount.before]
    obtain ⟨left, right⟩ := hm_eq
    obtain ⟨w, h_1⟩ := h_use
    obtain ⟨left_1, right⟩ := right
    obtain ⟨left_2, right_1⟩ := h_1
    obtain ⟨left_3, right⟩ := right
    obtain ⟨left_4, right_1⟩ := right_1
    obtain ⟨left_5, right⟩ := right
    have fwd :
      Exit.Freed (Attempt.after r)
        (getElem (valid := fun (as : List TxAccMeta) (i : Nat) => i < as.length) r.metas 0
            (Eq.ndrec (motive := fun (i : Nat) =>
              (fun (as : List TxAccMeta) (i : Nat) => i < as.length) r.metas i)
              (Attempt.account._proof_1 r Impl.ClearPosition.Clear.mkt) (id (Eq.refl 0)))).key
        (getElem (valid := fun (as : List TxAccMeta) (i : Nat) => i < as.length) r.metas 1
            (Eq.ndrec (motive := fun (i : Nat) =>
              (fun (as : List TxAccMeta) (i : Nat) => i < as.length) r.metas i)
              (Attempt.account._proof_1 r Impl.ClearPosition.Clear.pfl) (id (Eq.refl 1)))).key :=
      h_use_1 w left_2 left_4
    simp_all only [implies_true]
  have h_use := hfreed
  have h_use_1 := clearCall_gain r h done is
  have h_use_2 := hm_eq
  simp_all only [Attempt.account, Attempt.accountAt, Fin.val_one, ClearPosition.Call.mkt,
    Fin.val_zero, ClearPosition.Call.m', AttemptAccount.after, ClearPosition.Call.m,
    AttemptAccount.before, and_self, marketAt]

private theorem clear_inv {c : Chain} {pid dex vault p mkt : Pubkey}
    (h : Exit.Holder c pid dex vault p) (is : MarketOf c pid dex mkt)
    (winding : (marketAt c mkt).status = STATUS_WINDDOWN) (legs : Exit.Legs c p)
    {l : Rec.Leg} (inside : l ∈ positions c p) (here : l.market = mkt)
    (open_ : l.side ≠ SIDE_FLAT) :
    ∃ c', (∀ m c'', Unsigned pid c' m c'' → Unsigned pid c (m + 1) c'') ∧
      Exit.Ready c' pid dex vault ∧ Exit.Move c c' pid dex p ∧ Exit.Freed c' mkt p ∧
      Headline.money c' p = Headline.money c p ∧
      Audit.Exit.gainKept c' mkt p = Audit.Exit.gainKept c mkt p ∧
      (marketAt c' mkt).totalPosPnl = (marketAt c mkt).totalPosPnl ∧
      (marketAt c' mkt).realizedPool = (marketAt c mkt).realizedPool ∧
      WayInv c c' pid dex := by
  have hok : (clearCall h is).ok :=
    by
    have h_use := clearCall_ok h is winding legs inside here open_
    subst here
    simp_all only [ne_eq]
  have hdone : (clearCall h is).Happened :=
    by
    have h_use := hok
    have h_use_1 := h.ready.sane
    have h_use_2 := h.is.2.2.2
    subst here h_use_2
    simp_all only [ne_eq, clearCall, ClearPosition.Call.Happened, ClearPosition.Call.dex,
      ClearPosition.Call.h, AttemptAccount.before, ClearPosition.Call.pfl, Attempt.account,
      Attempt.accountAt, Fin.val_one, List.getElem_cons_succ, List.getElem_cons_zero,
      List.not_mem_nil, true_and]
    exact h_use_1
  have hc : (clearCall h is).c = c := by
    subst here
    simp_all only [ne_eq, clearCall]
  have hpid : (clearCall h is).pid = pid := by
    subst here
    simp_all only [ne_eq, clearCall]
  have hdex : (clearCall h is).dex = dex :=
    by
    have h_use := h.is.2.2.2
    subst here h_use
    simp_all only [ne_eq, clearCall, ClearPosition.Call.dex, ClearPosition.Call.h,
      AttemptAccount.before, ClearPosition.Call.pfl, Attempt.account, Attempt.accountAt,
      Fin.val_one, List.getElem_cons_succ, List.getElem_cons_zero, List.not_mem_nil]
    rfl
  have hmkt : (clearCall h is).mkt.key = mkt :=
    by
    subst here
    simp_all only [ne_eq, clearCall, ClearPosition.Call.mkt, Attempt.account, Attempt.accountAt,
      Fin.val_zero, List.getElem_cons_zero, List.not_mem_nil]
    rfl
  have hpfl : (clearCall h is).pfl.key = p :=
    by
    subst here
    simp_all only [ne_eq, clearCall, Attempt.account, Attempt.accountAt, Fin.val_zero,
      List.getElem_cons_zero, List.not_mem_nil, ClearPosition.Call.pfl, Fin.val_one,
      List.getElem_cons_succ]
    rfl
  have hholder :
    Exit.Holder (clearCall h is).c (clearCall h is).pid (clearCall h is).dex vault
      (clearCall h is).pfl.key :=
    by
    have h_use := h
    have h_use_1 := hc
    have h_use_2 := hpid
    have h_use_3 := hdex
    have h_use_4 := hpfl
    subst here
    simp_all only [ne_eq]
  have hpath : ∀ m c'', Unsigned pid (clearCall h is).after m c'' → Unsigned pid c (m + 1) c'' :=
    by
    intro m
    intro c''
    intro _
    have h_use :
      ∀ {x_0 : Nat} {x_1 : Chain},
        Unsigned (clearCall h is).pid (Attempt.after (clearCall h is)) x_0 x_1 →
          Unsigned (clearCall h is).pid (clearCall h is).c (x_0 + 1) x_1 :=
      Exit.of_call Percolator.Core.itself (clearCall h is) rfl hok
    subst here
    simp_all only [ne_eq, clearCall]
  have hready : Exit.Ready (clearCall h is).after pid dex vault :=
    by
    have h_use := clearCall_ready (clearCall h is) hholder hdone
    have h_use_1 := hc
    have h_use_2 := hpid
    have h_use_3 := hdex
    have h_use_4 := hmkt
    have h_use_5 := is
    subst here
    simp_all only [ne_eq, forall_const]
  have hmove : Exit.Move c (clearCall h is).after pid dex p :=
    by
    have h_use := clearCall_move (clearCall h is) hholder hdone
    have h_use_1 := hc
    have h_use_2 := hpid
    have h_use_3 := hdex
    have h_use_4 := hmkt
    have h_use_5 := hpfl
    have h_use_6 := is
    subst here
    simp_all only [ne_eq, forall_const]
  have hfg :
    Exit.Freed (clearCall h is).after mkt p ∧
      Audit.Exit.gainKept (clearCall h is).after mkt p = Audit.Exit.gainKept c mkt p ∧
        (marketAt (clearCall h is).after mkt).totalPosPnl = (marketAt c mkt).totalPosPnl ∧
          (marketAt (clearCall h is).after mkt).realizedPool = (marketAt c mkt).realizedPool :=
    by
    have h_use := clearCall_freed_gain (clearCall h is) hholder hdone
    have h_use_1 := hc
    have h_use_2 := hpid
    have h_use_3 := hdex
    have h_use_4 := hmkt
    have h_use_5 := hpfl
    have h_use_6 := is
    subst here
    simp_all only [ne_eq, forall_const, and_self]
  have hmoney : Headline.money (clearCall h is).after p = Headline.money c p :=
    by
    have h_use := clearCall_money (clearCall h is) hholder hdone
    have h_use_1 := hc
    have h_use_2 := hpid
    have h_use_3 := hdex
    have h_use_4 := hmkt
    have h_use_5 := hpfl
    have h_use_6 := is
    subst here
    simp_all only [ne_eq, forall_const]
  have hway : WayInv c (clearCall h is).after pid dex :=
    by
    have h_use :
      ∀ {x_0 : Pubkey},
        MarketOf (clearCall h is).c (clearCall h is).pid x_0 (clearCall h is).mkt.key →
          PortfolioOf (clearCall h is).c (clearCall h is).pid x_0 (clearCall h is).pfl.key →
            (clearCall h is).dex = x_0 →
              WayInv (clearCall h is).c (Attempt.after (clearCall h is)) (clearCall h is).pid x_0 :=
      clearCall_wayInv (clearCall h is) hdone
    have h_use_1 := hc
    have h_use_2 := hpid
    have h_use_3 := hdex
    have h_use_4 := hmkt
    have h_use_5 := hpfl
    have h_use_6 := is
    have h_use_7 := h.is
    subst here
    simp_all only [ne_eq]
    obtain ⟨left, right⟩ := hfg
    obtain ⟨left_1, right⟩ := right
    obtain ⟨left_2, right⟩ := right
    (grind [])
  have h_use := hpath
  have h_use_1 := hready
  have h_use_2 := hmove
  have h_use_3 := hfg
  have h_use_4 := hmoney
  have h_use_5 := hway
  subst here
  simp_all only [ne_eq, implies_true, and_self]
  obtain ⟨left, right⟩ := h_use_3
  obtain ⟨left_1, right⟩ := right
  obtain ⟨left_2, right⟩ := right
  (grind [])

private theorem release_two_inv_clear {c c₁ : Chain} {pid dex vault mkt p : Pubkey}
    (path : ∀ m c'', Unsigned pid c₁ m c'' → Unsigned pid c (m + 1) c'')
    (ready₁ : Exit.Ready c₁ pid dex vault) (move₁ : Exit.Move c c₁ pid dex p)
    (legs : Exit.Legs c₁ p) (paid : Exit.Paid c c₁ mkt p) (way₁ : WayInv c c₁ pid dex)
    (h₁ : Exit.Holder c₁ pid dex vault p) (is₁ : MarketOf c₁ pid dex mkt)
    (winding₁ : (marketAt c₁ mkt).status = STATUS_WINDDOWN)
    {l : Rec.Leg} (inside : l ∈ positions c₁ p) (here : l.market = mkt)
    (open_ : l.side ≠ SIDE_FLAT) :
    ∃ n c', n ≤ 2 ∧ (∀ m c'', Unsigned pid c' m c'' → Unsigned pid c (n + m) c'') ∧
      Exit.Ready c' pid dex vault ∧ Exit.Move c c' pid dex p ∧
      Exit.Freed c' mkt p ∧ Exit.Paid c c' mkt p ∧ WayInv c c' pid dex := by
  have h_use := clear_inv h₁ is₁ winding₁ legs inside here open_
  have h_use_1 := path
  have h_use_2 : ∀ {x_0 : Chain}, Exit.Move c₁ x_0 pid dex p → Exit.Move c x_0 pid dex p :=
    move₁.trans
  have h_use_3 : ∀ {x_0 : Chain}, WayInv c₁ x_0 pid dex → WayInv c x_0 pid dex := way₁.trans
  have h_use_4 := paid.money
  have h_use_5 := paid.gain
  have h_use_6 := paid.owed
  have h_use_7 := paid.pool
  have h_lem := @Exit.Paid.mk
  have h_lem_1 := @Nat.add_comm
  subst here
  simp_all only [implies_true, ne_eq, Nat.add_left_cancel_iff, exists_and_left]
  obtain ⟨w, h⟩ := h_use
  obtain ⟨left, right⟩ := h
  obtain ⟨left_1, right⟩ := right
  obtain ⟨left_2, right⟩ := right
  obtain ⟨left_3, right⟩ := right
  obtain ⟨left_4, right⟩ := right
  obtain ⟨left_5, right⟩ := right
  obtain ⟨left_6, right⟩ := right
  obtain ⟨left_7, right⟩ := right
  have fwd : Exit.Move c w pid dex p := h_use_2 left_2
  have fwd_1 : WayInv c w pid dex := h_use_3 right
  simp_all only
  (refine ⟨2, ?_⟩)
  simp_all only [Std.le_refl, true_and]
  (grind [Exit.Paid.mk, Nat.add_comm])

private theorem release_two_inv_of_done {c c₁ : Chain} {pid dex vault mkt p : Pubkey}
    (path : ∀ m c'', Unsigned pid c₁ m c'' → Unsigned pid c (m + 1) c'')
    (ready₁ : Exit.Ready c₁ pid dex vault) (move₁ : Exit.Move c c₁ pid dex p)
    (legs : Exit.Legs c₁ p) (paid : Exit.Paid c c₁ mkt p) (way₁ : WayInv c c₁ pid dex)
    (still : ¬ ∃ l ∈ positions c₁ p, l.market = mkt ∧ l.side ≠ SIDE_FLAT) :
    ∃ n c', n ≤ 2 ∧ (∀ m c'', Unsigned pid c' m c'' → Unsigned pid c (n + m) c'') ∧
      Exit.Ready c' pid dex vault ∧ Exit.Move c c' pid dex p ∧
      Exit.Freed c' mkt p ∧ Exit.Paid c c' mkt p ∧ WayInv c c' pid dex := by
  have hfreed : Exit.Freed c₁ mkt p := by
    intro l
    intro _
    intro _
    have h_use := legs
    have h_use_1 := still
    have h_lem := @Decidable.byContradiction
    have h_lem_1 := @Nat.add_comm
    rename_i a_1
    subst a_1
    simp_all only [Exit.Legs, ne_eq, not_true_eq_false, implies_true, imp_self, not_false_eq_true,
      and_self, imp_false, Classical.not_not, not_exists, not_and, Decidable.not_not]
  have h_use := hfreed
  have h_use_1 := path
  have h_use_2 := ready₁
  have h_use_3 := move₁
  have h_use_4 := paid
  have h_use_5 := way₁
  have h_lem := @Nat.add_comm
  simp_all only [implies_true, ne_eq, not_exists, not_and, Decidable.not_not, exists_and_left]
  (refine ⟨1, ?_⟩)
  simp_all only [Nat.reduceLeDiff, true_and]
  (grind [Nat.add_comm])

private theorem release_two_inv_of {c c₁ : Chain} {pid dex vault mkt p : Pubkey}
    (h : Exit.Holder c pid dex vault p)
    (is : MarketOf c pid dex mkt) (winding : (marketAt c mkt).status = STATUS_WINDDOWN)
    (path : ∀ m c'', Unsigned pid c₁ m c'' → Unsigned pid c (m + 1) c'')
    (ready₁ : Exit.Ready c₁ pid dex vault) (move₁ : Exit.Move c c₁ pid dex p)
    (legs : Exit.Legs c₁ p)
    (paid : ∀ k, MarketOf c pid dex k → (marketAt c k).status = STATUS_WINDDOWN →
      Exit.Paid c c₁ k p)
    (way₁ : WayInv c c₁ pid dex) :
    ∃ n c', n ≤ 2 ∧ (∀ m c'', Unsigned pid c' m c'' → Unsigned pid c (n + m) c'') ∧
      Exit.Ready c' pid dex vault ∧ Exit.Move c c' pid dex p ∧
      Exit.Freed c' mkt p ∧ Exit.Paid c c' mkt p ∧ WayInv c c' pid dex := by
  have his₁ : MarketOf c₁ pid dex mkt :=
    by
    have h_use := move₁.market mkt is
    have fwd : Exit.Paid c c₁ mkt p := paid mkt is winding
    simp_all only
  have hwinding₁ : (marketAt c₁ mkt).status = STATUS_WINDDOWN :=
    by
    have h_use := (move₁.market mkt is).2
    have h_use_1 := winding
    have fwd : Exit.Paid c c₁ mkt p := paid mkt is winding
    simp_all only [Exit.Calm, or_self]
  have hh₁ : Exit.Holder c₁ pid dex vault p :=
    by
    have h_use := h.move ready₁ move₁ h.is
    have fwd : Exit.Paid c c₁ mkt p := paid mkt is winding
    simp_all only
  have hpaid : Exit.Paid c c₁ mkt p :=
    by
    have h_use := paid mkt is winding
    simp_all only
  have h_use :
    ∀ {x_0 : Rec.Leg},
      x_0 ∈ positions c₁ p →
        x_0.market = mkt →
          x_0.side ≠ SIDE_FLAT →
            ∃ (n : Nat),
              ∃ (c' : Chain),
                n ≤ 2 ∧
                  (∀ (m : Nat) (c'' : Chain), Unsigned pid c' m c'' → Unsigned pid c (n + m) c'') ∧
                    Exit.Ready c' pid dex vault ∧
                      Exit.Move c c' pid dex p ∧
                        Exit.Freed c' mkt p ∧ Exit.Paid c c' mkt p ∧ WayInv c c' pid dex :=
    release_two_inv_clear path ready₁ move₁ legs hpaid way₁ hh₁ his₁ hwinding₁
  have h_use_1 := release_two_inv_of_done path ready₁ move₁ legs hpaid way₁
  by_cases h_case_39 : ∃ l ∈ positions c₁ p, l.market = mkt ∧ l.side ≠ SIDE_FLAT
  · simp_all only [ne_eq, exists_and_left, not_true_eq_false, false_implies]
    obtain ⟨w, h_1⟩ := h_case_39
    obtain ⟨left, right⟩ := h_1
    obtain ⟨left_1, right⟩ := right
    subst left_1
    have fwd : Exit.Paid c c₁ w.market p := paid w.market is winding
    simp_all only
    apply @h_use
    (rotate_left 1;
      (focus { rfl
        });
      rotate_right 1)
    · simp_all only
    · simp_all only [not_false_eq_true]
  · have fwd :
      ∃ (n : Nat),
        ∃ (c' : Chain),
          n ≤ 2 ∧
            (∀ (m : Nat) (c'' : Chain), Unsigned pid c' m c'' → Unsigned pid c (n + m) c'') ∧
              Exit.Ready c' pid dex vault ∧
                Exit.Move c c' pid dex p ∧
                  Exit.Freed c' mkt p ∧ Exit.Paid c c' mkt p ∧ WayInv c c' pid dex :=
      h_use_1 h_case_39
    simp_all only [ne_eq, exists_and_left, not_false_eq_true, forall_const, not_exists, not_and,
      Decidable.not_not]

private theorem release_two_inv (keeps : Exit.KeepsCounts) {c : Chain} {pid dex vault mkt p : Pubkey}
    (h : Exit.Holder c pid dex vault p) (can : Exit.Settles c p)
    (is : MarketOf c pid dex mkt) (winding : (marketAt c mkt).status = STATUS_WINDDOWN) :
    ∃ n c₁, n ≤ 2 ∧ (∀ m c'', Unsigned pid c₁ m c'' → Unsigned pid c (n + m) c'') ∧
      Exit.Ready c₁ pid dex vault ∧ Exit.Move c c₁ pid dex p ∧
      Exit.Freed c₁ mkt p ∧ Exit.Paid c c₁ mkt p ∧ WayInv c c₁ pid dex := by
  have h_use := settle_inv keeps h can
  have h_use_1 :
    ∀ {x_0 : Chain},
      (∀ (m : Nat) (c'' : Chain), Unsigned pid x_0 m c'' → Unsigned pid c (m + 1) c'') →
        Exit.Ready x_0 pid dex vault →
          Exit.Move c x_0 pid dex p →
            Exit.Legs x_0 p →
              (∀ (k : Pubkey),
                  MarketOf c pid dex k →
                    (marketAt c k).status = STATUS_WINDDOWN → Exit.Paid c x_0 k p) →
                WayInv c x_0 pid dex →
                  ∃ (n : Nat),
                    ∃ (c' : Chain),
                      n ≤ 2 ∧
                        (∀ (m : Nat) (c'' : Chain),
                            Unsigned pid c' m c'' → Unsigned pid c (n + m) c'') ∧
                          Exit.Ready c' pid dex vault ∧
                            Exit.Move c c' pid dex p ∧
                              Exit.Freed c' mkt p ∧ Exit.Paid c c' mkt p ∧ WayInv c c' pid dex :=
    release_two_inv_of h is winding
  simp_all only [exists_and_left]
  obtain ⟨w, h_1⟩ := h_use
  obtain ⟨left, right⟩ := h_1
  obtain ⟨left_1, right⟩ := right
  obtain ⟨left_2, right⟩ := right
  obtain ⟨left_3, right⟩ := right
  obtain ⟨left_4, right⟩ := right
  obtain ⟨left_5, right⟩ := right
  apply @h_use_1
  intro m c'' a
  (rotate_left 5;
    (focus { exact right
      });
    rotate_right 5)
  simp_all only
  · simp_all only
  · simp_all only
  · simp_all only
  · intro k a a_1
    simp_all only

private theorem gainNow_le_kept_plus_rise_list (c : Chain) (mkt : Pubkey) :
    ∀ ls : List Rec.Leg, (∀ l ∈ ls, l.market = mkt) →
      (ls.map fun l => (Headline.booked c l).toNat).sum ≤
        (ls.map (·.posPnl.toNat)).sum +
          (ls.map fun l => (Exit.rawResult (marketAt c mkt) l).toNat).sum := by
  intro ls
  intro _
  set_option tactic.hygienic false in induction ls
  · have h_lem := @Exit.result_le_raw
    simp_all only [List.not_mem_nil, false_implies, implies_true, Int.toNat_le, Int.ofNat_toNat,
      Headline.booked, Headline.result, List.map_nil, List.sum_nil, Nat.add_zero, Std.le_refl]
  · have h_lem := @Exit.result_le_raw
    rename_i a
    simp_all only [List.mem_cons, or_true, implies_true, Headline.booked, Headline.result,
      forall_const, forall_eq_or_imp, Int.toNat_le, Int.ofNat_toNat, List.map_cons, List.sum_cons,
      ge_iff_le]
    obtain ⟨left, right⟩ := a
    subst left
    (grind [Exit.result_le_raw, Headline.booked, Headline.result])

private theorem gainNow_le_kept_plus_rise (c : Chain) (mkt p : Pubkey) :
    Audit.Exit.gainNow c mkt p ≤ Audit.Exit.gainKept c mkt p + Exit.rawRise c mkt p := by
  have h_use := gainNow_le_kept_plus_rise_list c mkt ((positions c p).filter (·.market = mkt))
  have h_lem := @List.mem_filter.{0}
  simp_all only [decide_eq_true_eq, implies_true, forall_const, List.mem_filter, Exit.gainNow,
    Exit.gainKept, Exit.rawRise]

private theorem list_sum_le_of_mem (f : Pubkey → Nat) :
    ∀ ks : List Pubkey, ∀ q ∈ ks, f q ≤ (ks.map f).sum := by
  intro ks
  intro q
  intro _
  set_option tactic.hygienic false in induction ks
  · simp_all only [List.not_mem_nil]
  · simp_all only [List.mem_cons, List.map_cons, List.sum_cons]
    (grind [])

private theorem booked_eq_of_uncut (m m₁ : Rec.Market) (l : Rec.Leg)
    (price : ∀ side, index m₁ side = index m side)
    (mine : l.posPnl.toNat ≤ m.totalPosPnl.toNat)
    (mine₁ : l.posPnl.toNat ≤ m₁.totalPosPnl.toNat)
    (room : m.totalPosPnl.toNat + (Exit.rawResult m l).toNat ≤ most)
    (room₁ : m₁.totalPosPnl.toNat + (Exit.rawResult m₁ l).toNat ≤ most) :
    (l.posPnl.toNat + (Audit.PortfolioText.resultOf m₁ m₁.totalPosPnl.toNat l) : Int).toNat =
      (l.posPnl.toNat + (Audit.PortfolioText.resultOf m m.totalPosPnl.toNat l) : Int).toNat := by
  have h0 :
    Audit.PortfolioText.resultOf m m.totalPosPnl.toNat l =
        max (-(most : Int)) (Exit.rawResult m l) ∨
      (l.side = SIDE_FLAT ∧ Audit.PortfolioText.resultOf m m.totalPosPnl.toNat l = 0) :=
    by
    have h_use := Exit.uncut m m.totalPosPnl.toNat l room mine
    have h_lem := @ite_eq_left.{1}
    have h_lem_1 := @ite_eq_left.{0}
    simp_all only [Exit.rawResult, most, Nat.reducePow, Nat.add_one_sub_one, Int.cast_ofNat_Int,
      Int.reduceNeg, ↓reduceIte, implies_true, imp_self]
  have h1 :
    Audit.PortfolioText.resultOf m₁ m₁.totalPosPnl.toNat l =
        max (-(most : Int)) (Exit.rawResult m₁ l) ∨
      (l.side = SIDE_FLAT ∧ Audit.PortfolioText.resultOf m₁ m₁.totalPosPnl.toNat l = 0) :=
    by
    have h_use := Exit.uncut m₁ m₁.totalPosPnl.toNat l room₁ mine₁
    have h_lem := @ite_eq_left.{1}
    have h_lem_1 := @ite_eq_left.{0}
    simp_all only [Exit.rawResult, most, Nat.reducePow, Nat.add_one_sub_one, Int.cast_ofNat_Int,
      Int.reduceNeg, ↓reduceIte, implies_true, imp_self]
  have hraw : Exit.rawResult m₁ l = Exit.rawResult m l :=
    by
    have h_use := price
    have h_lem := @ite_eq_left.{1}
    have h_lem_1 := @ite_eq_left.{0}
    simp_all only [implies_true, Exit.rawResult, most, Nat.reducePow, Nat.add_one_sub_one,
      Int.cast_ofNat_Int, Int.reduceNeg, ↓reduceIte, imp_self]
  have h_use := hraw
  set_option tactic.hygienic false in cases h_case_42 : h0
  · set_option tactic.hygienic false in cases h_case_43 : h1
    · set_option tactic.hygienic false in cases h_case_46 : h1
      · have h_lem := @ite_eq_left.{1}
        have h_lem_1 := @ite_eq_left.{0}
        subst h_case_42 h_case_43
        simp_all only [Exit.rawResult, most, Nat.reducePow, Nat.add_one_sub_one, Int.cast_ofNat_Int,
          Int.reduceNeg, ↓reduceIte, implies_true, imp_self, true_or]
      · have h_lem := @ite_eq_left.{1}
        have h_lem_1 := @ite_eq_left.{0}
        subst h_case_42 h_case_43
        simp_all only [Exit.rawResult, ↓reduceIte, Int.toNat_zero, Nat.add_zero, most,
          Nat.reducePow, Nat.add_one_sub_one, Int.cast_ofNat_Int, Int.reduceNeg, implies_true,
          imp_self, true_and, true_or]
    · set_option tactic.hygienic false in cases h_case_46 : h1
      · have h_lem := @ite_eq_left.{1}
        have h_lem_1 := @ite_eq_left.{0}
        subst h_case_42 h_case_43
        simp_all only [Exit.rawResult, ↓reduceIte, Int.toNat_zero, Nat.add_zero, most,
          Nat.reducePow, Nat.add_one_sub_one, Int.cast_ofNat_Int, Int.reduceNeg, implies_true,
          imp_self, and_self, or_true, Int.add_zero, Int.toNat_natCast]
        simp_all only [most, Nat.reducePow, Nat.add_one_sub_one, Int.cast_ofNat_Int, Int.reduceNeg,
          Exit.rawResult, ↓reduceIte]
        obtain ⟨left, right⟩ := h_1
        simp_all only [Int.reduceNeg, ↓reduceIte, Int.add_zero, Int.toNat_natCast]
      · have h_lem := @ite_eq_left.{1}
        have h_lem_1 := @ite_eq_left.{0}
        subst h_case_42 h_case_43
        simp_all only [Exit.rawResult, ↓reduceIte, Int.toNat_zero, Nat.add_zero, most,
          Nat.reducePow, Nat.add_one_sub_one, Int.cast_ofNat_Int, Int.reduceNeg, implies_true,
          imp_self, and_self, or_true, Int.add_zero, Int.toNat_natCast]
        simp_all only [and_self, Int.reduceNeg]
        obtain ⟨left, right⟩ := h_2
        rfl
  · set_option tactic.hygienic false in cases h_case_43 : h1
    · set_option tactic.hygienic false in cases h_case_46 : h1
      · have h_lem := @ite_eq_left.{1}
        have h_lem_1 := @ite_eq_left.{0}
        subst h_case_42 h_case_43
        simp_all only [Exit.rawResult, ↓reduceIte, Int.toNat_zero, Nat.add_zero, most,
          Nat.reducePow, Nat.add_one_sub_one, implies_true, imp_self, Int.cast_ofNat_Int,
          Int.reduceNeg, true_and, true_or, Int.add_zero, Int.toNat_natCast]
        simp_all only [most, Nat.reducePow, Nat.add_one_sub_one, Int.cast_ofNat_Int, Int.reduceNeg,
          Exit.rawResult, ↓reduceIte]
        obtain ⟨left, right⟩ := h
        rfl
      · have h_lem := @ite_eq_left.{1}
        have h_lem_1 := @ite_eq_left.{0}
        subst h_case_42 h_case_43
        obtain ⟨left, right⟩ := h
        obtain ⟨left_1, right_1⟩ := h_2
        (omega)
    · set_option tactic.hygienic false in cases h_case_46 : h1
      · have h_lem := @ite_eq_left.{1}
        have h_lem_1 := @ite_eq_left.{0}
        subst h_case_42 h_case_43
        simp_all only [Exit.rawResult, ↓reduceIte, Int.toNat_zero, Nat.add_zero, most,
          Nat.reducePow, Nat.add_one_sub_one, true_and, implies_true, imp_self, Int.cast_ofNat_Int,
          Int.reduceNeg, and_self, or_true, Int.add_zero, Int.toNat_natCast]
      · have h_lem := @ite_eq_left.{1}
        have h_lem_1 := @ite_eq_left.{0}
        subst h_case_42 h_case_43
        simp_all only [Exit.rawResult, ↓reduceIte, Int.toNat_zero, Nat.add_zero, most,
          Nat.reducePow, Nat.add_one_sub_one, true_and, implies_true, imp_self, Int.cast_ofNat_Int,
          Int.reduceNeg, and_self, or_true, Int.add_zero, Int.toNat_natCast]

private theorem gainNow_eq_of_uncut_leg {c c₁ : Chain} {pid dex mkt q : Pubkey}
    (sane : Sane c pid dex) (sane₁ : Sane c₁ pid dex)
    (is : MarketOf c pid dex mkt) (is₁ : MarketOf c₁ pid dex mkt)
    (isQ : PortfolioOf c pid dex q) (isQ₁ : PortfolioOf c₁ pid dex q)
    (same_pos : positions c₁ q = positions c q)
    (price : ∀ l ∈ positions c q, ∀ side,
      index (marketAt c₁ l.market) side = index (marketAt c l.market) side)
    (room0 : (marketAt c mkt).totalPosPnl.toNat + Exit.rawRise c mkt q ≤ most)
    (room1 : (marketAt c₁ mkt).totalPosPnl.toNat + Exit.rawRise c₁ mkt q ≤ most)
    {l : Rec.Leg} (inside : l ∈ positions c q) (here : l.market = mkt) :
    (Headline.booked c₁ l).toNat = (Headline.booked c l).toNat := by
  have hfilt : (positions c q).filter (·.market = mkt) = [l] :=
    by
    have h_use := Exit.one_here sane is isQ inside here
    subst here
    simp_all only
  have hinside₁ : l ∈ positions c₁ q :=
    by
    have h_use := same_pos
    have h_use_1 := inside
    subst here
    simp_all only
  have hfilt₁ : (positions c₁ q).filter (·.market = mkt) = [l] :=
    by
    have h_use := Exit.one_here sane₁ is₁ isQ₁ hinside₁ here
    subst here
    simp_all only
  have hmine : l.posPnl.toNat ≤ (marketAt c mkt).totalPosPnl.toNat :=
    by
    have h_use := Exit.gainKept_le sane is isQ
    have h_use_1 := hfilt
    subst here
    simp_all only [Exit.gainKept, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      Nat.add_zero]
  have hmine₁ : l.posPnl.toNat ≤ (marketAt c₁ mkt).totalPosPnl.toNat :=
    by
    have h_use := Exit.gainKept_le sane₁ is₁ isQ₁
    have h_use_1 := hfilt₁
    subst here
    simp_all only [Exit.gainKept, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      Nat.add_zero]
  have hroom0 :
    (marketAt c mkt).totalPosPnl.toNat + (Exit.rawResult (marketAt c mkt) l).toNat ≤ most :=
    by
    have h_use := room0
    have h_use_1 := hfilt
    subst here
    simp_all only [Exit.rawRise, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      Nat.add_zero]
  have hroom1 :
    (marketAt c₁ mkt).totalPosPnl.toNat + (Exit.rawResult (marketAt c₁ mkt) l).toNat ≤ most :=
    by
    have h_use := room1
    have h_use_1 := hfilt₁
    subst here
    simp_all only [Exit.rawRise, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      Nat.add_zero]
  have hprice_l : ∀ side, index (marketAt c₁ mkt) side = index (marketAt c mkt) side :=
    by
    intro side
    have h_use := price l inside
    have h_use_1 := here
    subst here
    have fwd : index (marketAt c₁ l.market) side = index (marketAt c l.market) side :=
      price l inside side
    simp_all only [implies_true]
  have h_use :=
    booked_eq_of_uncut (marketAt c mkt) (marketAt c₁ mkt) l hprice_l hmine hmine₁ hroom0 hroom1
  subst here
  simp_all only [implies_true, Headline.booked, Headline.result]

private theorem gainNow_eq_of_uncut {c c₁ : Chain} {pid dex mkt q : Pubkey}
    (sane : Sane c pid dex) (sane₁ : Sane c₁ pid dex)
    (is : MarketOf c pid dex mkt) (is₁ : MarketOf c₁ pid dex mkt)
    (isQ : PortfolioOf c pid dex q) (isQ₁ : PortfolioOf c₁ pid dex q)
    (same_pos : positions c₁ q = positions c q)
    (price : ∀ l ∈ positions c q, ∀ side,
      index (marketAt c₁ l.market) side = index (marketAt c l.market) side)
    (room0 : (marketAt c mkt).totalPosPnl.toNat + Exit.rawRise c mkt q ≤ most)
    (room1 : (marketAt c₁ mkt).totalPosPnl.toNat + Exit.rawRise c₁ mkt q ≤ most) :
    Audit.Exit.gainNow c₁ mkt q = Audit.Exit.gainNow c mkt q := by
  have hcongr :
    ∀ l ∈ (positions c q).filter (·.market = mkt),
      (Headline.booked c₁ l).toNat = (Headline.booked c l).toNat :=
    by
    intro l
    intro _
    have h_use :
      ∀ {x_0 : Rec.Leg},
        x_0 ∈ positions c q →
          x_0.market = mkt → (Headline.booked c₁ x_0).toNat = (Headline.booked c x_0).toNat :=
      gainNow_eq_of_uncut_leg sane sane₁ is is₁ isQ isQ₁ same_pos price room0 room1
    have h_lem := @List.mem_filter.{0}
    have h_lem_1 := @decide_eq_true_eq
    have h_lem_2 := @List.map_congr_left.{0, 0}
    simp_all only [List.mem_filter, implies_true, decide_eq_true_eq, List.map_inj_left]
  have h_use := same_pos
  have h_use_1 := hcongr
  have h_lem := @List.map_congr_left.{0, 0}
  have fwd :
    Eq (α := List Nat)
      (List.map (fun (a : Rec.Leg) => (Headline.booked c₁ a).toNat)
        (List.filter (fun (x : Rec.Leg) => decide (x.market = mkt)) (positions c q)))
      (List.map (fun (a : Rec.Leg) => (Headline.booked c a).toNat)
        (List.filter (fun (x : Rec.Leg) => decide (x.market = mkt)) (positions c q))) :=
    List.map_congr_left hcongr
  simp_all only [List.mem_filter, decide_eq_true_eq, decide_true, and_self, implies_true, and_imp,
    List.map_inj_left, List.map_congr_left, Exit.gainNow]

private theorem release_step_rest_same {c c₁ : Chain} {pid dex vault p q : Pubkey}
    (hq : Exit.Holder c pid dex vault q) (move₁ : Exit.Move c c₁ pid dex p) (ne : q ≠ p) :
    positions c₁ q = positions c q ∧ Headline.money c₁ q = Headline.money c q ∧
      (∀ l ∈ positions c q, ∀ side,
        index (marketAt c₁ l.market) side = index (marketAt c l.market) side) ∧
      Audit.Exit.lossNow c₁ q = Audit.Exit.lossNow c q := by
  have hprice :
    ∀ l ∈ positions c q,
      ∀ side, index (marketAt c₁ l.market) side = index (marketAt c l.market) side :=
    by
    intro l
    intro _
    intro side
    have h_use :
      ∀ {x_0 : Rec.Leg},
        x_0 ∈ positions c q →
          MarketOf c pid dex x_0.market ∧ x_0.marketId = (marketAt c x_0.market).marketId :=
      Exit.Holder.leg hq
    have h_use_1 := Exit.Move.market move₁
    rename_i a
    have fwd : MarketOf c pid dex l.market ∧ l.marketId = (marketAt c l.market).marketId := h_use a
    simp_all only [ne_eq, Exit.Calm, and_self]
  have hloss : Audit.Exit.lossNow c₁ q = Audit.Exit.lossNow c q :=
    by
    have h_use := Exit.lossNow_same (Exit.Move.keeps hq move₁ ne).1
    have h_use_1 := hprice
    simp_all only [ne_eq, implies_true, forall_const]
  have h_use := (Exit.Move.keeps hq move₁ ne).1
  have h_use_1 := hprice
  have h_use_2 := hloss
  have h_use_3 := move₁.others _ ne hq.is
  simp_all only [ne_eq, implies_true, Headline.money, portfolioAt, Nat.add_left_cancel_iff,
    and_self]

private theorem rawResult_eq_of_index (m m₁ : Rec.Market) (l : Rec.Leg)
    (h : ∀ side, index m₁ side = index m side) :
    Exit.rawResult m₁ l = Exit.rawResult m l := by
  have h_use := h
  simp_all only [implies_true, Exit.rawResult]

private theorem release_step_rawRise {c c₁ : Chain} {pid dex vault mkt p q : Pubkey}
    (hq : Exit.Holder c pid dex vault q) (move₁ : Exit.Move c c₁ pid dex p) (ne : q ≠ p) :
    Exit.rawRise c₁ mkt q = Exit.rawRise c mkt q := by
  have hsame : positions c₁ q = positions c q :=
    by
    have h_use := (release_step_rest_same hq move₁ ne).1
    simp_all only [ne_eq]
  have hfilt : (positions c₁ q).filter (·.market = mkt) = (positions c q).filter (·.market = mkt) :=
    by
    have h_use := congrArg (List.filter (·.market = mkt)) hsame
    simp_all only [ne_eq]
  have hprice :
    ∀ l ∈ positions c q,
      ∀ side, index (marketAt c₁ l.market) side = index (marketAt c l.market) side :=
    by
    intro l
    intro _
    intro side
    have h_use := (release_step_rest_same hq move₁ ne).2.2.1
    rename_i a
    have fwd : index (marketAt c₁ l.market) side = index (marketAt c l.market) side :=
      h_use l a side
    simp_all only [ne_eq]
  have hcongr :
    ∀ l ∈ (positions c q).filter (·.market = mkt),
      (Exit.rawResult (marketAt c₁ mkt) l).toNat = (Exit.rawResult (marketAt c mkt) l).toNat :=
    by
    intro l
    intro _
    have h_use := hprice
    have h_lem := @List.mem_filter.{0}
    have h_lem_1 := @decide_eq_true_eq
    have h_lem_2 := @rawResult_eq_of_index
    rename_i a
    simp_all only [ne_eq, implies_true, List.mem_filter, decide_eq_true_eq]
    obtain ⟨left, right⟩ := a
    subst right
    (grind [rawResult_eq_of_index, Exit.rawRise])
  have hmap :
    ((positions c q).filter (·.market = mkt)).map
        (fun l => (Exit.rawResult (marketAt c₁ mkt) l).toNat) =
      ((positions c q).filter (·.market = mkt)).map
        (fun l => (Exit.rawResult (marketAt c mkt) l).toNat) :=
    by
    have h_use := hcongr
    have h_lem := @List.map_congr_left.{0, 0}
    have fwd :
      Eq (α := List Nat)
        (List.map (fun (a : Rec.Leg) => (Exit.rawResult (marketAt c₁ mkt) a).toNat)
          (List.filter (fun (x : Rec.Leg) => decide (x.market = mkt)) (positions c q)))
        (List.map (fun (a : Rec.Leg) => (Exit.rawResult (marketAt c mkt) a).toNat)
          (List.filter (fun (x : Rec.Leg) => decide (x.market = mkt)) (positions c q))) :=
      List.map_congr_left hcongr
    simp_all only [ne_eq, List.mem_filter, decide_eq_true_eq, decide_true, and_self, implies_true,
      and_imp, List.map_inj_left, List.map_congr_left]
  have hmap' :
    ((positions c₁ q).filter (·.market = mkt)).map
        (fun l => (Exit.rawResult (marketAt c₁ mkt) l).toNat) =
      ((positions c q).filter (·.market = mkt)).map
        (fun l => (Exit.rawResult (marketAt c mkt) l).toNat) :=
    by
    have h_use := hfilt
    have h_use_1 := hmap
    simp_all only [ne_eq, List.mem_filter, decide_eq_true_eq, and_imp, List.map_inj_left,
      implies_true]
  have h_use := congrArg List.sum hmap'
  simp_all only [ne_eq, List.mem_filter, decide_eq_true_eq, and_imp, List.map_inj_left,
    implies_true, Exit.rawRise]

private theorem nat_le_of_add_add_le {a b c d m : Nat} (h1 : a + b + c ≤ m) (h2 : d ≤ c) :
    a + d ≤ m := by
  (omega)

private theorem nat_le_of_add_le {a c d m : Nat} (h1 : a + c ≤ m) (h2 : d ≤ c) :
    a + d ≤ m := by
  (omega)

private theorem release_step_gainNow_q {c c₁ : Chain} {pid dex vault mkt p q : Pubkey}
    {rest : List Pubkey} (sane : Sane c pid dex) (sane₁ : Sane c₁ pid dex)
    (is : MarketOf c pid dex mkt) (is₁ : MarketOf c₁ pid dex mkt)
    (hq : Exit.Holder c pid dex vault q) (move₁ : Exit.Move c c₁ pid dex p)
    (ne : q ≠ p) (mem : q ∈ rest)
    (htotal : (marketAt c mkt).totalPosPnl.toNat + Exit.rawRise c mkt p +
      (rest.map (Exit.rawRise c mkt)).sum ≤ most)
    (hroom1 : NoGainCut c₁ mkt rest)
    (hrise_same : ∀ r ∈ rest, Exit.rawRise c₁ mkt r = Exit.rawRise c mkt r) :
    Audit.Exit.gainNow c₁ mkt q = Audit.Exit.gainNow c mkt q := by
  have hle0 : Exit.rawRise c mkt q ≤ (rest.map (Exit.rawRise c mkt)).sum :=
    by
    have h_use := list_sum_le_of_mem (Exit.rawRise c mkt) rest q mem
    have fwd : Exit.rawRise c₁ mkt q = Exit.rawRise c mkt q := hrise_same q mem
    simp_all only [ne_eq]
  have hroom0 : (marketAt c mkt).totalPosPnl.toNat + Exit.rawRise c mkt q ≤ most :=
    by
    have h_use := nat_le_of_add_add_le htotal hle0
    have fwd : Exit.rawRise c₁ mkt q = Exit.rawRise c mkt q := hrise_same q mem
    simp_all only [ne_eq]
  have hrest_rise1 :
    rest.map (Exit.rawRise c₁ mkt) =
      rest.map
        (fun r =>
          (((positions c₁ r).filter (·.market = mkt)).map fun l =>
              (Exit.rawResult (marketAt c₁ mkt) l).toNat).sum) :=
    by
    have h_lem := @List.map_congr_left.{0, 0}
    have fwd : Exit.rawRise c₁ mkt q = Exit.rawRise c mkt q := hrise_same q mem
    have fwd_1 : List.map (Exit.rawRise c₁ mkt) rest = List.map (Exit.rawRise c mkt) rest :=
      List.map_congr_left hrise_same
    simp_all only [ne_eq, Exit.rawRise, List.mem_filter, decide_eq_true_eq, and_imp,
      List.map_inj_left, implies_true, List.map_congr_left]
  have hle1 : Exit.rawRise c₁ mkt q ≤ (rest.map (Exit.rawRise c₁ mkt)).sum :=
    by
    have h_use := list_sum_le_of_mem (Exit.rawRise c₁ mkt) rest q mem
    have fwd : Exit.rawRise c₁ mkt q = Exit.rawRise c mkt q := hrise_same q mem
    simp_all only [ne_eq, List.map_inj_left]
  have hroom1_sum :
    (marketAt c₁ mkt).totalPosPnl.toNat + (rest.map (Exit.rawRise c₁ mkt)).sum ≤ most :=
    by
    have h_use := hroom1
    have h_use_1 := hrest_rise1
    have fwd : Exit.rawRise c₁ mkt q = Exit.rawRise c mkt q := hrise_same q mem
    simp_all only [ne_eq, NoGainCut, List.map_inj_left, ge_iff_le]
    have fwd :
      Exit.rawRise c₁ mkt q =
        List.sum
          (List.map (fun (l : Rec.Leg) => (Exit.rawResult (marketAt c₁ mkt) l).toNat)
            (List.filter (fun (x : Rec.Leg) => decide (x.market = mkt)) (positions c₁ q))) :=
      hrise_same q mem
    simp_all only
    exact hroom1
  have hroom_q1 : (marketAt c₁ mkt).totalPosPnl.toNat + Exit.rawRise c₁ mkt q ≤ most :=
    by
    have h_use := nat_le_of_add_le hroom1_sum hle1
    have fwd : Exit.rawRise c₁ mkt q = Exit.rawRise c mkt q := hrise_same q mem
    simp_all only [ne_eq, List.map_inj_left]
  have hsame :
    positions c₁ q = positions c q ∧
      ∀ l ∈ positions c q,
        ∀ side, index (marketAt c₁ l.market) side = index (marketAt c l.market) side :=
    by
    have h_use := release_step_rest_same hq move₁ ne
    have fwd : Exit.rawRise c₁ mkt q = Exit.rawRise c mkt q := hrise_same q mem
    simp_all only [ne_eq, List.map_inj_left, implies_true, and_self]
  have hisQ₁ : PortfolioOf c₁ pid dex q :=
    by
    have h_use := (move₁.portfolio q).mpr hq.is
    have fwd : Exit.rawRise c₁ mkt q = Exit.rawRise c mkt q := hrise_same q mem
    simp_all only [ne_eq, List.map_inj_left]
  have h_use := gainNow_eq_of_uncut sane sane₁ is is₁ hq.is hisQ₁ hsame.1 hsame.2 hroom0 hroom_q1
  have fwd : Exit.rawRise c₁ mkt q = Exit.rawRise c mkt q := hrise_same q mem
  simp_all only [ne_eq, List.map_inj_left]

private theorem release_step_noGainCut {c c₁ : Chain} {pid dex vault mkt p : Pubkey}
    {rest : List Pubkey} (ready : Exit.Ready c pid dex vault)
    (ready₁ : Exit.Ready c₁ pid dex vault) (there : DexOf c pid dex)
    (lives : (c.acctOrEmpty dex).lamports ≠ 0) (numbers : Exit.Numbers c pid dex)
    (is : MarketOf c pid dex mkt) (is₁ : MarketOf c₁ pid dex mkt)
    (move₁ : Exit.Move c c₁ pid dex p) (paid : Exit.Paid c c₁ mkt p)
    (isP : PortfolioOf c pid dex p) (apart : p ∉ rest)
    (eachR : ∀ q ∈ rest, PortfolioOf c pid dex q)
    (room : NoGainCut c mkt (p :: rest)) :
    NoGainCut c₁ mkt rest ∧
      ∀ q ∈ rest, Audit.Exit.gainNow c₁ mkt q = Audit.Exit.gainNow c mkt q := by
  have hrest_rise :
    rest.map (Exit.rawRise c mkt) =
      rest.map
        (fun q =>
          (((positions c q).filter (·.market = mkt)).map fun l =>
              (Exit.rawResult (marketAt c mkt) l).toNat).sum) :=
    by
    have h_lem := @List.map_congr_left.{0, 0}
    simp_all only [ne_eq, List.map_inj_left, implies_true, Exit.rawRise, List.mem_filter,
      decide_eq_true_eq, and_imp]
  have hrest_rise1 :
    rest.map (Exit.rawRise c₁ mkt) =
      rest.map
        (fun q =>
          (((positions c₁ q).filter (·.market = mkt)).map fun l =>
              (Exit.rawResult (marketAt c₁ mkt) l).toNat).sum) :=
    by
    have h_lem := @List.map_congr_left.{0, 0}
    simp_all only [ne_eq, Exit.rawRise, List.mem_filter, decide_eq_true_eq, and_imp,
      List.map_inj_left, implies_true]
  have htotal :
    (marketAt c mkt).totalPosPnl.toNat + Exit.rawRise c mkt p +
        (rest.map (Exit.rawRise c mkt)).sum ≤
      most :=
    by
    have h_use := room
    have h_use_1 := hrest_rise
    have h_lem := @Nat.add_assoc
    simp_all only [ne_eq, NoGainCut, List.map_cons, List.sum_cons, List.map_inj_left, Exit.rawRise,
      implies_true, ge_iff_le]
    exact room
  have hq : ∀ q ∈ rest, Exit.Holder c pid dex vault q :=
    by
    intro q
    intro _
    have h_use := ready
    have h_use_1 := there
    have h_use_2 := lives
    have h_use_3 := numbers
    have h_use_4 := eachR
    have h_lem := @Exit.Holder.mk
    rename_i a
    have fwd : PortfolioOf c pid dex q := eachR q a
    simp_all only [ne_eq, not_false_eq_true, Exit.Numbers, implies_true, List.map_inj_left]
  have hne : ∀ q ∈ rest, q ≠ p := by
    intro q
    intro _
    have h_use := apart
    rename_i a
    have fwd : PortfolioOf c pid dex q := eachR q a
    have fwd_1 : Exit.Holder c pid dex vault q := hq q a
    simp_all only [ne_eq, not_false_eq_true, List.map_inj_left]
    have fwd : PortfolioOf c pid dex q := eachR q a
    have fwd_1 : Exit.Holder c pid dex vault q := hq q a
    simp_all only
    apply Not.intro
    intro a_1
    subst a_1
    simp_all only
  have hrise_same : ∀ q ∈ rest, Exit.rawRise c₁ mkt q = Exit.rawRise c mkt q :=
    by
    intro q
    intro _
    have h_use := hq
    have h_use_1 := hne
    have h_lem := @release_step_rawRise
    rename_i a
    have fwd : PortfolioOf c pid dex q := eachR q a
    have fwd_1 : q ≠ p := hne q a
    have fwd_2 : Exit.Holder c pid dex vault q := hq q a
    have fwd_3 : Exit.rawRise c₁ dex q = Exit.rawRise c dex q :=
      release_step_rawRise fwd_2 move₁ fwd_1
    have fwd_4 : Exit.rawRise c₁ vault q = Exit.rawRise c vault q :=
      release_step_rawRise fwd_2 move₁ fwd_1
    have fwd_5 : Exit.rawRise c₁ p q = Exit.rawRise c p q := release_step_rawRise fwd_2 move₁ fwd_1
    have fwd_6 : Exit.rawRise c₁ pid q = Exit.rawRise c pid q :=
      release_step_rawRise fwd_2 move₁ fwd_1
    have fwd_7 : Exit.rawRise c₁ q q = Exit.rawRise c q q := release_step_rawRise fwd_2 move₁ fwd_1
    have fwd_8 : Exit.rawRise c₁ mkt q = Exit.rawRise c mkt q :=
      release_step_rawRise fwd_2 move₁ fwd_1
    simp_all only [ne_eq, List.map_inj_left, implies_true, not_false_eq_true]
  have hsum_rise : (rest.map (Exit.rawRise c₁ mkt)).sum = (rest.map (Exit.rawRise c mkt)).sum :=
    by
    have h_use := congrArg List.sum (List.map_congr_left hrise_same)
    simp_all only [ne_eq, List.map_inj_left]
  have hroom1 : NoGainCut c₁ mkt rest :=
    by
    have h_use := htotal
    have h_use_1 := hsum_rise
    have h_use_2 := hrest_rise1
    have h_use_3 := gainNow_le_kept_plus_rise c mkt p
    have h_use_4 := paid.owed
    have h_use_5 := paid.gain
    simp_all only [ne_eq, NoGainCut, List.map_cons, List.sum_cons, List.map_inj_left, ge_iff_le,
      implies_true]
    (omega)
  have hres_q : ∀ q ∈ rest, Audit.Exit.gainNow c₁ mkt q = Audit.Exit.gainNow c mkt q :=
    by
    intro q
    intro _
    have h_use := fun q hqm =>
      release_step_gainNow_q ready.sane ready₁.sane is is₁ (hq q hqm) move₁ (hne q hqm) hqm htotal
        hroom1 hrise_same
    rename_i a
    have fwd : PortfolioOf c pid dex q := eachR q a
    have fwd_1 : q ≠ p := hne q a
    have fwd_2 : Exit.Holder c pid dex vault q := hq q a
    have fwd_3 : Exit.rawRise c₁ mkt q = Exit.rawRise c mkt q := hrise_same q a
    have fwd_4 : Exit.gainNow c₁ mkt q = Exit.gainNow c mkt q := h_use q a
    simp_all only [ne_eq, List.map_inj_left, not_false_eq_true]
  have h_use := hroom1
  have h_use_1 := hres_q
  simp_all only [ne_eq, List.map_inj_left, implies_true, and_self]

private theorem release_nil {c : Chain} {pid dex vault mkt : Pubkey}
    (ready : Exit.Ready c pid dex vault) (is : MarketOf c pid dex mkt)
    (winding : (marketAt c mkt).status = STATUS_WINDDOWN) :
    ∃ n c', n ≤ 2 * ([] : List Pubkey).length ∧
      (∀ m c'', Unsigned pid c' m c'' → Unsigned pid c (n + m) c'') ∧
      Exit.Ready c' pid dex vault ∧ MarketOf c' pid dex mkt ∧
      (marketAt c' mkt).status = STATUS_WINDDOWN ∧
      (∀ p ∈ ([] : List Pubkey), Exit.Freed c' mkt p) ∧
      (∀ q, q ∉ ([] : List Pubkey) → PortfolioOf c pid dex q → c'.acctOrEmpty q = c.acctOrEmpty q) ∧
      (∀ p ∈ ([] : List Pubkey), Headline.money c p ≤ Headline.money c' p + Audit.Exit.lossNow c p) ∧
      (NoGainCut c mkt [] →
        ∀ p ∈ ([] : List Pubkey), Audit.Exit.gainKept c' mkt p = Audit.Exit.gainNow c mkt p) ∧
      (marketAt c mkt).realizedPool.toNat ≤ (marketAt c' mkt).realizedPool.toNat ∧
      (NoGainCut c mkt [] →
        (marketAt c' mkt).totalPosPnl.toNat + (([] : List Pubkey).map (Audit.Exit.gainKept c mkt)).sum =
          (marketAt c mkt).totalPosPnl.toNat + (([] : List Pubkey).map (Audit.Exit.gainNow c mkt)).sum) ∧
      WayInv c c' pid dex := by
  have h_lem := @WayInv.refl
  simp_all only [List.length_nil, Nat.mul_zero, Nat.le_zero_eq, List.not_mem_nil, false_implies,
    implies_true, not_false_eq_true, forall_const, List.map_nil, List.sum_nil, Nat.add_zero,
    true_and, exists_and_left, exists_eq_left, Nat.zero_add]
  (grind [WayInv.refl])

private theorem release_cons_step {pid dex vault mkt p : Pubkey} {rest : List Pubkey}
    {c c₁ c' : Chain} {n n' : Nat}
    (ready : Exit.Ready c pid dex vault) (there : DexOf c pid dex)
    (lives : (c.acctOrEmpty dex).lamports ≠ 0) (numbers : Exit.Numbers c pid dex)
    (is : MarketOf c pid dex mkt) (isP : PortfolioOf c pid dex p)
    (apart : p ∉ rest) (eachR : ∀ q ∈ rest, PortfolioOf c pid dex q)
    (hn : n ≤ 2) (path : ∀ m c'', Unsigned pid c₁ m c'' → Unsigned pid c (n + m) c'')
    (ready₁ : Exit.Ready c₁ pid dex vault) (move₁ : Exit.Move c c₁ pid dex p)
    (freed : Exit.Freed c₁ mkt p) (paid : Exit.Paid c c₁ mkt p) (way₁ : WayInv c c₁ pid dex)
    (is₁ : MarketOf c₁ pid dex mkt)
    (hn' : n' ≤ 2 * rest.length) (path' : ∀ m c'', Unsigned pid c' m c'' → Unsigned pid c₁ (n' + m) c'')
    (ready' : Exit.Ready c' pid dex vault) (is' : MarketOf c' pid dex mkt)
    (winding' : (marketAt c' mkt).status = STATUS_WINDDOWN)
    (done : ∀ q ∈ rest, Exit.Freed c' mkt q)
    (untouched : ∀ q, q ∉ rest → PortfolioOf c₁ pid dex q → c'.acctOrEmpty q = c₁.acctOrEmpty q)
    (money' : ∀ q ∈ rest, Headline.money c₁ q ≤ Headline.money c' q + Audit.Exit.lossNow c₁ q)
    (gains' : NoGainCut c₁ mkt rest →
      ∀ q ∈ rest, Audit.Exit.gainKept c' mkt q = Audit.Exit.gainNow c₁ mkt q)
    (pool' : (marketAt c₁ mkt).realizedPool.toNat ≤ (marketAt c' mkt).realizedPool.toNat)
    (owed' : NoGainCut c₁ mkt rest →
      (marketAt c' mkt).totalPosPnl.toNat + (rest.map (Audit.Exit.gainKept c₁ mkt)).sum =
        (marketAt c₁ mkt).totalPosPnl.toNat + (rest.map (Audit.Exit.gainNow c₁ mkt)).sum)
    (way' : WayInv c₁ c' pid dex) :
    n + n' ≤ 2 * (p :: rest).length ∧
      (∀ m c₃, Unsigned pid c' m c₃ → Unsigned pid c (n + n' + m) c₃) ∧
      Exit.Ready c' pid dex vault ∧ MarketOf c' pid dex mkt ∧
      (marketAt c' mkt).status = STATUS_WINDDOWN ∧
      (∀ q ∈ p :: rest, Exit.Freed c' mkt q) ∧
      (∀ q, q ∉ p :: rest → PortfolioOf c pid dex q → c'.acctOrEmpty q = c.acctOrEmpty q) ∧
      (∀ q ∈ p :: rest, Headline.money c q ≤ Headline.money c' q + Audit.Exit.lossNow c q) ∧
      (NoGainCut c mkt (p :: rest) →
        ∀ q ∈ p :: rest, Audit.Exit.gainKept c' mkt q = Audit.Exit.gainNow c mkt q) ∧
      (marketAt c mkt).realizedPool.toNat ≤ (marketAt c' mkt).realizedPool.toNat ∧
      (NoGainCut c mkt (p :: rest) →
        (marketAt c' mkt).totalPosPnl.toNat + ((p :: rest).map (Audit.Exit.gainKept c mkt)).sum =
          (marketAt c mkt).totalPosPnl.toNat + ((p :: rest).map (Audit.Exit.gainNow c mkt)).sum) ∧
      WayInv c c' pid dex := by
  have headMoney : Headline.money c' p = Headline.money c₁ p :=
    by
    have h_use := untouched p apart ((move₁.portfolio p).mpr isP)
    simp_all only [ne_eq, Headline.money, portfolioAt, not_false_eq_true, Nat.add_left_cancel_iff]
  have headGain : Audit.Exit.gainKept c' mkt p = Audit.Exit.gainKept c₁ mkt p :=
    by
    have h_use := untouched p apart ((move₁.portfolio p).mpr isP)
    simp_all only [ne_eq, Exit.gainKept, positions, decide_not, List.filter_filter,
      not_false_eq_true]
  have hcut :
    NoGainCut c mkt (p :: rest) →
      NoGainCut c₁ mkt rest ∧
        ∀ q ∈ rest, Audit.Exit.gainNow c₁ mkt q = Audit.Exit.gainNow c mkt q :=
    by
    intro _
    have h_use :=
      release_step_noGainCut ready ready₁ there lives numbers is is₁ move₁ paid isP apart eachR
    rename_i a
    have fwd :
      NoGainCut c₁ mkt rest ∧
        ∀ (q : Pubkey), q ∈ rest → Exit.gainNow c₁ mkt q = Exit.gainNow c mkt q :=
      h_use a
    simp_all only [ne_eq, forall_const, implies_true, and_self, imp_self]
  have hway : WayInv c c' pid dex :=
    by
    have h_use := way₁.trans way'
    simp_all only [ne_eq]
  have hne : ∀ q ∈ rest, q ≠ p := by
    intro q
    intro _
    have h_use := apart
    rename_i a
    have fwd : Exit.Freed c' mkt q := done q a
    have fwd_1 : PortfolioOf c pid dex q := eachR q a
    have fwd_2 : Headline.money c₁ q ≤ Headline.money c' q + Exit.lossNow c₁ q := money' q a
    simp_all only [ne_eq, not_false_eq_true]
    have fwd : Exit.Freed c' mkt q := done q a
    have fwd_1 : PortfolioOf c pid dex q := eachR q a
    have fwd_2 : Headline.money c₁ q ≤ Headline.money c' q + Exit.lossNow c₁ q := money' q a
    simp_all only
    apply Not.intro
    intro a_1
    subst a_1
    simp_all only
  have hq : ∀ q ∈ rest, Exit.Holder c pid dex vault q :=
    by
    intro q
    intro _
    have h_use := ready
    have h_use_1 := eachR
    have h_use_2 := there
    have h_use_3 := lives
    have h_use_4 := numbers
    have h_lem := @Exit.Holder.mk
    rename_i a
    have fwd : Exit.Freed c' mkt q := done q a
    have fwd_1 : PortfolioOf c pid dex q := eachR q a
    have fwd_2 : q ≠ p := hne q a
    have fwd_3 : Headline.money c₁ q ≤ Headline.money c' q + Exit.lossNow c₁ q := money' q a
    simp_all only [ne_eq, not_false_eq_true, Exit.Numbers, implies_true]
  have hrest_same :
    ∀ q ∈ rest,
      positions c₁ q = positions c q ∧
        Headline.money c₁ q = Headline.money c q ∧
          Audit.Exit.lossNow c₁ q = Audit.Exit.lossNow c q :=
    by
    intro q
    intro _
    have h_use := hq
    have h_use_1 := move₁
    have h_use_2 := hne
    have h_lem := @release_step_rest_same
    rename_i a
    have fwd : Exit.Freed c' mkt q := done q a
    have fwd_1 : PortfolioOf c pid dex q := eachR q a
    have fwd_2 : q ≠ p := hne q a
    have fwd_3 : Exit.Holder c pid dex vault q := hq q a
    have fwd_4 : Headline.money c₁ q ≤ Headline.money c' q + Exit.lossNow c₁ q := money' q a
    have fwd_5 :
      positions c₁ q = positions c q ∧
        Headline.money c₁ q = Headline.money c q ∧
          (∀ (l : Rec.Leg),
              l ∈ positions c q →
                ∀ (side : UInt8),
                  index (marketAt c₁ l.market) side = index (marketAt c l.market) side) ∧
            Exit.lossNow c₁ q = Exit.lossNow c q :=
      release_step_rest_same fwd_3 move₁ fwd_2
    simp_all only [ne_eq, not_false_eq_true, implies_true, and_self]
  have hkept_map : rest.map (Audit.Exit.gainKept c₁ mkt) = rest.map (Audit.Exit.gainKept c mkt) :=
    by
    have h_use := hrest_same
    have h_lem := @List.map_congr_left.{0, 0}
    simp_all only [ne_eq, Exit.gainKept, List.mem_filter, decide_eq_true_eq, and_imp, and_self,
      implies_true, List.map_inj_left]
  have hnow_map :
    NoGainCut c mkt (p :: rest) →
      rest.map (Audit.Exit.gainNow c₁ mkt) = rest.map (Audit.Exit.gainNow c mkt) :=
    by
    intro _
    have h_use := hcut
    have h_lem := @List.map_congr_left.{0, 0}
    rename_i a
    have fwd :
      NoGainCut c₁ mkt rest ∧
        ∀ (q : Pubkey), q ∈ rest → Exit.gainNow c₁ mkt q = Exit.gainNow c mkt q :=
      hcut a
    simp_all only [ne_eq, forall_const, implies_true, and_self, imp_self, List.map_inj_left,
      List.map_congr_left]
  have hstep_path : ∀ m c₃, Unsigned pid c' m c₃ → Unsigned pid c (n + n' + m) c₃ :=
    by
    intro m
    intro c₃
    intro _
    have h_use := path
    have h_use_1 := path'
    have h_lem := @Nat.add_assoc
    rename_i a
    have fwd : Unsigned pid c₁ (n' + m) c₃ := path' m c₃ a
    have fwd_1 : Unsigned pid c (n + (n' + m)) c₃ := path (n' + m) c₃ fwd
    simp_all only [ne_eq, implies_true, List.map_inj_left]
  have hfreed_p : Exit.Freed c' mkt p := by
    intro l
    intro _
    intro _
    have h_use := freed
    have h_use_1 := untouched p apart ((move₁.portfolio p).mpr isP)
    rename_i a a_1
    subst a_1
    simp_all only [ne_eq, positions, decide_not, not_false_eq_true, List.mem_filter, List.mem_map,
      List.mem_range, Bool.not_eq_eq_eq_not, Bool.not_true, decide_eq_false_iff_not, Exit.Freed,
      and_imp, forall_exists_index, forall_apply_eq_imp_iff₂, List.map_inj_left, implies_true,
      and_self]
    obtain ⟨left, right⟩ := a
    obtain ⟨w, h⟩ := left
    obtain ⟨left, right_1⟩ := h
    subst right_1
    simp_all only [not_false_eq_true, and_self]
  have hfreed_all : ∀ q ∈ p :: rest, Exit.Freed c' mkt q :=
    by
    intro q
    intro _
    have h_use := hfreed_p
    have h_use_1 := done
    simp_all only [ne_eq, implies_true, List.map_inj_left, List.mem_cons]
    (grind [])
  have huntouched_all :
    ∀ q, q ∉ p :: rest → PortfolioOf c pid dex q → c'.acctOrEmpty q = c.acctOrEmpty q :=
    by
    intro q
    intro _
    intro _
    have h_use := untouched
    have h_use_1 := move₁.others
    have h_use_2 := move₁.portfolio
    simp_all only [ne_eq, List.mem_cons, or_true, implies_true, not_false_eq_true,
      List.map_inj_left, or_false, forall_eq_or_imp, not_or]
  have hmoney_p : Headline.money c p ≤ Headline.money c' p + Audit.Exit.lossNow c p :=
    by
    have h_use := headMoney
    have h_use_1 := paid.money
    simp_all only [ne_eq, List.mem_cons, or_true, implies_true, List.map_inj_left, or_false,
      forall_eq_or_imp, not_or, not_false_eq_true, and_imp]
  have hmoney_all :
    ∀ q ∈ p :: rest, Headline.money c q ≤ Headline.money c' q + Audit.Exit.lossNow c q :=
    by
    intro q
    intro _
    have h_use := hmoney_p
    have h_use_1 := money'
    have h_use_2 := hrest_same
    by_cases h_case_87 : q = p
    · subst h_case_87
      simp_all only [ne_eq, List.mem_cons, or_true, implies_true, and_self, List.map_inj_left,
        forall_eq_or_imp, not_or, not_false_eq_true, and_imp, or_false]
    · rename_i a
      have fwd : Exit.Freed c' mkt q := hfreed_all q a
      simp_all only [ne_eq, List.mem_cons, or_true, implies_true, and_self, List.map_inj_left,
        or_false, forall_eq_or_imp, not_or, not_false_eq_true, and_imp, false_or]
  have hgain_p :
    NoGainCut c mkt (p :: rest) → Audit.Exit.gainKept c' mkt p = Audit.Exit.gainNow c mkt p :=
    by
    intro _
    have h_use := headGain
    have h_use_1 := paid.gain
    rename_i a
    have fwd :
      NoGainCut c₁ mkt rest ∧
        ∀ (q : Pubkey), q ∈ rest → Exit.gainNow c₁ mkt q = Exit.gainNow c mkt q :=
      hcut a
    have fwd_1 : List.map (Exit.gainNow c₁ mkt) rest = List.map (Exit.gainNow c mkt) rest :=
      hnow_map a
    simp_all only [ne_eq, List.mem_cons, or_true, implies_true, forall_const, and_self, imp_self,
      List.map_inj_left, or_false, forall_eq_or_imp, not_or, not_false_eq_true, and_imp, true_and]
  have hgains_all :
    NoGainCut c mkt (p :: rest) →
      ∀ q ∈ p :: rest, Audit.Exit.gainKept c' mkt q = Audit.Exit.gainNow c mkt q :=
    by
    intro _
    intro q
    intro _
    have h_use := hgain_p
    have h_use_1 := gains'
    have h_use_2 := hcut
    by_cases h_case_92 : q = p
    · subst h_case_92
      simp_all only [ne_eq, List.mem_cons, or_true, implies_true, imp_self, forall_const,
        List.map_inj_left, and_self, forall_eq_or_imp, not_or, not_false_eq_true, and_imp, true_and,
        or_false]
    · rename_i a a_1
      have fwd :
        NoGainCut c₁ mkt rest ∧
          ∀ (q : Pubkey), q ∈ rest → Exit.gainNow c₁ mkt q = Exit.gainNow c mkt q :=
        hcut a
      have fwd_1 : Exit.Freed c' mkt q := hfreed_all q a_1
      have fwd_2 : Exit.gainKept c' mkt p = Exit.gainNow c mkt p := hgain_p a
      have fwd_3 : Headline.money c q ≤ Headline.money c' q + Exit.lossNow c q := hmoney_all q a_1
      have fwd_4 : List.map (Exit.gainNow c₁ mkt) rest = List.map (Exit.gainNow c mkt) rest :=
        hnow_map a
      simp_all only [ne_eq, List.mem_cons, or_true, implies_true, imp_self, forall_const, and_self,
        List.map_inj_left, or_false, forall_eq_or_imp, not_or, not_false_eq_true, and_imp, true_and,
        false_or]
  have hsum1 :
    ((p :: rest).map (Audit.Exit.gainKept c mkt)).sum =
      Audit.Exit.gainKept c mkt p + (rest.map (Audit.Exit.gainKept c mkt)).sum :=
    by
    have h_lem := @List.map_cons.{0, 0}
    have h_lem_1 := @List.sum_cons.{0}
    simp_all only [ne_eq, List.mem_cons, or_true, implies_true, List.map_inj_left, or_false,
      forall_eq_or_imp, not_or, not_false_eq_true, and_imp, true_and, and_self, List.map_cons,
      List.sum_cons, Nat.add_left_cancel_iff]
  have hsum2 :
    ((p :: rest).map (Audit.Exit.gainNow c mkt)).sum =
      Audit.Exit.gainNow c mkt p + (rest.map (Audit.Exit.gainNow c mkt)).sum :=
    by
    have h_lem := @List.map_cons.{0, 0}
    have h_lem_1 := @List.sum_cons.{0}
    simp_all only [ne_eq, List.mem_cons, or_true, implies_true, List.map_inj_left, or_false,
      forall_eq_or_imp, not_or, not_false_eq_true, and_imp, true_and, and_self,
      Nat.add_left_cancel_iff, List.map_cons, List.sum_cons]
  have hoved_all :
    NoGainCut c mkt (p :: rest) →
      (marketAt c' mkt).totalPosPnl.toNat + ((p :: rest).map (Audit.Exit.gainKept c mkt)).sum =
        (marketAt c mkt).totalPosPnl.toNat + ((p :: rest).map (Audit.Exit.gainNow c mkt)).sum :=
    by
    intro _
    have h_use := owed'
    have h_use_1 := hcut
    have h_use_2 := hkept_map
    have h_use_3 := hnow_map
    have h_use_4 := paid.owed
    have h_use_5 := paid.gain
    have h_use_6 := hsum1
    have h_use_7 := hsum2
    rename_i a
    have fwd :
      NoGainCut c₁ mkt rest ∧
        ∀ (q : Pubkey), q ∈ rest → Exit.gainNow c₁ mkt q = Exit.gainNow c mkt q :=
      hcut a
    have fwd_1 : Exit.gainKept c' mkt p = Exit.gainNow c mkt p := hgain_p a
    have fwd_2 : List.map (Exit.gainNow c₁ mkt) rest = List.map (Exit.gainNow c mkt) rest :=
      hnow_map a
    simp_all only [ne_eq, List.mem_cons, or_true, implies_true, imp_self, forall_const, and_self,
      or_false, forall_eq_or_imp, not_or, not_false_eq_true, and_imp, true_and, List.map_cons,
      List.sum_cons, Nat.add_left_cancel_iff, List.map_inj_left]
    obtain ⟨left, right⟩ := hfreed_all
    obtain ⟨left_1, right_1⟩ := fwd
    (omega)
  have h_use := hn
  have h_use_1 := hn'
  have h_use_2 := hstep_path
  have h_use_3 := ready'
  have h_use_4 := is'
  have h_use_5 := winding'
  have h_use_6 := hfreed_all
  have h_use_7 := huntouched_all
  have h_use_8 := hmoney_all
  have h_use_9 := hgains_all
  have h_use_10 := paid.pool
  have h_use_11 := pool'
  have h_use_12 := hoved_all
  have h_use_13 := hway
  simp_all only [ne_eq, List.mem_cons, or_true, implies_true, List.map_inj_left, or_false, not_or,
    not_false_eq_true, or_self, List.map_cons, List.sum_cons, Nat.add_left_cancel_iff,
    forall_eq_or_imp, and_imp, true_and, and_self, List.length_cons, and_true]
  obtain ⟨left, right⟩ := h_use_6
  (omega)

private theorem release_ih_step {pid dex vault mkt p : Pubkey} {rest : List Pubkey}
    {c c₁ : Chain} (h : Exit.Holder c pid dex vault p)
    (is : MarketOf c pid dex mkt) (winding : (marketAt c mkt).status = STATUS_WINDDOWN)
    (apart : p ∉ rest) (onceR : rest.Nodup)
    (eachR : ∀ q ∈ rest, PortfolioOf c pid dex q ∧ Exit.Settles c q)
    (ready₁ : Exit.Ready c₁ pid dex vault) (move₁ : Exit.Move c c₁ pid dex p)
    (ih : ∀ {c₁ : Chain},
      rest.Nodup → Exit.Ready c₁ pid dex vault → DexOf c₁ pid dex →
      (c₁.acctOrEmpty dex).lamports ≠ 0 → Exit.Numbers c₁ pid dex →
      MarketOf c₁ pid dex mkt → (marketAt c₁ mkt).status = STATUS_WINDDOWN →
      (∀ q ∈ rest, PortfolioOf c₁ pid dex q ∧ Exit.Settles c₁ q) →
      ∃ n' c', n' ≤ 2 * rest.length ∧
        (∀ m c'', Unsigned pid c' m c'' → Unsigned pid c₁ (n' + m) c'') ∧
        Exit.Ready c' pid dex vault ∧ MarketOf c' pid dex mkt ∧
        (marketAt c' mkt).status = STATUS_WINDDOWN ∧
        (∀ q ∈ rest, Exit.Freed c' mkt q) ∧
        (∀ q, q ∉ rest → PortfolioOf c₁ pid dex q → c'.acctOrEmpty q = c₁.acctOrEmpty q) ∧
        (∀ q ∈ rest, Headline.money c₁ q ≤ Headline.money c' q + Audit.Exit.lossNow c₁ q) ∧
        (NoGainCut c₁ mkt rest →
          ∀ q ∈ rest, Audit.Exit.gainKept c' mkt q = Audit.Exit.gainNow c₁ mkt q) ∧
        (marketAt c₁ mkt).realizedPool.toNat ≤ (marketAt c' mkt).realizedPool.toNat ∧
        (NoGainCut c₁ mkt rest →
          (marketAt c' mkt).totalPosPnl.toNat + (rest.map (Audit.Exit.gainKept c₁ mkt)).sum =
            (marketAt c₁ mkt).totalPosPnl.toNat + (rest.map (Audit.Exit.gainNow c₁ mkt)).sum) ∧
        WayInv c₁ c' pid dex) :
    ∃ n' c', n' ≤ 2 * rest.length ∧
      (∀ m c'', Unsigned pid c' m c'' → Unsigned pid c₁ (n' + m) c'') ∧
      Exit.Ready c' pid dex vault ∧ MarketOf c' pid dex mkt ∧
      (marketAt c' mkt).status = STATUS_WINDDOWN ∧
      (∀ q ∈ rest, Exit.Freed c' mkt q) ∧
      (∀ q, q ∉ rest → PortfolioOf c₁ pid dex q → c'.acctOrEmpty q = c₁.acctOrEmpty q) ∧
      (∀ q ∈ rest, Headline.money c₁ q ≤ Headline.money c' q + Audit.Exit.lossNow c₁ q) ∧
      (NoGainCut c₁ mkt rest →
        ∀ q ∈ rest, Audit.Exit.gainKept c' mkt q = Audit.Exit.gainNow c₁ mkt q) ∧
      (marketAt c₁ mkt).realizedPool.toNat ≤ (marketAt c' mkt).realizedPool.toNat ∧
      (NoGainCut c₁ mkt rest →
        (marketAt c' mkt).totalPosPnl.toNat + (rest.map (Audit.Exit.gainKept c₁ mkt)).sum =
          (marketAt c₁ mkt).totalPosPnl.toNat + (rest.map (Audit.Exit.gainNow c₁ mkt)).sum) ∧
      WayInv c₁ c' pid dex := by
  have h₁ : Exit.Holder c₁ pid dex vault p :=
    by
    have h_use := h.move ready₁ move₁ h.is
    simp_all only [ne_eq, Exit.Numbers, exists_and_left, forall_const]
  have his₁ : MarketOf c₁ pid dex mkt :=
    by
    have h_use := move₁.market mkt is
    simp_all only [ne_eq, Exit.Numbers, exists_and_left, forall_const]
  have hw₁ : (marketAt c₁ mkt).status = STATUS_WINDDOWN :=
    by
    have h_use := (move₁.market mkt is).2
    have h_use_1 := winding
    simp_all only [ne_eq, Exit.Numbers, exists_and_left, forall_const, Exit.Calm, or_self]
  have hne : ∀ q ∈ rest, q ≠ p := by
    intro q
    intro _
    have h_use := apart
    rename_i a
    have fwd : PortfolioOf c pid dex q ∧ Exit.Settles c q := eachR q a
    simp_all only [not_false_eq_true, ne_eq, Exit.Numbers, exists_and_left, forall_const, and_self]
    have fwd : PortfolioOf c pid dex q ∧ Exit.Settles c q := eachR q a
    simp_all only [and_self]
    apply Not.intro
    intro a_1
    subst a_1
    simp_all only
  have hq : ∀ q ∈ rest, Exit.Holder c pid dex vault q :=
    by
    intro q
    intro _
    have h_use := h.ready
    have h_use_1 := eachR
    have h_use_2 := h.there
    have h_use_3 := h.lives
    have h_use_4 := h.numbered
    have h_lem := @Exit.Holder.mk
    rename_i a
    have fwd : PortfolioOf c pid dex q ∧ Exit.Settles c q := eachR q a
    have fwd_1 : q ≠ p := hne q a
    have fwd_2 : (marketAt c mkt).marketId ≠ 0 := h_use_4 mkt is
    simp_all only [and_self, implies_true, ne_eq, Exit.Numbers, exists_and_left, forall_const,
      not_false_eq_true]
  have heach₁ : ∀ q ∈ rest, PortfolioOf c₁ pid dex q ∧ Exit.Settles c₁ q :=
    by
    intro q
    intro _
    have h_use := move₁.portfolio
    have h_use_1 := hq
    have h_use_2 := hne
    have h_use_3 := eachR
    have h_lem := @Exit.Move.keeps
    rename_i a
    have fwd : PortfolioOf c pid dex q ∧ Exit.Settles c q := eachR q a
    have fwd_1 : q ≠ p := hne q a
    have fwd_2 : Exit.Holder c pid dex vault q := hq q a
    have fwd_3 : positions c₁ q = positions c q ∧ (Exit.Settles c q → Exit.Settles c₁ q) :=
      Exit.Move.keeps fwd_2 move₁ fwd_1
    simp_all only [and_self, implies_true, ne_eq, Exit.Numbers, exists_and_left, forall_const,
      not_false_eq_true]
  have h_use := ih onceR ready₁ h₁.there h₁.lives h₁.numbered his₁ hw₁ heach₁
  simp_all only [ne_eq, Exit.Numbers, exists_and_left, forall_const]

private theorem release_pack {pid dex vault mkt : Pubkey} {todo : List Pubkey} {c : Chain}
    {m' : Nat} {c'' : Chain}
    (h : m' ≤ 2 * todo.length ∧
      (∀ m c₃, Unsigned pid c'' m c₃ → Unsigned pid c (m' + m) c₃) ∧
      Exit.Ready c'' pid dex vault ∧ MarketOf c'' pid dex mkt ∧
      (marketAt c'' mkt).status = STATUS_WINDDOWN ∧
      (∀ q ∈ todo, Exit.Freed c'' mkt q) ∧
      (∀ q, q ∉ todo → PortfolioOf c pid dex q → c''.acctOrEmpty q = c.acctOrEmpty q) ∧
      (∀ q ∈ todo, Headline.money c q ≤ Headline.money c'' q + Audit.Exit.lossNow c q) ∧
      (NoGainCut c mkt todo →
        ∀ q ∈ todo, Audit.Exit.gainKept c'' mkt q = Audit.Exit.gainNow c mkt q) ∧
      (marketAt c mkt).realizedPool.toNat ≤ (marketAt c'' mkt).realizedPool.toNat ∧
      (NoGainCut c mkt todo →
        (marketAt c'' mkt).totalPosPnl.toNat + (todo.map (Audit.Exit.gainKept c mkt)).sum =
          (marketAt c mkt).totalPosPnl.toNat + (todo.map (Audit.Exit.gainNow c mkt)).sum) ∧
      WayInv c c'' pid dex) :
    ∃ n c', n ≤ 2 * todo.length ∧
      (∀ m c₃, Unsigned pid c' m c₃ → Unsigned pid c (n + m) c₃) ∧
      Exit.Ready c' pid dex vault ∧ MarketOf c' pid dex mkt ∧
      (marketAt c' mkt).status = STATUS_WINDDOWN ∧
      (∀ q ∈ todo, Exit.Freed c' mkt q) ∧
      (∀ q, q ∉ todo → PortfolioOf c pid dex q → c'.acctOrEmpty q = c.acctOrEmpty q) ∧
      (∀ q ∈ todo, Headline.money c q ≤ Headline.money c' q + Audit.Exit.lossNow c q) ∧
      (NoGainCut c mkt todo →
        ∀ q ∈ todo, Audit.Exit.gainKept c' mkt q = Audit.Exit.gainNow c mkt q) ∧
      (marketAt c mkt).realizedPool.toNat ≤ (marketAt c' mkt).realizedPool.toNat ∧
      (NoGainCut c mkt todo →
        (marketAt c' mkt).totalPosPnl.toNat + (todo.map (Audit.Exit.gainKept c mkt)).sum =
          (marketAt c mkt).totalPosPnl.toNat + (todo.map (Audit.Exit.gainNow c mkt)).sum) ∧
      WayInv c c' pid dex := by
  have h_use := h.1
  have h_use_1 : ∀ (x_0 : Chain → Prop), x_0 c'' → Exists x_0 :=
    fun (x_0 : Chain → Prop) (x_1 : x_0 c'') => Exists.intro c'' x_1
  simp_all only [true_and, exists_and_left]
  obtain ⟨left, right⟩ := h
  obtain ⟨left_1, right⟩ := right
  obtain ⟨left_2, right⟩ := right
  obtain ⟨left_3, right⟩ := right
  obtain ⟨left_4, right⟩ := right
  obtain ⟨left_5, right⟩ := right
  obtain ⟨left_6, right⟩ := right
  obtain ⟨left_7, right⟩ := right
  obtain ⟨left_8, right⟩ := right
  obtain ⟨left_9, right⟩ := right
  (refine ⟨m', ?_⟩)
  simp_all only [implies_true, not_false_eq_true, Nat.add_left_cancel_iff, and_self]

private theorem release_cons_from_two_pack {pid dex vault mkt p : Pubkey} (rest : List Pubkey)
    {c c₁ c' : Chain} {n n' : Nat}
    (ready : Exit.Ready c pid dex vault) (there : DexOf c pid dex)
    (lives : (c.acctOrEmpty dex).lamports ≠ 0) (numbers : Exit.Numbers c pid dex)
    (is : MarketOf c pid dex mkt) (isP : PortfolioOf c pid dex p)
    (apart : p ∉ rest) (eachR : ∀ q ∈ rest, PortfolioOf c pid dex q)
    (hn : n ≤ 2) (path : ∀ m c'', Unsigned pid c₁ m c'' → Unsigned pid c (n + m) c'')
    (ready₁ : Exit.Ready c₁ pid dex vault) (move₁ : Exit.Move c c₁ pid dex p)
    (freed : Exit.Freed c₁ mkt p) (paid : Exit.Paid c c₁ mkt p) (way₁ : WayInv c c₁ pid dex)
    (is₁ : MarketOf c₁ pid dex mkt)
    (hn' : n' ≤ 2 * rest.length) (path' : ∀ m c'', Unsigned pid c' m c'' → Unsigned pid c₁ (n' + m) c'')
    (ready' : Exit.Ready c' pid dex vault) (is' : MarketOf c' pid dex mkt)
    (winding' : (marketAt c' mkt).status = STATUS_WINDDOWN)
    (done : ∀ q ∈ rest, Exit.Freed c' mkt q)
    (untouched : ∀ q, q ∉ rest → PortfolioOf c₁ pid dex q → c'.acctOrEmpty q = c₁.acctOrEmpty q)
    (money' : ∀ q ∈ rest, Headline.money c₁ q ≤ Headline.money c' q + Audit.Exit.lossNow c₁ q)
    (gains' : NoGainCut c₁ mkt rest →
      ∀ q ∈ rest, Audit.Exit.gainKept c' mkt q = Audit.Exit.gainNow c₁ mkt q)
    (pool' : (marketAt c₁ mkt).realizedPool.toNat ≤ (marketAt c' mkt).realizedPool.toNat)
    (owed' : NoGainCut c₁ mkt rest →
      (marketAt c' mkt).totalPosPnl.toNat + (rest.map (Audit.Exit.gainKept c₁ mkt)).sum =
        (marketAt c₁ mkt).totalPosPnl.toNat + (rest.map (Audit.Exit.gainNow c₁ mkt)).sum)
    (way' : WayInv c₁ c' pid dex) :
    ∃ m' c'', m' ≤ 2 * (p :: rest).length ∧
      (∀ m c₃, Unsigned pid c'' m c₃ → Unsigned pid c (m' + m) c₃) ∧
      Exit.Ready c'' pid dex vault ∧ MarketOf c'' pid dex mkt ∧
      (marketAt c'' mkt).status = STATUS_WINDDOWN ∧
      (∀ q ∈ p :: rest, Exit.Freed c'' mkt q) ∧
      (∀ q, q ∉ p :: rest → PortfolioOf c pid dex q → c''.acctOrEmpty q = c.acctOrEmpty q) ∧
      (∀ q ∈ p :: rest, Headline.money c q ≤ Headline.money c'' q + Audit.Exit.lossNow c q) ∧
      (NoGainCut c mkt (p :: rest) →
        ∀ q ∈ p :: rest, Audit.Exit.gainKept c'' mkt q = Audit.Exit.gainNow c mkt q) ∧
      (marketAt c mkt).realizedPool.toNat ≤ (marketAt c'' mkt).realizedPool.toNat ∧
      (NoGainCut c mkt (p :: rest) →
        (marketAt c'' mkt).totalPosPnl.toNat + ((p :: rest).map (Audit.Exit.gainKept c mkt)).sum =
          (marketAt c mkt).totalPosPnl.toNat + ((p :: rest).map (Audit.Exit.gainNow c mkt)).sum) ∧
      WayInv c c'' pid dex := by
  have h_use :=
    release_pack
      (release_cons_step ready there lives numbers is isP apart eachR hn path ready₁ move₁ freed
        paid way₁ is₁ hn' path' ready' is' winding' done untouched money' gains' pool' owed' way')
  simp_all only [ne_eq, List.length_cons, List.mem_cons, forall_eq_or_imp, not_or, and_imp,
    List.map_cons, List.sum_cons, exists_and_left]

private theorem release_cons_from_two_c {pid dex vault mkt p : Pubkey} (rest : List Pubkey)
    {c c₁ : Chain} {n n' : Nat}
    (ready : Exit.Ready c pid dex vault) (there : DexOf c pid dex)
    (lives : (c.acctOrEmpty dex).lamports ≠ 0) (numbers : Exit.Numbers c pid dex)
    (is : MarketOf c pid dex mkt) (isP : PortfolioOf c pid dex p)
    (apart : p ∉ rest) (eachR : ∀ q ∈ rest, PortfolioOf c pid dex q)
    (hn : n ≤ 2) (path : ∀ m c'', Unsigned pid c₁ m c'' → Unsigned pid c (n + m) c'')
    (ready₁ : Exit.Ready c₁ pid dex vault) (move₁ : Exit.Move c c₁ pid dex p)
    (freed : Exit.Freed c₁ mkt p) (paid : Exit.Paid c c₁ mkt p) (way₁ : WayInv c c₁ pid dex)
    (is₁ : MarketOf c₁ pid dex mkt) (hn' : n' ≤ 2 * rest.length)
    (hih : ∃ c',
      (∀ m c'', Unsigned pid c' m c'' → Unsigned pid c₁ (n' + m) c'') ∧
      Exit.Ready c' pid dex vault ∧ MarketOf c' pid dex mkt ∧
      (marketAt c' mkt).status = STATUS_WINDDOWN ∧
      (∀ q ∈ rest, Exit.Freed c' mkt q) ∧
      (∀ q, q ∉ rest → PortfolioOf c₁ pid dex q → c'.acctOrEmpty q = c₁.acctOrEmpty q) ∧
      (∀ q ∈ rest, Headline.money c₁ q ≤ Headline.money c' q + Audit.Exit.lossNow c₁ q) ∧
      (NoGainCut c₁ mkt rest →
        ∀ q ∈ rest, Audit.Exit.gainKept c' mkt q = Audit.Exit.gainNow c₁ mkt q) ∧
      (marketAt c₁ mkt).realizedPool.toNat ≤ (marketAt c' mkt).realizedPool.toNat ∧
      (NoGainCut c₁ mkt rest →
        (marketAt c' mkt).totalPosPnl.toNat + (rest.map (Audit.Exit.gainKept c₁ mkt)).sum =
          (marketAt c₁ mkt).totalPosPnl.toNat + (rest.map (Audit.Exit.gainNow c₁ mkt)).sum) ∧
      WayInv c₁ c' pid dex) :
    ∃ m' c'', m' ≤ 2 * (p :: rest).length ∧
      (∀ m c₃, Unsigned pid c'' m c₃ → Unsigned pid c (m' + m) c₃) ∧
      Exit.Ready c'' pid dex vault ∧ MarketOf c'' pid dex mkt ∧
      (marketAt c'' mkt).status = STATUS_WINDDOWN ∧
      (∀ q ∈ p :: rest, Exit.Freed c'' mkt q) ∧
      (∀ q, q ∉ p :: rest → PortfolioOf c pid dex q → c''.acctOrEmpty q = c.acctOrEmpty q) ∧
      (∀ q ∈ p :: rest, Headline.money c q ≤ Headline.money c'' q + Audit.Exit.lossNow c q) ∧
      (NoGainCut c mkt (p :: rest) →
        ∀ q ∈ p :: rest, Audit.Exit.gainKept c'' mkt q = Audit.Exit.gainNow c mkt q) ∧
      (marketAt c mkt).realizedPool.toNat ≤ (marketAt c'' mkt).realizedPool.toNat ∧
      (NoGainCut c mkt (p :: rest) →
        (marketAt c'' mkt).totalPosPnl.toNat + ((p :: rest).map (Audit.Exit.gainKept c mkt)).sum =
          (marketAt c mkt).totalPosPnl.toNat + ((p :: rest).map (Audit.Exit.gainNow c mkt)).sum) ∧
      WayInv c c'' pid dex := by
  have h_use :
    ∀ {x_0 : Chain},
      (∀ (m : Nat) (c'' : Chain), Unsigned pid x_0 m c'' → Unsigned pid c₁ (n' + m) c'') →
        Exit.Ready x_0 pid dex vault →
          MarketOf x_0 pid dex mkt →
            (marketAt x_0 mkt).status = STATUS_WINDDOWN →
              (∀ (q : Pubkey), q ∈ rest → Exit.Freed x_0 mkt q) →
                (∀ (q : Pubkey),
                    ¬q ∈ rest → PortfolioOf c₁ pid dex q → x_0.acctOrEmpty q = c₁.acctOrEmpty q) →
                  (∀ (q : Pubkey),
                      q ∈ rest → Headline.money c₁ q ≤ Headline.money x_0 q + Exit.lossNow c₁ q) →
                    (NoGainCut c₁ mkt rest →
                        ∀ (q : Pubkey),
                          q ∈ rest → Exit.gainKept x_0 mkt q = Exit.gainNow c₁ mkt q) →
                      (marketAt c₁ mkt).realizedPool.toNat ≤ (marketAt x_0 mkt).realizedPool.toNat →
                        (NoGainCut c₁ mkt rest →
                            (marketAt x_0 mkt).totalPosPnl.toNat +
                                (List.map (Exit.gainKept c₁ mkt) rest).sum =
                              (marketAt c₁ mkt).totalPosPnl.toNat +
                                (List.map (Exit.gainNow c₁ mkt) rest).sum) →
                          WayInv c₁ x_0 pid dex →
                            ∃ (m' : Nat),
                              ∃ (c'' : Chain),
                                m' ≤ 2 * (p :: rest).length ∧
                                  (∀ (m : Nat) (c₃ : Chain),
                                      Unsigned pid c'' m c₃ → Unsigned pid c (m' + m) c₃) ∧
                                    Exit.Ready c'' pid dex vault ∧
                                      MarketOf c'' pid dex mkt ∧
                                        (marketAt c'' mkt).status = STATUS_WINDDOWN ∧
                                          (∀ (q : Pubkey), q ∈ p :: rest → Exit.Freed c'' mkt q) ∧
                                            (∀ (q : Pubkey),
                                                ¬q ∈ p :: rest →
                                                  PortfolioOf c pid dex q →
                                                    c''.acctOrEmpty q = c.acctOrEmpty q) ∧
                                              (∀ (q : Pubkey),
                                                  q ∈ p :: rest →
                                                    Headline.money c q ≤
                                                      Headline.money c'' q + Exit.lossNow c q) ∧
                                                (NoGainCut c mkt (p :: rest) →
                                                    ∀ (q : Pubkey),
                                                      q ∈ p :: rest →
                                                        Exit.gainKept c'' mkt q =
                                                          Exit.gainNow c mkt q) ∧
                                                  (marketAt c mkt).realizedPool.toNat ≤
                                                      (marketAt c'' mkt).realizedPool.toNat ∧
                                                    (NoGainCut c mkt (p :: rest) →
                                                        (marketAt c'' mkt).totalPosPnl.toNat +
                                                            (List.map (Exit.gainKept c mkt)
                                                                (p :: rest)).sum =
                                                          (marketAt c mkt).totalPosPnl.toNat +
                                                            (List.map (Exit.gainNow c mkt)
                                                                (p :: rest)).sum) ∧
                                                      WayInv c c'' pid dex :=
    release_cons_from_two_pack rest ready there lives numbers is isP apart eachR hn path ready₁
      move₁ freed paid way₁ is₁ hn'
  set_option tactic.hygienic false in cases h_case_45 : hih
  subst h_case_45
  simp_all only [ne_eq, List.length_cons, List.mem_cons, forall_eq_or_imp, not_or, and_imp,
    List.map_cons, List.sum_cons, exists_and_left]
  obtain ⟨left, right⟩ := h
  obtain ⟨left_1, right⟩ := right
  obtain ⟨left_2, right⟩ := right
  obtain ⟨left_3, right⟩ := right
  obtain ⟨left_4, right⟩ := right
  obtain ⟨left_5, right⟩ := right
  obtain ⟨left_6, right⟩ := right
  obtain ⟨left_7, right⟩ := right
  obtain ⟨left_8, right⟩ := right
  obtain ⟨left_9, right⟩ := right
  apply @h_use
  intro m c'' a
  (rotate_left 10;
    (focus { exact right
      });
    rotate_right 10)
  simp_all only
  · simp_all only
  · simp_all only
  · simp_all only
  · intro q a
    have fwd : PortfolioOf c pid dex q := eachR q a
    simp_all only
  · intro q a a_1
    simp_all only [not_false_eq_true]
  · intro q a
    have fwd : PortfolioOf c pid dex q := eachR q a
    simp_all only
  · intro a q a_1
    have fwd : PortfolioOf c pid dex q := eachR q a_1
    simp_all only [forall_const]
  · simp_all only
  · intro a
    simp_all only [forall_const, Nat.add_left_cancel_iff]

private theorem release_cons_from_two_c' {pid dex vault mkt p : Pubkey} (rest : List Pubkey)
    {c c₁ : Chain} {n n' : Nat}
    (ready : Exit.Ready c pid dex vault) (there : DexOf c pid dex)
    (lives : (c.acctOrEmpty dex).lamports ≠ 0) (numbers : Exit.Numbers c pid dex)
    (is : MarketOf c pid dex mkt) (isP : PortfolioOf c pid dex p)
    (apart : p ∉ rest) (eachR : ∀ q ∈ rest, PortfolioOf c pid dex q)
    (hn : n ≤ 2) (path : ∀ m c'', Unsigned pid c₁ m c'' → Unsigned pid c (n + m) c'')
    (ready₁ : Exit.Ready c₁ pid dex vault) (move₁ : Exit.Move c c₁ pid dex p)
    (freed : Exit.Freed c₁ mkt p) (paid : Exit.Paid c c₁ mkt p) (way₁ : WayInv c c₁ pid dex)
    (is₁ : MarketOf c₁ pid dex mkt)
    (hih : ∃ c', n' ≤ 2 * rest.length ∧
      (∀ m c'', Unsigned pid c' m c'' → Unsigned pid c₁ (n' + m) c'') ∧
      Exit.Ready c' pid dex vault ∧ MarketOf c' pid dex mkt ∧
      (marketAt c' mkt).status = STATUS_WINDDOWN ∧
      (∀ q ∈ rest, Exit.Freed c' mkt q) ∧
      (∀ q, q ∉ rest → PortfolioOf c₁ pid dex q → c'.acctOrEmpty q = c₁.acctOrEmpty q) ∧
      (∀ q ∈ rest, Headline.money c₁ q ≤ Headline.money c' q + Audit.Exit.lossNow c₁ q) ∧
      (NoGainCut c₁ mkt rest →
        ∀ q ∈ rest, Audit.Exit.gainKept c' mkt q = Audit.Exit.gainNow c₁ mkt q) ∧
      (marketAt c₁ mkt).realizedPool.toNat ≤ (marketAt c' mkt).realizedPool.toNat ∧
      (NoGainCut c₁ mkt rest →
        (marketAt c' mkt).totalPosPnl.toNat + (rest.map (Audit.Exit.gainKept c₁ mkt)).sum =
          (marketAt c₁ mkt).totalPosPnl.toNat + (rest.map (Audit.Exit.gainNow c₁ mkt)).sum) ∧
      WayInv c₁ c' pid dex) :
    ∃ m' c'', m' ≤ 2 * (p :: rest).length ∧
      (∀ m c₃, Unsigned pid c'' m c₃ → Unsigned pid c (m' + m) c₃) ∧
      Exit.Ready c'' pid dex vault ∧ MarketOf c'' pid dex mkt ∧
      (marketAt c'' mkt).status = STATUS_WINDDOWN ∧
      (∀ q ∈ p :: rest, Exit.Freed c'' mkt q) ∧
      (∀ q, q ∉ p :: rest → PortfolioOf c pid dex q → c''.acctOrEmpty q = c.acctOrEmpty q) ∧
      (∀ q ∈ p :: rest, Headline.money c q ≤ Headline.money c'' q + Audit.Exit.lossNow c q) ∧
      (NoGainCut c mkt (p :: rest) →
        ∀ q ∈ p :: rest, Audit.Exit.gainKept c'' mkt q = Audit.Exit.gainNow c mkt q) ∧
      (marketAt c mkt).realizedPool.toNat ≤ (marketAt c'' mkt).realizedPool.toNat ∧
      (NoGainCut c mkt (p :: rest) →
        (marketAt c'' mkt).totalPosPnl.toNat + ((p :: rest).map (Audit.Exit.gainKept c mkt)).sum =
          (marketAt c mkt).totalPosPnl.toNat + ((p :: rest).map (Audit.Exit.gainNow c mkt)).sum) ∧
      WayInv c c'' pid dex := by
  have hn' : n' ≤ 2 * rest.length := by
    have h_use := hih
    simp_all only [ne_eq, exists_and_left]
  have hih' :
    ∃ c',
      (∀ m c'', Unsigned pid c' m c'' → Unsigned pid c₁ (n' + m) c'') ∧
        Exit.Ready c' pid dex vault ∧
          MarketOf c' pid dex mkt ∧
            (marketAt c' mkt).status = STATUS_WINDDOWN ∧
              (∀ q ∈ rest, Exit.Freed c' mkt q) ∧
                (∀ q, q ∉ rest → PortfolioOf c₁ pid dex q → c'.acctOrEmpty q = c₁.acctOrEmpty q) ∧
                  (∀ q ∈ rest,
                      Headline.money c₁ q ≤ Headline.money c' q + Audit.Exit.lossNow c₁ q) ∧
                    (NoGainCut c₁ mkt rest →
                        ∀ q ∈ rest, Audit.Exit.gainKept c' mkt q = Audit.Exit.gainNow c₁ mkt q) ∧
                      (marketAt c₁ mkt).realizedPool.toNat ≤ (marketAt c' mkt).realizedPool.toNat ∧
                        (NoGainCut c₁ mkt rest →
                            (marketAt c' mkt).totalPosPnl.toNat +
                                (rest.map (Audit.Exit.gainKept c₁ mkt)).sum =
                              (marketAt c₁ mkt).totalPosPnl.toNat +
                                (rest.map (Audit.Exit.gainNow c₁ mkt)).sum) ∧
                          WayInv c₁ c' pid dex :=
    by
    have h_use := hih
    simp_all only [ne_eq, true_and]
  have h_use :=
    release_cons_from_two_c rest ready there lives numbers is isP apart eachR hn path ready₁ move₁
      freed paid way₁ is₁ hn' hih'
  simp_all only [ne_eq, true_and, List.length_cons, List.mem_cons, forall_eq_or_imp, not_or,
    and_imp, List.map_cons, List.sum_cons, exists_and_left]

private theorem release_cons_from_two_apply {pid dex vault mkt p : Pubkey} (rest : List Pubkey)
    {c c₁ : Chain} {n : Nat}
    (ready : Exit.Ready c pid dex vault) (there : DexOf c pid dex)
    (lives : (c.acctOrEmpty dex).lamports ≠ 0) (numbers : Exit.Numbers c pid dex)
    (is : MarketOf c pid dex mkt) (isP : PortfolioOf c pid dex p)
    (apart : p ∉ rest) (eachR : ∀ q ∈ rest, PortfolioOf c pid dex q)
    (hn : n ≤ 2) (path : ∀ m c'', Unsigned pid c₁ m c'' → Unsigned pid c (n + m) c'')
    (ready₁ : Exit.Ready c₁ pid dex vault) (move₁ : Exit.Move c c₁ pid dex p)
    (freed : Exit.Freed c₁ mkt p) (paid : Exit.Paid c c₁ mkt p) (way₁ : WayInv c c₁ pid dex)
    (is₁ : MarketOf c₁ pid dex mkt)
    (hih : ∃ n' c', n' ≤ 2 * rest.length ∧
      (∀ m c'', Unsigned pid c' m c'' → Unsigned pid c₁ (n' + m) c'') ∧
      Exit.Ready c' pid dex vault ∧ MarketOf c' pid dex mkt ∧
      (marketAt c' mkt).status = STATUS_WINDDOWN ∧
      (∀ q ∈ rest, Exit.Freed c' mkt q) ∧
      (∀ q, q ∉ rest → PortfolioOf c₁ pid dex q → c'.acctOrEmpty q = c₁.acctOrEmpty q) ∧
      (∀ q ∈ rest, Headline.money c₁ q ≤ Headline.money c' q + Audit.Exit.lossNow c₁ q) ∧
      (NoGainCut c₁ mkt rest →
        ∀ q ∈ rest, Audit.Exit.gainKept c' mkt q = Audit.Exit.gainNow c₁ mkt q) ∧
      (marketAt c₁ mkt).realizedPool.toNat ≤ (marketAt c' mkt).realizedPool.toNat ∧
      (NoGainCut c₁ mkt rest →
        (marketAt c' mkt).totalPosPnl.toNat + (rest.map (Audit.Exit.gainKept c₁ mkt)).sum =
          (marketAt c₁ mkt).totalPosPnl.toNat + (rest.map (Audit.Exit.gainNow c₁ mkt)).sum) ∧
      WayInv c₁ c' pid dex) :
    ∃ m' c'', m' ≤ 2 * (p :: rest).length ∧
      (∀ m c₃, Unsigned pid c'' m c₃ → Unsigned pid c (m' + m) c₃) ∧
      Exit.Ready c'' pid dex vault ∧ MarketOf c'' pid dex mkt ∧
      (marketAt c'' mkt).status = STATUS_WINDDOWN ∧
      (∀ q ∈ p :: rest, Exit.Freed c'' mkt q) ∧
      (∀ q, q ∉ p :: rest → PortfolioOf c pid dex q → c''.acctOrEmpty q = c.acctOrEmpty q) ∧
      (∀ q ∈ p :: rest, Headline.money c q ≤ Headline.money c'' q + Audit.Exit.lossNow c q) ∧
      (NoGainCut c mkt (p :: rest) →
        ∀ q ∈ p :: rest, Audit.Exit.gainKept c'' mkt q = Audit.Exit.gainNow c mkt q) ∧
      (marketAt c mkt).realizedPool.toNat ≤ (marketAt c'' mkt).realizedPool.toNat ∧
      (NoGainCut c mkt (p :: rest) →
        (marketAt c'' mkt).totalPosPnl.toNat + ((p :: rest).map (Audit.Exit.gainKept c mkt)).sum =
          (marketAt c mkt).totalPosPnl.toNat + ((p :: rest).map (Audit.Exit.gainNow c mkt)).sum) ∧
      WayInv c c'' pid dex := by
  have h_use :
    ∀ {x_0 : Nat},
      (∃ (c' : Chain),
          x_0 ≤ 2 * rest.length ∧
            (∀ (m : Nat) (c'' : Chain), Unsigned pid c' m c'' → Unsigned pid c₁ (x_0 + m) c'') ∧
              Exit.Ready c' pid dex vault ∧
                MarketOf c' pid dex mkt ∧
                  (marketAt c' mkt).status = STATUS_WINDDOWN ∧
                    (∀ (q : Pubkey), q ∈ rest → Exit.Freed c' mkt q) ∧
                      (∀ (q : Pubkey),
                          ¬q ∈ rest →
                            PortfolioOf c₁ pid dex q → c'.acctOrEmpty q = c₁.acctOrEmpty q) ∧
                        (∀ (q : Pubkey),
                            q ∈ rest →
                              Headline.money c₁ q ≤ Headline.money c' q + Exit.lossNow c₁ q) ∧
                          (NoGainCut c₁ mkt rest →
                              ∀ (q : Pubkey),
                                q ∈ rest → Exit.gainKept c' mkt q = Exit.gainNow c₁ mkt q) ∧
                            (marketAt c₁ mkt).realizedPool.toNat ≤
                                (marketAt c' mkt).realizedPool.toNat ∧
                              (NoGainCut c₁ mkt rest →
                                  (marketAt c' mkt).totalPosPnl.toNat +
                                      (List.map (Exit.gainKept c₁ mkt) rest).sum =
                                    (marketAt c₁ mkt).totalPosPnl.toNat +
                                      (List.map (Exit.gainNow c₁ mkt) rest).sum) ∧
                                WayInv c₁ c' pid dex) →
        ∃ (m' : Nat),
          ∃ (c'' : Chain),
            m' ≤ 2 * (p :: rest).length ∧
              (∀ (m : Nat) (c₃ : Chain), Unsigned pid c'' m c₃ → Unsigned pid c (m' + m) c₃) ∧
                Exit.Ready c'' pid dex vault ∧
                  MarketOf c'' pid dex mkt ∧
                    (marketAt c'' mkt).status = STATUS_WINDDOWN ∧
                      (∀ (q : Pubkey), q ∈ p :: rest → Exit.Freed c'' mkt q) ∧
                        (∀ (q : Pubkey),
                            ¬q ∈ p :: rest →
                              PortfolioOf c pid dex q → c''.acctOrEmpty q = c.acctOrEmpty q) ∧
                          (∀ (q : Pubkey),
                              q ∈ p :: rest →
                                Headline.money c q ≤ Headline.money c'' q + Exit.lossNow c q) ∧
                            (NoGainCut c mkt (p :: rest) →
                                ∀ (q : Pubkey),
                                  q ∈ p :: rest → Exit.gainKept c'' mkt q = Exit.gainNow c mkt q) ∧
                              (marketAt c mkt).realizedPool.toNat ≤
                                  (marketAt c'' mkt).realizedPool.toNat ∧
                                (NoGainCut c mkt (p :: rest) →
                                    (marketAt c'' mkt).totalPosPnl.toNat +
                                        (List.map (Exit.gainKept c mkt) (p :: rest)).sum =
                                      (marketAt c mkt).totalPosPnl.toNat +
                                        (List.map (Exit.gainNow c mkt) (p :: rest)).sum) ∧
                                  WayInv c c'' pid dex :=
    release_cons_from_two_c' rest ready there lives numbers is isP apart eachR hn path ready₁ move₁
      freed paid way₁ is₁
  set_option tactic.hygienic false in cases h_case_25 : hih
  subst h_case_25
  have fwd :
    ∃ (m' : Nat),
      ∃ (c'' : Chain),
        m' ≤ 2 * (p :: rest).length ∧
          (∀ (m : Nat) (c₃ : Chain), Unsigned pid c'' m c₃ → Unsigned pid c (m' + m) c₃) ∧
            Exit.Ready c'' pid dex vault ∧
              MarketOf c'' pid dex mkt ∧
                (marketAt c'' mkt).status = STATUS_WINDDOWN ∧
                  (∀ (q : Pubkey), q ∈ p :: rest → Exit.Freed c'' mkt q) ∧
                    (∀ (q : Pubkey),
                        ¬q ∈ p :: rest →
                          PortfolioOf c pid dex q → c''.acctOrEmpty q = c.acctOrEmpty q) ∧
                      (∀ (q : Pubkey),
                          q ∈ p :: rest →
                            Headline.money c q ≤ Headline.money c'' q + Exit.lossNow c q) ∧
                        (NoGainCut c mkt (p :: rest) →
                            ∀ (q : Pubkey),
                              q ∈ p :: rest → Exit.gainKept c'' mkt q = Exit.gainNow c mkt q) ∧
                          (marketAt c mkt).realizedPool.toNat ≤
                              (marketAt c'' mkt).realizedPool.toNat ∧
                            (NoGainCut c mkt (p :: rest) →
                                (marketAt c'' mkt).totalPosPnl.toNat +
                                    (List.map (Exit.gainKept c mkt) (p :: rest)).sum =
                                  (marketAt c mkt).totalPosPnl.toNat +
                                    (List.map (Exit.gainNow c mkt) (p :: rest)).sum) ∧
                              WayInv c c'' pid dex :=
    h_use h
  simp_all only [ne_eq, exists_and_left, List.length_cons, List.mem_cons, forall_eq_or_imp, not_or,
    and_imp, List.map_cons, List.sum_cons, forall_exists_index]

private theorem release_cons_from_two {pid dex vault mkt p : Pubkey} (rest : List Pubkey)
    {c c₁ : Chain} {n : Nat}
    (h : Exit.Holder c pid dex vault p)
    (is : MarketOf c pid dex mkt) (winding : (marketAt c mkt).status = STATUS_WINDDOWN)
    (apart : p ∉ rest) (onceR : rest.Nodup)
    (eachR : ∀ q ∈ rest, PortfolioOf c pid dex q ∧ Exit.Settles c q)
    (hn : n ≤ 2) (path : ∀ m c'', Unsigned pid c₁ m c'' → Unsigned pid c (n + m) c'')
    (ready₁ : Exit.Ready c₁ pid dex vault) (move₁ : Exit.Move c c₁ pid dex p)
    (freed : Exit.Freed c₁ mkt p) (paid : Exit.Paid c c₁ mkt p) (way₁ : WayInv c c₁ pid dex)
    (ih : ∀ {c₁ : Chain},
      rest.Nodup → Exit.Ready c₁ pid dex vault → DexOf c₁ pid dex →
      (c₁.acctOrEmpty dex).lamports ≠ 0 → Exit.Numbers c₁ pid dex →
      MarketOf c₁ pid dex mkt → (marketAt c₁ mkt).status = STATUS_WINDDOWN →
      (∀ q ∈ rest, PortfolioOf c₁ pid dex q ∧ Exit.Settles c₁ q) →
      ∃ n' c', n' ≤ 2 * rest.length ∧
        (∀ m c'', Unsigned pid c' m c'' → Unsigned pid c₁ (n' + m) c'') ∧
        Exit.Ready c' pid dex vault ∧ MarketOf c' pid dex mkt ∧
        (marketAt c' mkt).status = STATUS_WINDDOWN ∧
        (∀ q ∈ rest, Exit.Freed c' mkt q) ∧
        (∀ q, q ∉ rest → PortfolioOf c₁ pid dex q → c'.acctOrEmpty q = c₁.acctOrEmpty q) ∧
        (∀ q ∈ rest, Headline.money c₁ q ≤ Headline.money c' q + Audit.Exit.lossNow c₁ q) ∧
        (NoGainCut c₁ mkt rest →
          ∀ q ∈ rest, Audit.Exit.gainKept c' mkt q = Audit.Exit.gainNow c₁ mkt q) ∧
        (marketAt c₁ mkt).realizedPool.toNat ≤ (marketAt c' mkt).realizedPool.toNat ∧
        (NoGainCut c₁ mkt rest →
          (marketAt c' mkt).totalPosPnl.toNat + (rest.map (Audit.Exit.gainKept c₁ mkt)).sum =
            (marketAt c₁ mkt).totalPosPnl.toNat + (rest.map (Audit.Exit.gainNow c₁ mkt)).sum) ∧
        WayInv c₁ c' pid dex) :
    ∃ m' c'', m' ≤ 2 * (p :: rest).length ∧
      (∀ m c₃, Unsigned pid c'' m c₃ → Unsigned pid c (m' + m) c₃) ∧
      Exit.Ready c'' pid dex vault ∧ MarketOf c'' pid dex mkt ∧
      (marketAt c'' mkt).status = STATUS_WINDDOWN ∧
      (∀ q ∈ p :: rest, Exit.Freed c'' mkt q) ∧
      (∀ q, q ∉ p :: rest → PortfolioOf c pid dex q → c''.acctOrEmpty q = c.acctOrEmpty q) ∧
      (∀ q ∈ p :: rest, Headline.money c q ≤ Headline.money c'' q + Audit.Exit.lossNow c q) ∧
      (NoGainCut c mkt (p :: rest) →
        ∀ q ∈ p :: rest, Audit.Exit.gainKept c'' mkt q = Audit.Exit.gainNow c mkt q) ∧
      (marketAt c mkt).realizedPool.toNat ≤ (marketAt c'' mkt).realizedPool.toNat ∧
      (NoGainCut c mkt (p :: rest) →
        (marketAt c'' mkt).totalPosPnl.toNat + ((p :: rest).map (Audit.Exit.gainKept c mkt)).sum =
          (marketAt c mkt).totalPosPnl.toNat + ((p :: rest).map (Audit.Exit.gainNow c mkt)).sum) ∧
      WayInv c c'' pid dex := by
  have his₁ : MarketOf c₁ pid dex mkt :=
    by
    have h_use := move₁.market mkt is
    simp_all only [ne_eq, Exit.Numbers, exists_and_left, forall_const]
  have h_use :=
    release_cons_from_two_apply rest h.ready h.there h.lives h.numbered is h.is apart
      (fun q hqm => (eachR q hqm).1) hn path ready₁ move₁ freed paid way₁ his₁
      (release_ih_step h is winding apart onceR eachR ready₁ move₁ ih)
  simp_all only [ne_eq, Exit.Numbers, exists_and_left, forall_const, List.length_cons,
    List.mem_cons, forall_eq_or_imp, not_or, and_imp, List.map_cons, List.sum_cons]

private theorem release_cons_wrap (keeps : Exit.KeepsCounts) {pid dex vault mkt : Pubkey}
    (p : Pubkey) (rest : List Pubkey) {c : Chain}
    (once : (p :: rest).Nodup) (ready : Exit.Ready c pid dex vault) (there : DexOf c pid dex)
    (lives : (c.acctOrEmpty dex).lamports ≠ 0) (numbers : Exit.Numbers c pid dex)
    (is : MarketOf c pid dex mkt) (winding : (marketAt c mkt).status = STATUS_WINDDOWN)
    (each : ∀ q ∈ p :: rest, PortfolioOf c pid dex q ∧ Exit.Settles c q)
    (ih : ∀ {c₁ : Chain},
      rest.Nodup → Exit.Ready c₁ pid dex vault → DexOf c₁ pid dex →
      (c₁.acctOrEmpty dex).lamports ≠ 0 → Exit.Numbers c₁ pid dex →
      MarketOf c₁ pid dex mkt → (marketAt c₁ mkt).status = STATUS_WINDDOWN →
      (∀ q ∈ rest, PortfolioOf c₁ pid dex q ∧ Exit.Settles c₁ q) →
      ∃ n' c', n' ≤ 2 * rest.length ∧
        (∀ m c'', Unsigned pid c' m c'' → Unsigned pid c₁ (n' + m) c'') ∧
        Exit.Ready c' pid dex vault ∧ MarketOf c' pid dex mkt ∧
        (marketAt c' mkt).status = STATUS_WINDDOWN ∧
        (∀ q ∈ rest, Exit.Freed c' mkt q) ∧
        (∀ q, q ∉ rest → PortfolioOf c₁ pid dex q → c'.acctOrEmpty q = c₁.acctOrEmpty q) ∧
        (∀ q ∈ rest, Headline.money c₁ q ≤ Headline.money c' q + Audit.Exit.lossNow c₁ q) ∧
        (NoGainCut c₁ mkt rest →
          ∀ q ∈ rest, Audit.Exit.gainKept c' mkt q = Audit.Exit.gainNow c₁ mkt q) ∧
        (marketAt c₁ mkt).realizedPool.toNat ≤ (marketAt c' mkt).realizedPool.toNat ∧
        (NoGainCut c₁ mkt rest →
          (marketAt c' mkt).totalPosPnl.toNat + (rest.map (Audit.Exit.gainKept c₁ mkt)).sum =
            (marketAt c₁ mkt).totalPosPnl.toNat + (rest.map (Audit.Exit.gainNow c₁ mkt)).sum) ∧
        WayInv c₁ c' pid dex) :
    ∃ n c', n ≤ 2 * (p :: rest).length ∧
      (∀ m c'', Unsigned pid c' m c'' → Unsigned pid c (n + m) c'') ∧
      Exit.Ready c' pid dex vault ∧ MarketOf c' pid dex mkt ∧
      (marketAt c' mkt).status = STATUS_WINDDOWN ∧
      (∀ q ∈ p :: rest, Exit.Freed c' mkt q) ∧
      (∀ q, q ∉ p :: rest → PortfolioOf c pid dex q → c'.acctOrEmpty q = c.acctOrEmpty q) ∧
      (∀ q ∈ p :: rest, Headline.money c q ≤ Headline.money c' q + Audit.Exit.lossNow c q) ∧
      (NoGainCut c mkt (p :: rest) →
        ∀ q ∈ p :: rest, Audit.Exit.gainKept c' mkt q = Audit.Exit.gainNow c mkt q) ∧
      (marketAt c mkt).realizedPool.toNat ≤ (marketAt c' mkt).realizedPool.toNat ∧
      (NoGainCut c mkt (p :: rest) →
        (marketAt c' mkt).totalPosPnl.toNat + ((p :: rest).map (Audit.Exit.gainKept c mkt)).sum =
          (marketAt c mkt).totalPosPnl.toNat + ((p :: rest).map (Audit.Exit.gainNow c mkt)).sum) ∧
      WayInv c c' pid dex := by
  have hisP : PortfolioOf c pid dex p :=
    by
    have h_use := each p (List.mem_cons_self ..)
    simp_all only [List.nodup_cons, ne_eq, List.mem_cons, forall_eq_or_imp, and_self, true_and,
      exists_and_left, forall_const]
  have hholder : Exit.Holder c pid dex vault p :=
    by
    have h_use := Exit.Holder.mk ready hisP there lives numbers
    simp_all only [List.nodup_cons, ne_eq, Exit.Numbers, List.mem_cons, forall_eq_or_imp, true_and,
      exists_and_left, forall_const]
  have htwo :
    ∃ n c₁,
      n ≤ 2 ∧
        (∀ m c'', Unsigned pid c₁ m c'' → Unsigned pid c (n + m) c'') ∧
          Exit.Ready c₁ pid dex vault ∧
            Exit.Move c c₁ pid dex p ∧
              Exit.Freed c₁ mkt p ∧ Exit.Paid c c₁ mkt p ∧ WayInv c c₁ pid dex :=
    by
    have h_use := release_two_inv keeps hholder (each p (List.mem_cons_self ..)).2 is winding
    simp_all only [List.nodup_cons, ne_eq, List.mem_cons, forall_eq_or_imp, true_and,
      exists_and_left, forall_const]
  have h_use := htwo
  have h_use_1 :
    ∀ {x_0 : Nat} {x_1 : Chain},
      x_0 ≤ 2 →
        (∀ (m : Nat) (c'' : Chain), Unsigned pid x_1 m c'' → Unsigned pid c (x_0 + m) c'') →
          Exit.Ready x_1 pid dex vault →
            Exit.Move c x_1 pid dex p →
              Exit.Freed x_1 mkt p →
                Exit.Paid c x_1 mkt p →
                  WayInv c x_1 pid dex →
                    (∀ {c₁ : Chain},
                        rest.Nodup →
                          Exit.Ready c₁ pid dex vault →
                            DexOf c₁ pid dex →
                              (c₁.acctOrEmpty dex).lamports ≠ 0 →
                                Exit.Numbers c₁ pid dex →
                                  MarketOf c₁ pid dex mkt →
                                    (marketAt c₁ mkt).status = STATUS_WINDDOWN →
                                      (∀ (q : Pubkey),
                                          q ∈ rest → PortfolioOf c₁ pid dex q ∧ Exit.Settles c₁ q) →
                                        ∃ (n' : Nat),
                                          ∃ (c' : Chain),
                                            n' ≤ 2 * rest.length ∧
                                              (∀ (m : Nat) (c'' : Chain),
                                                  Unsigned pid c' m c'' →
                                                    Unsigned pid c₁ (n' + m) c'') ∧
                                                Exit.Ready c' pid dex vault ∧
                                                  MarketOf c' pid dex mkt ∧
                                                    (marketAt c' mkt).status = STATUS_WINDDOWN ∧
                                                      (∀ (q : Pubkey),
                                                          q ∈ rest → Exit.Freed c' mkt q) ∧
                                                        (∀ (q : Pubkey),
                                                            ¬q ∈ rest →
                                                              PortfolioOf c₁ pid dex q →
                                                                c'.acctOrEmpty q =
                                                                  c₁.acctOrEmpty q) ∧
                                                          (∀ (q : Pubkey),
                                                              q ∈ rest →
                                                                Headline.money c₁ q ≤
                                                                  Headline.money c' q +
                                                                    Exit.lossNow c₁ q) ∧
                                                            (NoGainCut c₁ mkt rest →
                                                                ∀ (q : Pubkey),
                                                                  q ∈ rest →
                                                                    Exit.gainKept c' mkt q =
                                                                      Exit.gainNow c₁ mkt q) ∧
                                                              (marketAt c₁ mkt).realizedPool.toNat ≤
                                                                  (marketAt c'
                                                                        mkt).realizedPool.toNat ∧
                                                                (NoGainCut c₁ mkt rest →
                                                                    (marketAt c'
                                                                              mkt).totalPosPnl.toNat +
                                                                        (List.map
                                                                            (Exit.gainKept c₁ mkt)
                                                                            rest).sum =
                                                                      (marketAt c₁
                                                                              mkt).totalPosPnl.toNat +
                                                                        (List.map
                                                                            (Exit.gainNow c₁ mkt)
                                                                            rest).sum) ∧
                                                                  WayInv c₁ c' pid dex) →
                      ∃ (m' : Nat),
                        ∃ (c'' : Chain),
                          m' ≤ 2 * (p :: rest).length ∧
                            (∀ (m : Nat) (c₃ : Chain),
                                Unsigned pid c'' m c₃ → Unsigned pid c (m' + m) c₃) ∧
                              Exit.Ready c'' pid dex vault ∧
                                MarketOf c'' pid dex mkt ∧
                                  (marketAt c'' mkt).status = STATUS_WINDDOWN ∧
                                    (∀ (q : Pubkey), q ∈ p :: rest → Exit.Freed c'' mkt q) ∧
                                      (∀ (q : Pubkey),
                                          ¬q ∈ p :: rest →
                                            PortfolioOf c pid dex q →
                                              c''.acctOrEmpty q = c.acctOrEmpty q) ∧
                                        (∀ (q : Pubkey),
                                            q ∈ p :: rest →
                                              Headline.money c q ≤
                                                Headline.money c'' q + Exit.lossNow c q) ∧
                                          (NoGainCut c mkt (p :: rest) →
                                              ∀ (q : Pubkey),
                                                q ∈ p :: rest →
                                                  Exit.gainKept c'' mkt q = Exit.gainNow c mkt q) ∧
                                            (marketAt c mkt).realizedPool.toNat ≤
                                                (marketAt c'' mkt).realizedPool.toNat ∧
                                              (NoGainCut c mkt (p :: rest) →
                                                  (marketAt c'' mkt).totalPosPnl.toNat +
                                                      (List.map (Exit.gainKept c mkt)
                                                          (p :: rest)).sum =
                                                    (marketAt c mkt).totalPosPnl.toNat +
                                                      (List.map (Exit.gainNow c mkt)
                                                          (p :: rest)).sum) ∧
                                                WayInv c c'' pid dex :=
    release_cons_from_two rest hholder is winding (List.nodup_cons.mp once).1
      (List.nodup_cons.mp once).2 (fun q hq => each q (List.mem_cons_of_mem _ hq))
  simp_all only [List.nodup_cons, ne_eq, List.mem_cons, forall_eq_or_imp, true_and, exists_and_left,
    forall_const, not_false_eq_true, and_self, implies_true, imp_self, List.length_cons, not_or,
    and_imp, List.map_cons, List.sum_cons]
  obtain ⟨left, right⟩ := once
  obtain ⟨left_1, right_1⟩ := each
  obtain ⟨w, h⟩ := htwo
  obtain ⟨left_2, right_2⟩ := h
  obtain ⟨w_1, h⟩ := right_2
  obtain ⟨left_3, right_2⟩ := h
  obtain ⟨left_4, right_2⟩ := right_2
  obtain ⟨left_5, right_2⟩ := right_2
  obtain ⟨left_6, right_2⟩ := right_2
  obtain ⟨left_7, right_2⟩ := right_2
  apply @h_use_1
  (rotate_left 4;
    (focus { exact left_6
      });
    rotate_right 4)
  (rotate_left 1; (focus intro m c'' a); rotate_right 1)
  (rotate_left 1; (focus apply left_3); rotate_right 1)
  · simp_all only
  simp_all only
  · simp_all only
  · simp_all only
  · simp_all only
  · simp_all only

private def ReleaseInv (pid dex vault mkt : Pubkey) (todo : List Pubkey) (c : Chain) : Prop :=
  ∃ n c', n ≤ 2 * todo.length ∧
    (∀ m c'', Unsigned pid c' m c'' → Unsigned pid c (n + m) c'') ∧
    Exit.Ready c' pid dex vault ∧ MarketOf c' pid dex mkt ∧
    (marketAt c' mkt).status = STATUS_WINDDOWN ∧
    (∀ p ∈ todo, Exit.Freed c' mkt p) ∧
    (∀ q, q ∉ todo → PortfolioOf c pid dex q → c'.acctOrEmpty q = c.acctOrEmpty q) ∧
    (∀ p ∈ todo, Headline.money c p ≤ Headline.money c' p + Audit.Exit.lossNow c p) ∧
    (NoGainCut c mkt todo →
      ∀ p ∈ todo, Audit.Exit.gainKept c' mkt p = Audit.Exit.gainNow c mkt p) ∧
    (marketAt c mkt).realizedPool.toNat ≤ (marketAt c' mkt).realizedPool.toNat ∧
    (NoGainCut c mkt todo →
      (marketAt c' mkt).totalPosPnl.toNat + (todo.map (Audit.Exit.gainKept c mkt)).sum =
        (marketAt c mkt).totalPosPnl.toNat + (todo.map (Audit.Exit.gainNow c mkt)).sum) ∧
    WayInv c c' pid dex

private theorem release_nil_inv {c : Chain} {pid dex vault mkt : Pubkey}
    (ready : Exit.Ready c pid dex vault) (is : MarketOf c pid dex mkt)
    (winding : (marketAt c mkt).status = STATUS_WINDDOWN) :
    ReleaseInv pid dex vault mkt [] c := by
  have h_use := release_nil ready is winding
  simp_all only [List.length_nil, Nat.mul_zero, Nat.le_zero_eq, List.not_mem_nil, false_implies,
    implies_true, not_false_eq_true, forall_const, List.map_nil, List.sum_nil, Nat.add_zero,
    true_and, exists_and_left, exists_eq_left, Nat.zero_add, ReleaseInv]

private theorem release_cons_wrap_inv (keeps : Exit.KeepsCounts) {pid dex vault mkt : Pubkey}
    (p : Pubkey) (rest : List Pubkey) {c : Chain}
    (once : (p :: rest).Nodup) (ready : Exit.Ready c pid dex vault) (there : DexOf c pid dex)
    (lives : (c.acctOrEmpty dex).lamports ≠ 0) (numbers : Exit.Numbers c pid dex)
    (is : MarketOf c pid dex mkt) (winding : (marketAt c mkt).status = STATUS_WINDDOWN)
    (each : ∀ q ∈ p :: rest, PortfolioOf c pid dex q ∧ Exit.Settles c q)
    (ih : ∀ {c₁ : Chain},
      rest.Nodup → Exit.Ready c₁ pid dex vault → DexOf c₁ pid dex →
      (c₁.acctOrEmpty dex).lamports ≠ 0 → Exit.Numbers c₁ pid dex →
      MarketOf c₁ pid dex mkt → (marketAt c₁ mkt).status = STATUS_WINDDOWN →
      (∀ q ∈ rest, PortfolioOf c₁ pid dex q ∧ Exit.Settles c₁ q) →
      ReleaseInv pid dex vault mkt rest c₁) :
    ReleaseInv pid dex vault mkt (p :: rest) c := by
  have hih :
    ∀ {c₁ : Chain},
      rest.Nodup →
        Exit.Ready c₁ pid dex vault →
          DexOf c₁ pid dex →
            (c₁.acctOrEmpty dex).lamports ≠ 0 →
              Exit.Numbers c₁ pid dex →
                MarketOf c₁ pid dex mkt →
                  (marketAt c₁ mkt).status = STATUS_WINDDOWN →
                    (∀ q ∈ rest, PortfolioOf c₁ pid dex q ∧ Exit.Settles c₁ q) →
                      ∃ n' c',
                        n' ≤ 2 * rest.length ∧
                          (∀ m c'', Unsigned pid c' m c'' → Unsigned pid c₁ (n' + m) c'') ∧
                            Exit.Ready c' pid dex vault ∧
                              MarketOf c' pid dex mkt ∧
                                (marketAt c' mkt).status = STATUS_WINDDOWN ∧
                                  (∀ q ∈ rest, Exit.Freed c' mkt q) ∧
                                    (∀ q,
                                        q ∉ rest →
                                          PortfolioOf c₁ pid dex q →
                                            c'.acctOrEmpty q = c₁.acctOrEmpty q) ∧
                                      (∀ q ∈ rest,
                                          Headline.money c₁ q ≤
                                            Headline.money c' q + Audit.Exit.lossNow c₁ q) ∧
                                        (NoGainCut c₁ mkt rest →
                                            ∀ q ∈ rest,
                                              Audit.Exit.gainKept c' mkt q =
                                                Audit.Exit.gainNow c₁ mkt q) ∧
                                          (marketAt c₁ mkt).realizedPool.toNat ≤
                                              (marketAt c' mkt).realizedPool.toNat ∧
                                            (NoGainCut c₁ mkt rest →
                                                (marketAt c' mkt).totalPosPnl.toNat +
                                                    (rest.map (Audit.Exit.gainKept c₁ mkt)).sum =
                                                  (marketAt c₁ mkt).totalPosPnl.toNat +
                                                    (rest.map (Audit.Exit.gainNow c₁ mkt)).sum) ∧
                                              WayInv c₁ c' pid dex :=
    by
    intro c₁
    intro _
    intro _
    intro _
    intro _
    intro _
    intro _
    intro _
    intro _
    have h_use :
      ∀ {x_0 : Chain},
        rest.Nodup →
          Exit.Ready x_0 pid dex vault →
            DexOf x_0 pid dex →
              (x_0.acctOrEmpty dex).lamports ≠ 0 →
                Exit.Numbers x_0 pid dex →
                  MarketOf x_0 pid dex mkt →
                    (marketAt x_0 mkt).status = STATUS_WINDDOWN →
                      (∀ (q : Pubkey), q ∈ rest → PortfolioOf x_0 pid dex q ∧ Exit.Settles x_0 q) →
                        ReleaseInv pid dex vault mkt rest x_0 :=
      ih
    rename_i a a_1 a_2 a_3 a_4 a_5 a_6 a_7
    have fwd : ReleaseInv pid dex vault mkt rest c₁ := ih a a_1 a_2 a_3 a_4 a_5 a_6 a_7
    simp_all only [List.nodup_cons, and_true, ne_eq, List.mem_cons, forall_eq_or_imp, ReleaseInv,
      exists_and_left, forall_const, not_false_eq_true, and_self, implies_true, imp_self]
  have h_use := release_cons_wrap keeps p rest once ready there lives numbers is winding each hih
  simp_all only [List.nodup_cons, ne_eq, List.mem_cons, forall_eq_or_imp, ReleaseInv,
    exists_and_left, forall_const, not_false_eq_true, and_self, implies_true, imp_self,
    List.length_cons, not_or, and_imp, List.map_cons, List.sum_cons]

private theorem release_inv_aux (keeps : Exit.KeepsCounts) {pid dex vault mkt : Pubkey} :
    ∀ (todo : List Pubkey) {c : Chain},
      todo.Nodup → Exit.Ready c pid dex vault → DexOf c pid dex →
      (c.acctOrEmpty dex).lamports ≠ 0 → Exit.Numbers c pid dex →
      MarketOf c pid dex mkt → (marketAt c mkt).status = STATUS_WINDDOWN →
      (∀ p ∈ todo, PortfolioOf c pid dex p ∧ Exit.Settles c p) →
      ReleaseInv pid dex vault mkt todo c := by
  intro todo
  intro c
  intro _
  intro _
  intro _
  intro _
  intro _
  intro _
  intro _
  intro _
  set_option tactic.hygienic false in induction todo generalizing c
  · have h_lem := @release_nil_inv
    have h_lem_1 := @release_cons_wrap_inv
    have h_lem_2 := @List.nodup_cons.{0}
    have h_lem_3 := @List.forall_mem_cons.{0}
    rename_i a_1 a_2 a_3 a_4 a_5 a_6 a_7
    have fwd : ReleaseInv pid dex vault mkt [] c := release_nil_inv a_1 a_5 a_6
    simp_all only [List.nodup_nil, ne_eq, List.not_mem_nil, false_implies, implies_true,
      List.mem_cons, forall_eq_or_imp, forall_const, and_imp, List.nodup_cons]
  · have h_lem := @release_nil_inv
    have h_lem_1 := @release_cons_wrap_inv
    have h_lem_2 := @List.nodup_cons.{0}
    have h_lem_3 := @List.forall_mem_cons.{0}
    rename_i a a_1 a_2 a_3 a_4 a_5 a_6 a_7
    have fwd : ReleaseInv pid dex vault mkt (head :: tail) c :=
      release_cons_wrap_inv keeps head tail a a_1 a_2 a_3 a_4 a_5 a_6 a_7 @tail_ih
    have fwd_1 : ReleaseInv pid dex vault mkt [] c := release_nil_inv a_1 a_5 a_6
    simp_all only [ne_eq, List.mem_cons, forall_eq_or_imp, forall_const, and_imp, List.nodup_cons,
      implies_true, not_false_eq_true, and_self]

private theorem release_inv (keeps : Exit.KeepsCounts) {pid dex vault mkt : Pubkey} :
    ∀ (todo : List Pubkey) {c : Chain},
      todo.Nodup → Exit.Ready c pid dex vault → DexOf c pid dex →
      (c.acctOrEmpty dex).lamports ≠ 0 → Exit.Numbers c pid dex →
      MarketOf c pid dex mkt → (marketAt c mkt).status = STATUS_WINDDOWN →
      (∀ p ∈ todo, PortfolioOf c pid dex p ∧ Exit.Settles c p) →
      ∃ n c', n ≤ 2 * todo.length ∧
        (∀ m c'', Unsigned pid c' m c'' → Unsigned pid c (n + m) c'') ∧
        Exit.Ready c' pid dex vault ∧ MarketOf c' pid dex mkt ∧
        (marketAt c' mkt).status = STATUS_WINDDOWN ∧
        (∀ p ∈ todo, Exit.Freed c' mkt p) ∧
        (∀ q, q ∉ todo → PortfolioOf c pid dex q → c'.acctOrEmpty q = c.acctOrEmpty q) ∧
        (∀ p ∈ todo, Headline.money c p ≤ Headline.money c' p + Audit.Exit.lossNow c p) ∧
        (NoGainCut c mkt todo →
          ∀ p ∈ todo, Audit.Exit.gainKept c' mkt p = Audit.Exit.gainNow c mkt p) ∧
        (marketAt c mkt).realizedPool.toNat ≤ (marketAt c' mkt).realizedPool.toNat ∧
        (NoGainCut c mkt todo →
          (marketAt c' mkt).totalPosPnl.toNat + (todo.map (Audit.Exit.gainKept c mkt)).sum =
            (marketAt c mkt).totalPosPnl.toNat + (todo.map (Audit.Exit.gainNow c mkt)).sum) ∧
        WayInv c c' pid dex := by
  intro todo
  intro c
  intro _
  intro _
  intro _
  intro _
  intro _
  intro _
  intro _
  intro _
  have h_lem := @release_inv_aux
  rename_i a a_1 a_2 a_3 a_4 a_5 a_6 a_7
  have fwd : ReleaseInv pid dex vault mkt todo c :=
    release_inv_aux keeps todo a a_1 a_2 a_3 a_4 a_5 a_6 a_7
  simp_all only [ne_eq, ReleaseInv, exists_and_left, forall_const, not_false_eq_true, and_self,
    implies_true]

private theorem resolve_wayInv {c : Chain} {pid dex mkt : Pubkey}
    (d : Audit.Resolve.ResolveCall) (atC : d.c = c) (atPid : d.pid = pid)
    (ok : d.ok) (is : MarketOf c pid dex mkt) (is' : MarketOf d.after pid dex mkt)
    (out : ∀ k, k ≠ mkt → d.after.acctOrEmpty k = c.acctOrEmpty k) :
    WayInv c d.after pid dex := by
  have h_use := Exit.slot_after d ok
  have h_lem := @windDown_wayInv
  subst atC atPid
  have fwd : WayInv d.c (Attempt.after d) d.pid dex := windDown_wayInv is is' h_use out
  simp_all only [ne_eq]

private theorem claim_wayInv_self_eq {c : Chain} {pid dex : Pubkey}
    (d : Audit.Resolve.ClaimCall) (atC : d.c = c) (atPid : d.pid = pid) (ok : d.ok) :
    (portfolioAt d.after d.pfl.key).owner = (portfolioAt c d.pfl.key).owner ∧
      ∀ l' ∈ positions d.after d.pfl.key, ∃ l ∈ positions c d.pfl.key, l.market = l'.market := by
  have hpfl :
    d.pfl.after = { d.pfl.before with capital := d.pfl.before.capital + UInt64.ofNat d.pay } :=
    by
    have h_use := Audit.Resolve.claim_effect d ok
    subst atC atPid
    simp_all only [ne_eq]
  have hown : (portfolioAt d.after d.pfl.key).owner = (portfolioAt d.c d.pfl.key).owner :=
    by
    have h_use := hpfl
    subst atC atPid
    simp_all only [AttemptAccount.after, Resolve.ClaimCall.pfl, Attempt.account, Attempt.accountAt,
      Fin.val_one, AttemptAccount.before, portfolioAt]
  have htaken : positionIn d.pfl.new.data d.index = noPosition :=
    by
    have h_use := Audit.Resolve.claim_effect d ok
    subst atC atPid
    simp_all only [ne_eq]
  have hoth :
    ∀ j < MAX_LEGS.toNat, j ≠ d.index → positionIn d.pfl.new.data j = positionIn d.pfl.old.data j :=
    by
    intro j
    intro _
    intro _
    have h_use := Audit.Resolve.claim_effect d ok
    subst atC atPid
    simp_all only [ne_eq, not_false_eq_true]
  have hpos :
    ∀ l' ∈ positions d.after d.pfl.key, ∃ l ∈ positions d.c d.pfl.key, l.market = l'.market :=
    by
    intro l'
    intro _
    have h_use := htaken
    have h_use_1 := hoth
    rename_i a
    subst atC atPid
    simp_all only [Resolve.ClaimCall.pfl, Attempt.account, Attempt.accountAt, Fin.val_one,
      noPosition, MAX_LEGS, UInt64.reduceToNat, ne_eq, positions, decide_not, List.mem_filter,
      List.mem_map, List.mem_range, Bool.not_eq_eq_eq_not, Bool.not_true, decide_eq_false_iff_not,
      not_false_eq_true, implies_true]
    obtain ⟨left, right⟩ := a
    obtain ⟨w, h⟩ := left
    obtain ⟨left, right_1⟩ := h
    subst right_1
    (grind [positions, Attempt.account, Attempt.accountAt, noPosition, MAX_LEGS])
  have h_use := hown
  have h_use_1 := hpos
  subst atC atPid
  simp_all only [ne_eq, implies_true, and_self]

private theorem claim_wayInv_self_ne {c : Chain} {pid dex : Pubkey}
    (d : Audit.Resolve.ClaimCall) (atC : d.c = c) (atPid : d.pid = pid) (ok : d.ok)
    (q : Pubkey) (ne : q ≠ d.pfl.key) (isQ' : PortfolioOf d.after pid dex q) :
    d.after.acctOrEmpty q = c.acctOrEmpty q := by
  have hmkt : Audit.MarketAt d.mkt.new d.pid :=
    by
    have h_use := Audit.Resolve.claim_effect d ok
    subst atC atPid
    simp_all only [ne_eq]
  have honly : d.OnlyChanges [d.mkt.key, d.pfl.key] :=
    by
    have h_use := Audit.Resolve.claim_effect d ok
    subst atC atPid
    simp_all only [ne_eq]
  have hq_ne_mkt : q ≠ d.mkt.key := by
    have h_use := hmkt
    subst atC atPid
    simp_all only [Attempt.account, Attempt.accountAt, Fin.val_one, ne_eq, MarketAt, IsRecord,
      Resolve.ClaimCall.mkt, Fin.val_zero, Rec.Market.size, UInt64.reduceToNat, not_false_eq_true,
      and_self, PortfolioOf, Rec.Portfolio.accountSize, UInt64.toNat_add, UInt64.toNat_mul,
      Nat.reducePow, Nat.add_mod_mod]
    obtain ⟨left, right⟩ := hmkt
    obtain ⟨left_1, right_1⟩ := isQ'
    obtain ⟨left_2, right⟩ := right
    obtain ⟨left_3, right_1⟩ := right_1
    obtain ⟨left_4, right⟩ := right
    obtain ⟨left_5, right_1⟩ := right_1
    subst right_1
    apply Not.intro
    intro a
    subst a
    simp_all only
    exact absurd left_4 (by decide)
  have h_use :
    ∀ {x_0 : Pubkey},
      ¬x_0 ∈ [d.mkt.key, d.pfl.key] → (Attempt.after d).acctOrEmpty x_0 = d.c.acctOrEmpty x_0 :=
    d.after_of_onlyChanges ok honly
  subst atC atPid
  simp_all only [ne_eq, List.mem_cons, List.not_mem_nil, or_false, not_or, and_imp,
    not_false_eq_true]

private theorem claim_wayInv_self {c : Chain} {pid dex : Pubkey}
    (d : Audit.Resolve.ClaimCall) (atC : d.c = c) (atPid : d.pid = pid)
    (ok : d.ok) (q : Pubkey) (isQ : PortfolioOf c pid dex q)
    (isQ' : PortfolioOf d.after pid dex q) :
    (portfolioAt d.after q).owner = (portfolioAt c q).owner ∧
      ∀ l' ∈ positions d.after q, ∃ l ∈ positions c q, l.market = l'.market := by
  have hsame : q ≠ d.pfl.key → d.after.acctOrEmpty q = c.acctOrEmpty q :=
    by
    intro _
    have h_use := @claim_wayInv_self_ne c pid dex d atC atPid ok q
    subst atC atPid
    simp_all only [ne_eq, not_false_eq_true, forall_const]
  have h_use := @claim_wayInv_self_eq c pid dex d atC atPid ok
  have h_use_1 := hsame
  by_cases h_case_2 : q = d.pfl.key
  · subst atC atPid h_case_2
    simp_all only [portfolioAt, positions, ne_eq, decide_not, List.mem_filter, List.mem_map,
      List.mem_range, Bool.not_eq_eq_eq_not, Bool.not_true, decide_eq_false_iff_not, and_imp,
      forall_exists_index, forall_apply_eq_imp_iff₂, not_true_eq_false, implies_true, false_implies,
      not_false_eq_true, and_self]
  · subst atC atPid
    have fwd : (Attempt.after d).acctOrEmpty q = d.c.acctOrEmpty q := hsame h_case_2
    simp_all only [ne_eq, not_false_eq_true, imp_self, portfolioAt, positions, decide_not,
      List.mem_filter, List.mem_map, List.mem_range, Bool.not_eq_eq_eq_not, Bool.not_true,
      decide_eq_false_iff_not, and_imp, forall_exists_index, forall_apply_eq_imp_iff₂, true_and]
    intro a a_1 a_2
    obtain ⟨left, right⟩ := h_use
    (grind [portfolioAt, positions])

private theorem claim_wayInv {c : Chain} {pid dex mkt p : Pubkey}
    (d : Audit.Resolve.ClaimCall) (atC : d.c = c) (atPid : d.pid = pid)
    (ok : d.ok) (is : MarketOf c pid dex mkt) (is' : MarketOf d.after pid dex mkt)
    (isP : PortfolioOf c pid dex p) (isP' : PortfolioOf d.after pid dex p)
    (out : ∀ k, k ≠ mkt → k ≠ p → d.after.acctOrEmpty k = c.acctOrEmpty k) :
    WayInv c d.after pid dex := by
  have hne_m : ∀ k, MarketOf c pid dex k ∨ MarketOf d.after pid dex k → k ≠ p :=
    by
    intro k
    intro _
    have h_lem := @market_ne_portfolio
    have h_lem_1 := @WayInv.mk
    subst atC atPid
    have fwd : mkt ≠ p := market_ne_portfolio is' isP'
    simp_all only [ne_eq]
    apply Not.intro
    intro a_1
    subst a_1
    (grind [market_ne_portfolio, WayInv.mk])
  have hne_p : ∀ k, PortfolioOf c pid dex k ∨ PortfolioOf d.after pid dex k → k ≠ mkt :=
    by
    intro k
    intro _
    have h_lem := @market_ne_portfolio
    have h_lem_1 := @WayInv.mk
    subst atC atPid
    have fwd : mkt ≠ p := market_ne_portfolio is' isP'
    simp_all only [ne_eq, or_self, not_false_eq_true]
    have fwd : mkt ≠ p := market_ne_portfolio is' isP'
    simp_all only [ne_eq, or_self, not_false_eq_true]
    apply Not.intro
    intro a_1
    subst a_1
    have fwd : k ≠ p := market_ne_portfolio is isP
    simp_all only [ne_eq, or_self, not_false_eq_true]
    (grind [market_ne_portfolio, WayInv.mk])
  have hmkt : ∀ k, MarketOf d.after pid dex k ↔ MarketOf c pid dex k :=
    by
    intro k
    have h_use := hne_m
    have h_use_1 := out
    by_cases h_case_18 : k = mkt
    · by_cases h_case_19 : k = p
      · have h_lem := @WayInv.mk
        subst atC atPid h_case_18 h_case_19
        simp_all only [MarketOf, marketAt, not_and, ne_eq, not_false_eq_true, implies_true,
          imp_self, forall_const, and_self]
      · have h_lem := @WayInv.mk
        subst atC atPid h_case_18
        simp_all only [MarketOf, marketAt, not_and, ne_eq, not_false_eq_true, implies_true,
          and_self]
    · by_cases h_case_19 : k = p
      · have h_lem := @WayInv.mk
        subst atC atPid h_case_19
        simp_all only [or_self, not_false_eq_true, MarketOf, marketAt, not_and, ne_eq, implies_true]
        obtain ⟨left, right⟩ := is'
        obtain ⟨left_1, right_1⟩ := is
        obtain ⟨left_2, right⟩ := right
        obtain ⟨left_3, right_1⟩ := right_1
        obtain ⟨left_4, right⟩ := right
        obtain ⟨left_5, right_1⟩ := right_1
        subst right
        (grind [MarketOf, marketAt, WayInv.mk])
      · have h_lem := @WayInv.mk
        subst atC atPid
        have fwd : (Attempt.after d).acctOrEmpty k = d.c.acctOrEmpty k := out k h_case_18 h_case_19
        simp_all only [MarketOf, marketAt, not_and, ne_eq, not_false_eq_true, implies_true]
  have hpfl : ∀ k, PortfolioOf d.after pid dex k ↔ PortfolioOf c pid dex k :=
    by
    intro k
    have h_use := hne_p
    have h_use_1 := out
    by_cases h_case_23 : k = mkt
    · by_cases h_case_24 : k = p
      · have h_lem := @WayInv.mk
        subst atC atPid h_case_23 h_case_24
        simp_all only [PortfolioOf, UInt64.toNat_add, UInt64.toNat_mul, Nat.reducePow,
          Nat.add_mod_mod, portfolioAt, not_and, and_imp, ne_eq, not_false_eq_true, implies_true,
          or_self, imp_self, forall_const, and_self]
      · have h_lem := @WayInv.mk
        subst atC atPid h_case_23
        simp_all only [or_self, not_false_eq_true, PortfolioOf, UInt64.toNat_add, UInt64.toNat_mul,
          Nat.reducePow, Nat.add_mod_mod, portfolioAt, not_and, and_imp, ne_eq, implies_true,
          and_self, true_or]
        obtain ⟨left, right⟩ := isP'
        obtain ⟨left_1, right_1⟩ := isP
        obtain ⟨left_2, right⟩ := right
        obtain ⟨left_3, right_1⟩ := right_1
        obtain ⟨left_4, right⟩ := right
        obtain ⟨left_5, right_1⟩ := right_1
        subst right
        (grind [PortfolioOf, portfolioAt, WayInv.mk])
    · by_cases h_case_24 : k = p
      · have h_lem := @WayInv.mk
        subst atC atPid h_case_24
        simp_all only [PortfolioOf, UInt64.toNat_add, UInt64.toNat_mul, Nat.reducePow,
          Nat.add_mod_mod, portfolioAt, not_and, and_imp, ne_eq, not_false_eq_true, implies_true,
          or_self, and_self]
      · have h_lem := @WayInv.mk
        subst atC atPid
        have fwd : (Attempt.after d).acctOrEmpty k = d.c.acctOrEmpty k := out k h_case_23 h_case_24
        simp_all only [PortfolioOf, UInt64.toNat_add, UInt64.toNat_mul, Nat.reducePow,
          Nat.add_mod_mod, portfolioAt, not_and, and_imp, ne_eq, not_false_eq_true, implies_true,
          or_self]
  have h_use := Exit.slot_after d ok
  have h_use_1 := hmkt
  have h_use_2 := hpfl
  have h_use_3 := out
  have h_use_4 :
    ∀ {x_0 : Pubkey} (q : Pubkey),
      PortfolioOf c pid x_0 q →
        PortfolioOf (Attempt.after d) pid x_0 q →
          (portfolioAt (Attempt.after d) q).owner = (portfolioAt c q).owner ∧
            ∀ (l' : Rec.Leg),
              l' ∈ positions (Attempt.after d) q →
                ∃ (l : Rec.Leg), l ∈ positions c q ∧ l.market = l'.market :=
    claim_wayInv_self d atC atPid ok
  have h_lem := @WayInv.mk
  subst atC atPid
  simp_all only [ne_eq, not_false_eq_true, implies_true, or_self]
  apply @h_lem
  · simp_all only
  · intro k
    simp_all only
  · intro k
    simp_all only
  · intro k a a_1
    apply h_use_3
    · apply Not.intro
      intro a_2
      subst a_2
      simp_all only [not_true_eq_false]
    · apply Not.intro
      intro a_2
      subst a_2
      simp_all only [not_true_eq_false]
  · intro q a
    (grind [WayInv.mk])
  · intro q a l' a_1
    (grind [WayInv.mk])

private theorem claims_nil {c : Chain} {pid dex vault mkt : Pubkey}
    (r : Exit.Ready c pid dex vault) (is : MarketOf c pid dex mkt)
    (resolved : (marketAt c mkt).status = STATUS_RESOLVED)
    (covered : ∀ p, PortfolioOf c pid dex p → (∃ l ∈ positions c p, l.market = mkt) →
      p ∈ ([] : List Pubkey)) :
    ∃ n c', n ≤ ([] : List Pubkey).length ∧ Unsigned pid c n c' ∧
      Exit.Ready c' pid dex vault ∧ MarketOf c' pid dex mkt ∧
      (marketAt c' mkt).status = STATUS_RESOLVED ∧
      (∀ p, PortfolioOf c' pid dex p → ∀ l ∈ positions c' p, l.market ≠ mkt) ∧
      (marketAt c' mkt).resolvedNum = (marketAt c mkt).resolvedNum ∧
      (marketAt c' mkt).resolvedDen = (marketAt c mkt).resolvedDen ∧
      (∀ p ∈ ([] : List Pubkey), Headline.money c' p = Headline.money c p +
        Audit.Exit.gainKept c mkt p * (marketAt c mkt).resolvedNum.toNat /
          (marketAt c mkt).resolvedDen.toNat) ∧
      (∀ q, q ∉ ([] : List Pubkey) → PortfolioOf c pid dex q →
        c'.acctOrEmpty q = c.acctOrEmpty q) ∧
      WayInv c c' pid dex := by
  have h_lem := @Exit.Unsigned.done
  have h_lem_1 := @WayInv.refl
  simp_all only [List.not_mem_nil, imp_false, not_exists, not_and, List.length_nil, Nat.le_zero_eq,
    ne_eq, false_implies, implies_true, not_false_eq_true, forall_const, true_and, exists_and_left,
    exists_eq_left]
  (grind [Exit.Unsigned.done, WayInv.refl])

private theorem claims_cons_pos_tail {pid dex mkt p : Pubkey} {rest : List Pubkey}
    {c c₁ c'' : Chain}
    (is : MarketOf c pid dex mkt)
    (apart : p ∉ rest) (newP : PortfolioOf c₁ pid dex p)
    (out : ∀ k, k ≠ mkt → k ≠ p → c₁.acctOrEmpty k = c.acctOrEmpty k)
    (num : (marketAt c₁ mkt).resolvedNum = (marketAt c mkt).resolvedNum)
    (den : (marketAt c₁ mkt).resolvedDen = (marketAt c mkt).resolvedDen)
    (paid : Headline.money c₁ p = Headline.money c p +
      Audit.Exit.gainKept c mkt p * (marketAt c mkt).resolvedNum.toNat /
        (marketAt c mkt).resolvedDen.toNat)
    (kept : ∀ q ∈ rest, c₁.acctOrEmpty q = c.acctOrEmpty q)
    (money : ∀ q ∈ rest, Headline.money c'' q = Headline.money c₁ q +
      Audit.Exit.gainKept c₁ mkt q * (marketAt c₁ mkt).resolvedNum.toNat /
        (marketAt c₁ mkt).resolvedDen.toNat)
    (untouched : ∀ q, q ∉ rest → PortfolioOf c₁ pid dex q →
      c''.acctOrEmpty q = c₁.acctOrEmpty q) :
    (∀ q ∈ p :: rest, Headline.money c'' q = Headline.money c q +
      Audit.Exit.gainKept c mkt q * (marketAt c mkt).resolvedNum.toNat /
        (marketAt c mkt).resolvedDen.toNat) ∧
      (∀ q, q ∉ p :: rest → PortfolioOf c pid dex q → c''.acctOrEmpty q = c.acctOrEmpty q) := by
  have hhead :
    Headline.money c'' p =
      Headline.money c p +
        Audit.Exit.gainKept c mkt p * (marketAt c mkt).resolvedNum.toNat /
          (marketAt c mkt).resolvedDen.toNat :=
    by
    have h_use := untouched
    have h_use_1 := paid
    have h_lem := @List.mem_cons.{0}
    have fwd : c''.acctOrEmpty p = c₁.acctOrEmpty p := untouched p apart newP
    simp_all only [ne_eq, Headline.money, portfolioAt, not_false_eq_true, implies_true,
      Nat.add_left_cancel_iff, List.mem_cons]
  have hrest :
    ∀ q ∈ rest,
      Headline.money c'' q =
        Headline.money c q +
          Audit.Exit.gainKept c mkt q * (marketAt c mkt).resolvedNum.toNat /
            (marketAt c mkt).resolvedDen.toNat :=
    by
    intro q
    intro _
    have h_use := money
    have h_use_1 := kept
    have h_use_2 := num
    have h_use_3 := den
    have h_lem := @List.mem_cons.{0}
    rename_i a
    have fwd : c₁.acctOrEmpty q = c.acctOrEmpty q := kept q a
    have fwd_1 :
      Headline.money c'' q =
        Headline.money c₁ q +
          Exit.gainKept c₁ mkt q * (marketAt c₁ mkt).resolvedNum.toNat /
            (marketAt c₁ mkt).resolvedDen.toNat :=
      money q a
    have fwd_2 : c''.acctOrEmpty p = c₁.acctOrEmpty p := untouched p apart newP
    simp_all only [ne_eq, Headline.money, portfolioAt, Exit.gainKept, positions, decide_not,
      List.filter_filter, implies_true, not_false_eq_true, Nat.add_left_cancel_iff, List.mem_cons]
  have hunt : ∀ q, q ∉ p :: rest → PortfolioOf c pid dex q → c''.acctOrEmpty q = c.acctOrEmpty q :=
    by
    intro q
    intro _
    intro _
    have h_use := untouched
    have h_use_1 := out
    have h_use_2 : ∀ {x_0 : Pubkey}, PortfolioOf c pid dex x_0 → mkt ≠ x_0 := market_ne_portfolio is
    have h_lem := @List.mem_cons.{0}
    rename_i a a_1
    have fwd : c''.acctOrEmpty p = c₁.acctOrEmpty p := untouched p apart newP
    have fwd_1 : mkt ≠ q := h_use_2 a_1
    simp_all only [PortfolioOf, UInt64.toNat_add, UInt64.toNat_mul, Nat.reducePow, Nat.add_mod_mod,
      portfolioAt, ne_eq, not_false_eq_true, implies_true, and_imp, not_or, List.mem_cons]
    obtain ⟨left, right⟩ := newP
    obtain ⟨left_1, right_1⟩ := a
    obtain ⟨left_2, right_2⟩ := a_1
    obtain ⟨left_3, right⟩ := right
    obtain ⟨left_4, right_2⟩ := right_2
    obtain ⟨left_5, right⟩ := right
    obtain ⟨left_6, right_2⟩ := right_2
    subst left right
    (grind [PortfolioOf, portfolioAt])
  have h_use := hhead
  have h_use_1 := hrest
  have h_use_2 := hunt
  have h_lem := @List.mem_cons.{0}
  have fwd : c''.acctOrEmpty p = c₁.acctOrEmpty p := untouched p apart newP
  simp_all only [ne_eq, Nat.add_left_cancel_iff, implies_true, not_or, not_false_eq_true, or_self,
    and_imp, List.mem_cons, forall_eq_or_imp, and_self]

private theorem claims_cons_pos {pid dex vault mkt p : Pubkey} {rest : List Pubkey}
    {c c'' : Chain} {n : Nat}
    (is : MarketOf c pid dex mkt)
    (apart : p ∉ rest) (isHead : PortfolioOf c pid dex p)
    (d : Audit.Resolve.ClaimCall) (atC : d.c = c) (atPid : d.pid = pid)
    (nobody : d.sg = []) (ok : d.ok) (is' : MarketOf d.after pid dex mkt)
    (newP : PortfolioOf d.after pid dex p)
    (out : ∀ k, k ≠ mkt → k ≠ p → d.after.acctOrEmpty k = c.acctOrEmpty k)
    (num : (marketAt d.after mkt).resolvedNum = (marketAt c mkt).resolvedNum)
    (den : (marketAt d.after mkt).resolvedDen = (marketAt c mkt).resolvedDen)
    (paid : Headline.money d.after p = Headline.money c p +
      Audit.Exit.gainKept c mkt p * (marketAt c mkt).resolvedNum.toNat /
        (marketAt c mkt).resolvedDen.toNat)
    (way₁ : WayInv c d.after pid dex)
    (kept : ∀ q ∈ rest, d.after.acctOrEmpty q = c.acctOrEmpty q)
    (le : n ≤ rest.length) (run : Unsigned pid d.after n c'')
    (ready'' : Exit.Ready c'' pid dex vault) (is'' : MarketOf c'' pid dex mkt)
    (resolved'' : (marketAt c'' mkt).status = STATUS_RESOLVED)
    (done : ∀ q, PortfolioOf c'' pid dex q → ∀ l ∈ positions c'' q, l.market ≠ mkt)
    (num' : (marketAt c'' mkt).resolvedNum = (marketAt d.after mkt).resolvedNum)
    (den' : (marketAt c'' mkt).resolvedDen = (marketAt d.after mkt).resolvedDen)
    (money : ∀ q ∈ rest, Headline.money c'' q = Headline.money d.after q +
      Audit.Exit.gainKept d.after mkt q * (marketAt d.after mkt).resolvedNum.toNat /
        (marketAt d.after mkt).resolvedDen.toNat)
    (untouched : ∀ q, q ∉ rest → PortfolioOf d.after pid dex q →
      c''.acctOrEmpty q = d.after.acctOrEmpty q)
    (way' : WayInv d.after c'' pid dex) :
    ∃ m c₃, m ≤ (p :: rest).length ∧ Unsigned pid c m c₃ ∧
      Exit.Ready c₃ pid dex vault ∧ MarketOf c₃ pid dex mkt ∧
      (marketAt c₃ mkt).status = STATUS_RESOLVED ∧
      (∀ q, PortfolioOf c₃ pid dex q → ∀ l ∈ positions c₃ q, l.market ≠ mkt) ∧
      (marketAt c₃ mkt).resolvedNum = (marketAt c mkt).resolvedNum ∧
      (marketAt c₃ mkt).resolvedDen = (marketAt c mkt).resolvedDen ∧
      (∀ q ∈ p :: rest, Headline.money c₃ q = Headline.money c q +
        Audit.Exit.gainKept c mkt q * (marketAt c mkt).resolvedNum.toNat /
          (marketAt c mkt).resolvedDen.toNat) ∧
      (∀ q, q ∉ p :: rest → PortfolioOf c pid dex q → c₃.acctOrEmpty q = c.acctOrEmpty q) ∧
      WayInv c c₃ pid dex := by
  have hrun : Unsigned pid c (n + 1) c'' :=
    by
    have h_use :
      ∀ {x_0 : Nat} {x_1 : Chain},
        Unsigned d.pid (Attempt.after d) x_0 x_1 → Unsigned d.pid d.c (x_0 + 1) x_1 :=
      Exit.of_call Percolator.Core.itself d nobody ok
    subst atC atPid
    have fwd : Unsigned d.pid d.c (n + 1) c'' := h_use run
    simp_all only [ne_eq]
  have htail :
    (∀ q ∈ p :: rest,
        Headline.money c'' q =
          Headline.money c q +
            Audit.Exit.gainKept c mkt q * (marketAt c mkt).resolvedNum.toNat /
              (marketAt c mkt).resolvedDen.toNat) ∧
      (∀ q, q ∉ p :: rest → PortfolioOf c pid dex q → c''.acctOrEmpty q = c.acctOrEmpty q) :=
    by
    have h_use := claims_cons_pos_tail is apart newP out num den paid kept money untouched
    subst atC atPid
    simp_all only [List.mem_cons, or_true, ne_eq, forall_eq_or_imp, not_or, not_false_eq_true,
      and_imp, Nat.add_left_cancel_iff, implies_true, and_self]
  have h_use := Nat.succ_le_succ le
  have h_use_1 := hrun
  have h_use_2 := WayInv.trans way₁ way'
  have h_use_3 := htail
  subst atC atPid
  simp_all only [List.mem_cons, or_true, Nat.succ_eq_add_one, Nat.add_le_add_iff_right, ne_eq,
    Nat.add_left_cancel_iff, implies_true, not_or, not_false_eq_true, or_self, and_self,
    forall_eq_or_imp, and_imp, List.length_cons, exists_and_left]
  obtain ⟨left, right⟩ := h_use_3
  obtain ⟨left, right_1⟩ := left
  (grind [])

private theorem sum_map_eq_zero_of_forall {α : Type} {xs : List α} (f : α → Nat) (p : α → Bool)
    (h : ∀ x ∈ xs, p x = false) : ((xs.filter p).map f).sum = 0 := by
  set_option tactic.hygienic false in induction xs
  ·
    simp_all only [List.not_mem_nil, false_implies, implies_true, List.filter_nil, List.map_nil,
      List.sum_nil]
  · set_option tactic.hygienic false in cases h_case_3 : p head
    ·
      simp_all only [List.mem_cons, or_true, implies_true, forall_const, forall_eq_or_imp, true_and,
        Bool.false_eq_true, not_false_eq_true, List.filter_cons_of_neg]
    ·
      simp_all only [List.mem_cons, or_true, implies_true, forall_const, forall_eq_or_imp,
        Bool.true_eq_false, false_and]

private theorem gainKept_zero_of_no_pos {c : Chain} {mkt p : Pubkey}
    (h : ∀ l ∈ positions c p, l.market ≠ mkt) : Audit.Exit.gainKept c mkt p = 0 := by
  have h_lem := @sum_map_eq_zero_of_forall
  simp_all only [ne_eq, Exit.gainKept, decide_false, implies_true]

private theorem claim_other_portfolios {c c' : Chain} {pid dex mkt p : Pubkey}
    (is' : MarketOf c' pid dex mkt)
    (out : ∀ k, k ≠ mkt → k ≠ p → c'.acctOrEmpty k = c.acctOrEmpty k) :
    ∀ q, q ≠ p → PortfolioOf c' pid dex q →
      PortfolioOf c pid dex q ∧ positions c' q = positions c q := by
  intro q
  intro _
  intro _
  have hne_m : ∀ q, PortfolioOf c' pid dex q → q ≠ mkt :=
    by
    intro q
    intro _
    have h_lem := @market_ne_portfolio
    rename_i q_1 a a_1 a_2
    have fwd : mkt ≠ q := market_ne_portfolio is' a_2
    have fwd_1 : mkt ≠ q_1 := market_ne_portfolio is' a_1
    simp_all only [ne_eq, PortfolioOf, UInt64.toNat_add, UInt64.toNat_mul, Nat.reducePow,
      Nat.add_mod_mod, portfolioAt, and_imp]
    obtain ⟨left, right⟩ := a_1
    obtain ⟨left_1, right_1⟩ := a_2
    obtain ⟨left_2, right⟩ := right
    obtain ⟨left_3, right_1⟩ := right_1
    obtain ⟨left_4, right⟩ := right
    obtain ⟨left_5, right_1⟩ := right_1
    subst left right
    apply Not.intro
    intro a_1
    subst a_1
    simp_all only [not_true_eq_false]
  have hsame : ∀ q, q ≠ p → PortfolioOf c' pid dex q → c'.acctOrEmpty q = c.acctOrEmpty q :=
    by
    intro q
    intro _
    intro _
    have h_use := out
    have h_use_1 := hne_m
    rename_i q_1 a a_1 a_2 a_3
    have fwd : q_1 ≠ mkt := hne_m q_1 a_1
    have fwd_1 : q ≠ mkt := hne_m q a_3
    have fwd_2 : c'.acctOrEmpty q_1 = c.acctOrEmpty q_1 := out q_1 fwd a
    have fwd_3 : c'.acctOrEmpty q = c.acctOrEmpty q := out q fwd_1 a_2
    simp_all only [ne_eq, not_false_eq_true, implies_true, PortfolioOf, UInt64.toNat_add,
      UInt64.toNat_mul, Nat.reducePow, Nat.add_mod_mod, portfolioAt, and_imp]
  have h_use := hsame
  rename_i a a_1
  have fwd : q ≠ mkt := hne_m q a_1
  have fwd_1 : c'.acctOrEmpty q = c.acctOrEmpty q := hsame q a a_1
  simp_all only [ne_eq, not_false_eq_true, PortfolioOf, UInt64.toNat_add, UInt64.toNat_mul,
    Nat.reducePow, Nat.add_mod_mod, portfolioAt, and_imp, implies_true, and_self, positions,
    decide_not]

private theorem claims_cons_neg {pid dex vault mkt p : Pubkey} {rest : List Pubkey}
    {c c'' : Chain} {n : Nat}
    (apart : p ∉ rest) (isHead : PortfolioOf c pid dex p)
    (no_pos : ¬ (PortfolioOf c pid dex p ∧ ∃ l ∈ positions c p, l.market = mkt))
    (le : n ≤ rest.length) (run : Unsigned pid c n c'')
    (ready'' : Exit.Ready c'' pid dex vault) (is'' : MarketOf c'' pid dex mkt)
    (resolved'' : (marketAt c'' mkt).status = STATUS_RESOLVED)
    (done : ∀ q, PortfolioOf c'' pid dex q → ∀ l ∈ positions c'' q, l.market ≠ mkt)
    (num' : (marketAt c'' mkt).resolvedNum = (marketAt c mkt).resolvedNum)
    (den' : (marketAt c'' mkt).resolvedDen = (marketAt c mkt).resolvedDen)
    (money : ∀ q ∈ rest, Headline.money c'' q = Headline.money c q +
      Audit.Exit.gainKept c mkt q * (marketAt c mkt).resolvedNum.toNat /
        (marketAt c mkt).resolvedDen.toNat)
    (untouched : ∀ q, q ∉ rest → PortfolioOf c pid dex q →
      c''.acctOrEmpty q = c.acctOrEmpty q)
    (way' : WayInv c c'' pid dex) :
    ∃ m c₃, m ≤ (p :: rest).length ∧ Unsigned pid c m c₃ ∧
      Exit.Ready c₃ pid dex vault ∧ MarketOf c₃ pid dex mkt ∧
      (marketAt c₃ mkt).status = STATUS_RESOLVED ∧
      (∀ q, PortfolioOf c₃ pid dex q → ∀ l ∈ positions c₃ q, l.market ≠ mkt) ∧
      (marketAt c₃ mkt).resolvedNum = (marketAt c mkt).resolvedNum ∧
      (marketAt c₃ mkt).resolvedDen = (marketAt c mkt).resolvedDen ∧
      (∀ q ∈ p :: rest, Headline.money c₃ q = Headline.money c q +
        Audit.Exit.gainKept c mkt q * (marketAt c mkt).resolvedNum.toNat /
          (marketAt c mkt).resolvedDen.toNat) ∧
      (∀ q, q ∉ p :: rest → PortfolioOf c pid dex q → c₃.acctOrEmpty q = c.acctOrEmpty q) ∧
      WayInv c c₃ pid dex := by
  have hnone : Audit.Exit.gainKept c mkt p = 0 :=
    by
    have h_lem := @gainKept_zero_of_no_pos
    have h_lem_1 := @List.mem_cons.{0}
    have fwd : c''.acctOrEmpty p = c.acctOrEmpty p := untouched p apart isHead
    simp_all only [true_and, not_exists, not_and, ne_eq, List.mem_cons, implies_true,
      not_false_eq_true]
  have hself_eq : c''.acctOrEmpty p = c.acctOrEmpty p :=
    by
    have h_use := untouched
    have h_lem := @List.mem_cons.{0}
    have fwd : c''.acctOrEmpty p = c.acctOrEmpty p := untouched p apart isHead
    simp_all only [true_and, not_exists, not_and, ne_eq, not_false_eq_true, implies_true,
      List.mem_cons]
  have hself_money : Headline.money c'' p = Headline.money c p :=
    by
    have h_use := hself_eq
    have h_lem := @List.mem_cons.{0}
    simp_all only [true_and, not_exists, not_and, ne_eq, Headline.money, portfolioAt,
      not_false_eq_true, List.mem_cons, implies_true, Nat.add_left_cancel_iff]
  have h_use := Nat.le_succ_of_le le
  have h_use_1 := hnone
  have h_use_2 := hself_money
  have h_lem := @List.mem_cons.{0}
  simp_all only [true_and, not_exists, not_and, ne_eq, not_false_eq_true, Nat.succ_eq_add_one,
    List.mem_cons, implies_true, List.length_cons, forall_eq_or_imp, Nat.zero_mul, Nat.zero_div,
    Nat.add_zero, not_or, and_imp, exists_and_left]
  (grind [])

private def ClaimsInv (pid dex vault mkt : Pubkey) (todo : List Pubkey) (c : Chain) : Prop :=
  ∃ n c', n ≤ todo.length ∧ Unsigned pid c n c' ∧
    Exit.Ready c' pid dex vault ∧ MarketOf c' pid dex mkt ∧
    (marketAt c' mkt).status = STATUS_RESOLVED ∧
    (∀ p, PortfolioOf c' pid dex p → ∀ l ∈ positions c' p, l.market ≠ mkt) ∧
    (marketAt c' mkt).resolvedNum = (marketAt c mkt).resolvedNum ∧
    (marketAt c' mkt).resolvedDen = (marketAt c mkt).resolvedDen ∧
    (∀ p ∈ todo, Headline.money c' p = Headline.money c p +
      Audit.Exit.gainKept c mkt p * (marketAt c mkt).resolvedNum.toNat /
        (marketAt c mkt).resolvedDen.toNat) ∧
    (∀ q, q ∉ todo → PortfolioOf c pid dex q → c'.acctOrEmpty q = c.acctOrEmpty q) ∧
    WayInv c c' pid dex

private theorem claims_nil_inv {c : Chain} {pid dex vault mkt : Pubkey}
    (r : Exit.Ready c pid dex vault) (is : MarketOf c pid dex mkt)
    (resolved : (marketAt c mkt).status = STATUS_RESOLVED)
    (covered : ∀ p, PortfolioOf c pid dex p → (∃ l ∈ positions c p, l.market = mkt) →
      p ∈ ([] : List Pubkey)) :
    ClaimsInv pid dex vault mkt [] c := by
  have h_lem := @claims_nil
  simp_all only [List.not_mem_nil, imp_false, not_exists, not_and, List.length_nil, Nat.le_zero_eq,
    ne_eq, false_implies, implies_true, not_false_eq_true, forall_const, true_and, exists_and_left,
    exists_eq_left, ClaimsInv]
  (grind [ClaimsInv, claims_nil])

private theorem claims_cons_pos_apply {pid dex vault mkt p : Pubkey} {rest : List Pubkey}
    {c : Chain} (is : MarketOf c pid dex mkt) (apart : p ∉ rest)
    (isHead : PortfolioOf c pid dex p) (d : Audit.Resolve.ClaimCall)
    (atC : d.c = c) (atPid : d.pid = pid) (nobody : d.sg = []) (ok : d.ok)
    (is' : MarketOf d.after pid dex mkt) (newP : PortfolioOf d.after pid dex p)
    (out : ∀ k, k ≠ mkt → k ≠ p → d.after.acctOrEmpty k = c.acctOrEmpty k)
    (num : (marketAt d.after mkt).resolvedNum = (marketAt c mkt).resolvedNum)
    (den : (marketAt d.after mkt).resolvedDen = (marketAt c mkt).resolvedDen)
    (paid : Headline.money d.after p = Headline.money c p +
      Audit.Exit.gainKept c mkt p * (marketAt c mkt).resolvedNum.toNat /
        (marketAt c mkt).resolvedDen.toNat)
    (way₁ : WayInv c d.after pid dex) (kept : ∀ q ∈ rest, d.after.acctOrEmpty q = c.acctOrEmpty q)
    (hrest : ClaimsInv pid dex vault mkt rest d.after) :
    ClaimsInv pid dex vault mkt (p :: rest) c := by
  have h_use :
    ∀ {x_0 : Nat} {x_1 : Chain} {x_2 : Pubkey},
      x_0 ≤ rest.length →
        Unsigned pid (Attempt.after d) x_0 x_1 →
          Exit.Ready x_1 pid dex x_2 →
            MarketOf x_1 pid dex mkt →
              (marketAt x_1 mkt).status = STATUS_RESOLVED →
                (∀ (q : Pubkey),
                    PortfolioOf x_1 pid dex q →
                      ∀ (l : Rec.Leg), l ∈ positions x_1 q → l.market ≠ mkt) →
                  (marketAt x_1 mkt).resolvedNum = (marketAt (Attempt.after d) mkt).resolvedNum →
                    (marketAt x_1 mkt).resolvedDen = (marketAt (Attempt.after d) mkt).resolvedDen →
                      (∀ (q : Pubkey),
                          q ∈ rest →
                            Headline.money x_1 q =
                              Headline.money (Attempt.after d) q +
                                Exit.gainKept (Attempt.after d) mkt q *
                                    (marketAt (Attempt.after d) mkt).resolvedNum.toNat /
                                  (marketAt (Attempt.after d) mkt).resolvedDen.toNat) →
                        (∀ (q : Pubkey),
                            ¬q ∈ rest →
                              PortfolioOf (Attempt.after d) pid dex q →
                                x_1.acctOrEmpty q = (Attempt.after d).acctOrEmpty q) →
                          WayInv (Attempt.after d) x_1 pid dex →
                            ∃ (m : Nat),
                              ∃ (c₃ : Chain),
                                m ≤ (p :: rest).length ∧
                                  Unsigned pid c m c₃ ∧
                                    Exit.Ready c₃ pid dex x_2 ∧
                                      MarketOf c₃ pid dex mkt ∧
                                        (marketAt c₃ mkt).status = STATUS_RESOLVED ∧
                                          (∀ (q : Pubkey),
                                              PortfolioOf c₃ pid dex q →
                                                ∀ (l : Rec.Leg),
                                                  l ∈ positions c₃ q → l.market ≠ mkt) ∧
                                            (marketAt c₃ mkt).resolvedNum =
                                                (marketAt c mkt).resolvedNum ∧
                                              (marketAt c₃ mkt).resolvedDen =
                                                  (marketAt c mkt).resolvedDen ∧
                                                (∀ (q : Pubkey),
                                                    q ∈ p :: rest →
                                                      Headline.money c₃ q =
                                                        Headline.money c q +
                                                          Exit.gainKept c mkt q *
                                                              (marketAt c mkt).resolvedNum.toNat /
                                                            (marketAt c mkt).resolvedDen.toNat) ∧
                                                  (∀ (q : Pubkey),
                                                      ¬q ∈ p :: rest →
                                                        PortfolioOf c pid dex q →
                                                          c₃.acctOrEmpty q = c.acctOrEmpty q) ∧
                                                    WayInv c c₃ pid dex :=
    claims_cons_pos is apart isHead d atC atPid nobody ok is' newP out num den paid way₁ kept
  subst atC atPid
  simp_all only [ne_eq, ClaimsInv, exists_and_left, List.length_cons, List.mem_cons,
    forall_eq_or_imp, not_or, and_imp]
  obtain ⟨w, h⟩ := hrest
  obtain ⟨left, right⟩ := h
  obtain ⟨w_1, h⟩ := right
  obtain ⟨left_1, right⟩ := h
  obtain ⟨left_2, right⟩ := right
  obtain ⟨left_3, right⟩ := right
  obtain ⟨left_4, right⟩ := right
  obtain ⟨left_5, right⟩ := right
  obtain ⟨left_6, right⟩ := right
  obtain ⟨left_7, right⟩ := right
  obtain ⟨left_8, right⟩ := right
  obtain ⟨left_9, right⟩ := right
  (grind [ClaimsInv])

private theorem claims_cons_pos_wrap {pid dex vault mkt : Pubkey}
    (p : Pubkey) (rest : List Pubkey) {c : Chain}
    (r : Exit.Ready c pid dex vault) (is : MarketOf c pid dex mkt)
    (covered : ∀ q, PortfolioOf c pid dex q → (∃ l ∈ positions c q, l.market = mkt) →
      q ∈ p :: rest)
    (closed : ∀ q, PortfolioOf c pid dex q → ∀ l ∈ positions c q, l.market = mkt →
      l.side = SIDE_FLAT ∧ l.lockedMm = 0)
    (once : (p :: rest).Nodup) (all : ∀ q ∈ p :: rest, PortfolioOf c pid dex q)
    (isHead : PortfolioOf c pid dex p)
    (d : Audit.Resolve.ClaimCall) (atC : d.c = c) (atPid : d.pid = pid)
    (nobody : d.sg = []) (ok : d.ok) (ready' : Exit.Ready d.after pid dex vault)
    (is' : MarketOf d.after pid dex mkt)
    (resolved' : (marketAt d.after mkt).status = STATUS_RESOLVED)
    (newP : PortfolioOf d.after pid dex p)
    (gone : ∀ x ∈ positions d.after p, x.market ≠ mkt)
    (out : ∀ k, k ≠ mkt → k ≠ p → d.after.acctOrEmpty k = c.acctOrEmpty k)
    (num : (marketAt d.after mkt).resolvedNum = (marketAt c mkt).resolvedNum)
    (den : (marketAt d.after mkt).resolvedDen = (marketAt c mkt).resolvedDen)
    (paid : Headline.money d.after p = Headline.money c p +
      Audit.Exit.gainKept c mkt p * (marketAt c mkt).resolvedNum.toNat /
        (marketAt c mkt).resolvedDen.toNat)
    (ih : ∀ {c₁ : Chain},
      Exit.Ready c₁ pid dex vault → MarketOf c₁ pid dex mkt →
      (marketAt c₁ mkt).status = STATUS_RESOLVED →
      (∀ q, PortfolioOf c₁ pid dex q → (∃ l ∈ positions c₁ q, l.market = mkt) → q ∈ rest) →
      (∀ q, PortfolioOf c₁ pid dex q → ∀ l ∈ positions c₁ q, l.market = mkt →
        l.side = SIDE_FLAT ∧ l.lockedMm = 0) →
      rest.Nodup → (∀ q ∈ rest, PortfolioOf c₁ pid dex q) →
      ClaimsInv pid dex vault mkt rest c₁) :
    ClaimsInv pid dex vault mkt (p :: rest) c := by
  have hkept : ∀ q ∈ rest, d.after.acctOrEmpty q = c.acctOrEmpty q :=
    by
    intro q
    intro _
    have h_use := out
    have h_use_1 : ∀ {x_0 : Pubkey}, PortfolioOf c pid dex x_0 → mkt ≠ x_0 := market_ne_portfolio is
    have h_lem := @List.nodup_cons.{0}
    have h_lem_1 := @List.mem_cons.{0}
    subst atC atPid
    simp_all only [ne_eq, List.nodup_cons, implies_true, List.mem_cons, not_false_eq_true,
      forall_exists_index, and_imp, forall_const, forall_eq_or_imp, true_and]
    obtain ⟨left, right⟩ := once
    (grind [List.nodup_cons])
  have hstill : ∀ q ∈ rest, PortfolioOf d.after pid dex q :=
    by
    intro q
    intro _
    have h_use := hkept
    have h_use_1 := all
    have h_lem := @List.mem_cons.{0}
    rename_i a
    subst atC atPid
    have fwd : (Attempt.after d).acctOrEmpty q = d.c.acctOrEmpty q := hkept q a
    simp_all only [List.nodup_cons, ne_eq, List.mem_cons, implies_true, PortfolioOf,
      UInt64.toNat_add, UInt64.toNat_mul, Nat.reducePow, Nat.add_mod_mod, portfolioAt,
      forall_exists_index, and_imp, forall_const, forall_eq_or_imp, and_self]
  have hother :
    ∀ q,
      q ≠ p →
        PortfolioOf d.after pid dex q →
          PortfolioOf c pid dex q ∧ positions d.after q = positions c q :=
    by
    intro q
    intro _
    intro _
    have h_use := claim_other_portfolios is' out
    subst atC atPid
    simp_all only [List.nodup_cons, ne_eq, forall_exists_index, and_imp, forall_const,
      List.mem_cons, forall_eq_or_imp, true_and, not_false_eq_true, and_self]
  have hcov :
    ∀ q, PortfolioOf d.after pid dex q → (∃ x ∈ positions d.after q, x.market = mkt) → q ∈ rest :=
    by
    intro q
    intro _
    intro _
    have h_use := hother
    have h_use_1 := covered
    have h_use_2 := gone
    by_cases h_case_22 : q = p
    · have h_lem := @List.mem_cons.{0}
      rename_i a_1
      subst atC atPid h_case_22
      simp_all only [List.mem_cons, implies_true, forall_exists_index, and_imp, List.nodup_cons,
        ne_eq, not_false_eq_true, forall_eq_or_imp, true_and, and_self, forall_const]
      obtain ⟨w, h⟩ := a_1
      obtain ⟨left, right⟩ := once
      obtain ⟨left_1, right_1⟩ := h
      subst right_1
      (grind [])
    · have h_lem := @List.mem_cons.{0}
      rename_i a_1
      subst atC atPid
      simp_all only [List.nodup_cons, ne_eq, not_false_eq_true, implies_true, List.mem_cons,
        forall_exists_index, and_imp, forall_const, forall_eq_or_imp, true_and, and_self]
      obtain ⟨left, right⟩ := once
      obtain ⟨w, h⟩ := a_1
      obtain ⟨left_1, right_1⟩ := h
      subst right_1
      (grind [])
  have hclo :
    ∀ q,
      PortfolioOf d.after pid dex q →
        ∀ x ∈ positions d.after q, x.market = mkt → x.side = SIDE_FLAT ∧ x.lockedMm = 0 :=
    by
    intro q
    intro _
    intro x
    intro _
    intro _
    have h_use := hother
    have h_use_1 := closed
    have h_use_2 := gone
    by_cases h_case_25 : q = p
    · rename_i a_2
      subst atC atPid a_2 h_case_25
      simp_all only [forall_exists_index, and_imp, List.nodup_cons, List.mem_cons, forall_eq_or_imp,
        true_and, ne_eq, not_false_eq_true, and_self, implies_true, forall_const]
      obtain ⟨left, right⟩ := once
      (grind [])
    · rename_i a_2
      subst atC atPid a_2
      simp_all only [List.nodup_cons, ne_eq, not_false_eq_true, List.mem_cons, forall_eq_or_imp,
        true_and, and_self, implies_true, forall_exists_index, and_imp, forall_const]
      obtain ⟨left, right⟩ := once
      (grind [])
  have hway : WayInv c d.after pid dex :=
    by
    have h_use := claim_wayInv d atC atPid ok is is' isHead newP out
    subst atC atPid
    simp_all only [List.nodup_cons, ne_eq, forall_exists_index, and_imp, forall_const,
      List.mem_cons, forall_eq_or_imp, true_and]
  have hrest : ClaimsInv pid dex vault mkt rest d.after :=
    by
    have h_use := ih ready' is' resolved' hcov hclo (List.nodup_cons.mp once).2 hstill
    subst atC atPid
    simp_all only [List.nodup_cons, ne_eq, forall_exists_index, and_imp, forall_const,
      List.mem_cons, forall_eq_or_imp, true_and]
  have h_use :=
    claims_cons_pos_apply is (List.nodup_cons.mp once).1 isHead d atC atPid nobody ok is' newP out
      num den paid hway hkept hrest
  subst atC atPid
  simp_all only [List.nodup_cons, ne_eq, forall_exists_index, and_imp, forall_const, List.mem_cons,
    forall_eq_or_imp, true_and]

private theorem claims_cons_pos_step {pid dex vault mkt : Pubkey}
    (p : Pubkey) (rest : List Pubkey) {c : Chain}
    (r : Exit.Ready c pid dex vault) (is : MarketOf c pid dex mkt)
    (resolved : (marketAt c mkt).status = STATUS_RESOLVED)
    (covered : ∀ q, PortfolioOf c pid dex q → (∃ l ∈ positions c q, l.market = mkt) →
      q ∈ p :: rest)
    (closed : ∀ q, PortfolioOf c pid dex q → ∀ l ∈ positions c q, l.market = mkt →
      l.side = SIDE_FLAT ∧ l.lockedMm = 0)
    (once : (p :: rest).Nodup) (all : ∀ q ∈ p :: rest, PortfolioOf c pid dex q)
    (holds : PortfolioOf c pid dex p ∧ ∃ l ∈ positions c p, l.market = mkt)
    (ih : ∀ {c₁ : Chain},
      Exit.Ready c₁ pid dex vault → MarketOf c₁ pid dex mkt →
      (marketAt c₁ mkt).status = STATUS_RESOLVED →
      (∀ q, PortfolioOf c₁ pid dex q → (∃ l ∈ positions c₁ q, l.market = mkt) → q ∈ rest) →
      (∀ q, PortfolioOf c₁ pid dex q → ∀ l ∈ positions c₁ q, l.market = mkt →
        l.side = SIDE_FLAT ∧ l.lockedMm = 0) →
      rest.Nodup → (∀ q ∈ rest, PortfolioOf c₁ pid dex q) →
      ClaimsInv pid dex vault mkt rest c₁) :
    ClaimsInv pid dex vault mkt (p :: rest) c := by
  have hd :
    ∃ d : Audit.Resolve.ClaimCall,
      d.c = c ∧
        d.pid = pid ∧
          d.sg = [] ∧
            d.ok ∧
              Exit.Ready d.after pid dex vault ∧
                MarketOf d.after pid dex mkt ∧
                  (marketAt d.after mkt).status = STATUS_RESOLVED ∧
                    PortfolioOf d.after pid dex p ∧
                      (∀ x ∈ positions d.after p, x.market ≠ mkt) ∧
                        (∀ k, k ≠ mkt → k ≠ p → d.after.acctOrEmpty k = c.acctOrEmpty k) ∧
                          (marketAt d.after mkt).resolvedNum = (marketAt c mkt).resolvedNum ∧
                            (marketAt d.after mkt).resolvedDen = (marketAt c mkt).resolvedDen ∧
                              Headline.money d.after p =
                                Headline.money c p +
                                  Audit.Exit.gainKept c mkt p * (marketAt c mkt).resolvedNum.toNat /
                                    (marketAt c mkt).resolvedDen.toNat :=
    by
    have h_use := closed
    have h_lem := @Exit.claim
    simp_all only [List.mem_cons, forall_exists_index, and_imp, List.nodup_cons, forall_eq_or_imp,
      true_and, forall_const, ne_eq]
    obtain ⟨left, right⟩ := once
    obtain ⟨left_1, right_1⟩ := holds
    obtain ⟨w, h⟩ := right_1
    obtain ⟨left_2, right_1⟩ := h
    subst right_1
    (grind [Exit.claim])
  have h_use :
    ∀ {x_0 : Pubkey → Chain} (p : Pubkey),
      Exit.Ready (x_0 p) pid dex vault →
        MarketOf (x_0 p) pid dex mkt →
          (∀ (q : Pubkey),
              PortfolioOf (x_0 p) pid dex q →
                (∃ (l : Rec.Leg), l ∈ positions (x_0 p) q ∧ l.market = mkt) → q ∈ p :: rest) →
            (∀ (q : Pubkey),
                PortfolioOf (x_0 p) pid dex q →
                  ∀ (l : Rec.Leg),
                    l ∈ positions (x_0 p) q →
                      l.market = mkt → l.side = SIDE_FLAT ∧ l.lockedMm = 0) →
              (p :: rest).Nodup →
                (∀ (q : Pubkey), q ∈ p :: rest → PortfolioOf (x_0 p) pid dex q) →
                  PortfolioOf (x_0 p) pid dex p →
                    ∀ (d : Resolve.ClaimCall),
                      d.c = x_0 p →
                        d.pid = pid →
                          d.sg = [] →
                            Attempt.ok d →
                              Exit.Ready (Attempt.after d) pid dex vault →
                                MarketOf (Attempt.after d) pid dex mkt →
                                  (marketAt (Attempt.after d) mkt).status = STATUS_RESOLVED →
                                    PortfolioOf (Attempt.after d) pid dex p →
                                      (∀ (x : Rec.Leg),
                                          x ∈ positions (Attempt.after d) p → x.market ≠ mkt) →
                                        (∀ (k : Pubkey),
                                            k ≠ mkt →
                                              k ≠ p →
                                                (Attempt.after d).acctOrEmpty k =
                                                  (x_0 p).acctOrEmpty k) →
                                          (marketAt (Attempt.after d) mkt).resolvedNum =
                                              (marketAt (x_0 p) mkt).resolvedNum →
                                            (marketAt (Attempt.after d) mkt).resolvedDen =
                                                (marketAt (x_0 p) mkt).resolvedDen →
                                              Headline.money (Attempt.after d) p =
                                                  Headline.money (x_0 p) p +
                                                    Exit.gainKept (x_0 p) mkt p *
                                                        (marketAt (x_0 p) mkt).resolvedNum.toNat /
                                                      (marketAt (x_0 p) mkt).resolvedDen.toNat →
                                                ClaimsInv pid dex vault mkt (p :: rest) (x_0 p) :=
    claims_cons_pos_wrap (ih := @ih)
  simp_all only [List.mem_cons, forall_exists_index, and_imp, List.nodup_cons, forall_eq_or_imp,
    true_and, forall_const, ne_eq, and_true]
  obtain ⟨left, right⟩ := once
  obtain ⟨left_1, right_1⟩ := holds
  obtain ⟨w, h⟩ := hd
  obtain ⟨w_1, h_1⟩ := right_1
  obtain ⟨left_2, right_1⟩ := h
  obtain ⟨left_3, right_2⟩ := h_1
  obtain ⟨left_4, right_1⟩ := right_1
  obtain ⟨left_5, right_1⟩ := right_1
  obtain ⟨left_6, right_1⟩ := right_1
  obtain ⟨left_7, right_1⟩ := right_1
  obtain ⟨left_8, right_1⟩ := right_1
  obtain ⟨left_9, right_1⟩ := right_1
  obtain ⟨left_10, right_1⟩ := right_1
  obtain ⟨left_11, right_1⟩ := right_1
  obtain ⟨left_12, right_1⟩ := right_1
  obtain ⟨left_13, right_1⟩ := right_1
  obtain ⟨left_14, right_1⟩ := right_1
  subst left_2 right_2 left_4
  apply @h_use
  · simp_all only
  · simp_all only
  · intro q a x a_1 a_2
    (grind [])
  · intro q a l a_1 a_2
    (grind [])
  · simp_all only [not_false_eq_true]
  · simp_all only
  · intro a a_1
    simp_all only
  (rotate_left 7;
    (focus { exact left_10
      });
    rotate_right 7)
  · simp_all only
  · simp_all only
  · simp_all only
  · simp_all only
  · simp_all only
  · simp_all only
  · simp_all only
  · intro x a
    simp_all only [not_false_eq_true]
  · intro k a a_1
    simp_all only [not_false_eq_true]
  · simp_all only
  · simp_all only
  · simp_all only [Nat.add_left_cancel_iff]

private theorem claims_cons_neg_step {pid dex vault mkt : Pubkey}
    (p : Pubkey) (rest : List Pubkey) {c : Chain}
    (r : Exit.Ready c pid dex vault) (is : MarketOf c pid dex mkt)
    (resolved : (marketAt c mkt).status = STATUS_RESOLVED)
    (covered : ∀ q, PortfolioOf c pid dex q → (∃ l ∈ positions c q, l.market = mkt) →
      q ∈ p :: rest)
    (closed : ∀ q, PortfolioOf c pid dex q → ∀ l ∈ positions c q, l.market = mkt →
      l.side = SIDE_FLAT ∧ l.lockedMm = 0)
    (once : (p :: rest).Nodup) (all : ∀ q ∈ p :: rest, PortfolioOf c pid dex q)
    (no_pos : ¬ (PortfolioOf c pid dex p ∧ ∃ l ∈ positions c p, l.market = mkt))
    (ih : ∀ {c₁ : Chain},
      Exit.Ready c₁ pid dex vault → MarketOf c₁ pid dex mkt →
      (marketAt c₁ mkt).status = STATUS_RESOLVED →
      (∀ q, PortfolioOf c₁ pid dex q → (∃ l ∈ positions c₁ q, l.market = mkt) → q ∈ rest) →
      (∀ q, PortfolioOf c₁ pid dex q → ∀ l ∈ positions c₁ q, l.market = mkt →
        l.side = SIDE_FLAT ∧ l.lockedMm = 0) →
      rest.Nodup → (∀ q ∈ rest, PortfolioOf c₁ pid dex q) →
      ClaimsInv pid dex vault mkt rest c₁) :
    ClaimsInv pid dex vault mkt (p :: rest) c := by
  have hcov : ∀ q, PortfolioOf c pid dex q → (∃ l ∈ positions c q, l.market = mkt) → q ∈ rest :=
    by
    intro q
    intro _
    intro _
    have h_use := covered
    have h_lem := @List.mem_cons.{0}
    have h_lem_1 := @claims_cons_neg
    have h_lem_2 := @List.nodup_cons.{0}
    rename_i a_1
    simp_all only [implies_true, forall_eq_or_imp, true_and, not_exists, not_and,
      forall_exists_index, and_imp, ClaimsInv, ne_eq, exists_and_left, forall_const, List.mem_cons,
      List.length_cons, not_or, List.nodup_cons]
    obtain ⟨left, right⟩ := once
    obtain ⟨left_1, right_1⟩ := all
    obtain ⟨w, h⟩ := a_1
    obtain ⟨left_2, right_2⟩ := h
    subst right_2
    (grind [ClaimsInv, claims_cons_neg, List.nodup_cons])
  have h_lem := @claims_cons_neg
  have h_lem_1 := @List.nodup_cons.{0}
  have h_lem_2 := @List.mem_cons.{0}
  simp_all only [or_true, implies_true, true_or, forall_eq_or_imp, true_and, not_exists, not_and,
    forall_exists_index, and_imp, ClaimsInv, ne_eq, exists_and_left, forall_const, List.length_cons,
    not_or, List.nodup_cons, List.mem_cons, not_false_eq_true]
  obtain ⟨left, right⟩ := once
  obtain ⟨left_1, right_1⟩ := all
  (grind [ClaimsInv, claims_cons_neg, List.nodup_cons])

private theorem claims_cons_wrap_inv {pid dex vault mkt : Pubkey}
    (p : Pubkey) (rest : List Pubkey) {c : Chain}
    (r : Exit.Ready c pid dex vault) (is : MarketOf c pid dex mkt)
    (resolved : (marketAt c mkt).status = STATUS_RESOLVED)
    (covered : ∀ q, PortfolioOf c pid dex q → (∃ l ∈ positions c q, l.market = mkt) →
      q ∈ p :: rest)
    (closed : ∀ q, PortfolioOf c pid dex q → ∀ l ∈ positions c q, l.market = mkt →
      l.side = SIDE_FLAT ∧ l.lockedMm = 0)
    (once : (p :: rest).Nodup) (all : ∀ q ∈ p :: rest, PortfolioOf c pid dex q)
    (ih : ∀ {c₁ : Chain},
      Exit.Ready c₁ pid dex vault → MarketOf c₁ pid dex mkt →
      (marketAt c₁ mkt).status = STATUS_RESOLVED →
      (∀ q, PortfolioOf c₁ pid dex q → (∃ l ∈ positions c₁ q, l.market = mkt) → q ∈ rest) →
      (∀ q, PortfolioOf c₁ pid dex q → ∀ l ∈ positions c₁ q, l.market = mkt →
        l.side = SIDE_FLAT ∧ l.lockedMm = 0) →
      rest.Nodup → (∀ q ∈ rest, PortfolioOf c₁ pid dex q) →
      ClaimsInv pid dex vault mkt rest c₁) :
    ClaimsInv pid dex vault mkt (p :: rest) c := by
  have h_use :
    ∀ {x_0 : Pubkey → Chain} (p : Pubkey),
      Exit.Ready (x_0 p) pid dex vault →
        MarketOf (x_0 p) pid dex mkt →
          (marketAt (x_0 p) mkt).status = STATUS_RESOLVED →
            (∀ (q : Pubkey),
                PortfolioOf (x_0 p) pid dex q →
                  (∃ (l : Rec.Leg), l ∈ positions (x_0 p) q ∧ l.market = mkt) → q ∈ p :: rest) →
              (∀ (q : Pubkey),
                  PortfolioOf (x_0 p) pid dex q →
                    ∀ (l : Rec.Leg),
                      l ∈ positions (x_0 p) q →
                        l.market = mkt → l.side = SIDE_FLAT ∧ l.lockedMm = 0) →
                (p :: rest).Nodup →
                  (∀ (q : Pubkey), q ∈ p :: rest → PortfolioOf (x_0 p) pid dex q) →
                    (PortfolioOf (x_0 p) pid dex p ∧
                        ∃ (l : Rec.Leg), l ∈ positions (x_0 p) p ∧ l.market = mkt) →
                      ClaimsInv pid dex vault mkt (p :: rest) (x_0 p) :=
    claims_cons_pos_step (ih := @ih)
  have h_use_1 :
    ∀ {x_0 : Pubkey → Chain} (p : Pubkey),
      Exit.Ready (x_0 p) pid dex vault →
        MarketOf (x_0 p) pid dex mkt →
          (marketAt (x_0 p) mkt).status = STATUS_RESOLVED →
            (∀ (q : Pubkey),
                PortfolioOf (x_0 p) pid dex q →
                  (∃ (l : Rec.Leg), l ∈ positions (x_0 p) q ∧ l.market = mkt) → q ∈ p :: rest) →
              (∀ (q : Pubkey),
                  PortfolioOf (x_0 p) pid dex q →
                    ∀ (l : Rec.Leg),
                      l ∈ positions (x_0 p) q →
                        l.market = mkt → l.side = SIDE_FLAT ∧ l.lockedMm = 0) →
                (p :: rest).Nodup →
                  (∀ (q : Pubkey), q ∈ p :: rest → PortfolioOf (x_0 p) pid dex q) →
                    ¬(PortfolioOf (x_0 p) pid dex p ∧
                          ∃ (l : Rec.Leg), l ∈ positions (x_0 p) p ∧ l.market = mkt) →
                      ClaimsInv pid dex vault mkt (p :: rest) (x_0 p) :=
    claims_cons_neg_step (ih := @ih)
  by_cases h_case_55 : PortfolioOf c pid dex p ∧ ∃ l ∈ positions c p, l.market = mkt
  · simp_all only [List.mem_cons, forall_exists_index, and_imp, List.nodup_cons, forall_eq_or_imp,
      true_and, forall_const, and_true, not_exists, not_and]
    obtain ⟨left, right⟩ := once
    obtain ⟨left_1, right_1⟩ := h_case_55
    obtain ⟨w, h⟩ := right_1
    obtain ⟨left_2, right_1⟩ := h
    subst right_1
    apply @h_use
    · simp_all only
    · simp_all only
    · simp_all only
    · intro q a x a_1 a_2
      (grind [])
    · intro q a l a_1 a_2
      (grind [])
    · simp_all only [not_false_eq_true]
    · simp_all only
    · intro a a_1
      simp_all only
    (rotate_left 1;
      (focus { rfl
        });
      rotate_right 1)
    · simp_all only
  · simp_all only [List.mem_cons, forall_exists_index, and_imp, List.nodup_cons, forall_eq_or_imp,
      forall_const, and_true, true_and, not_exists, not_and]
    obtain ⟨left, right⟩ := once
    obtain ⟨left_1, right_1⟩ := all
    apply @h_use_1
    · simp_all only
    · simp_all only
    · simp_all only
    · intro q a x a_1 a_2
      subst a_2
      (grind [])
    · intro q a l a_1 a_2
      subst a_2
      (grind [])
    · simp_all only [not_false_eq_true]
    · simp_all only
    · intro a a_1
      simp_all only
    · intro x a
      simp_all only [not_false_eq_true]

private theorem claims_inv_aux {pid dex vault mkt : Pubkey} :
    ∀ (todo : List Pubkey) {c : Chain},
      Exit.Ready c pid dex vault → MarketOf c pid dex mkt →
      (marketAt c mkt).status = STATUS_RESOLVED →
      (∀ p, PortfolioOf c pid dex p → (∃ l ∈ positions c p, l.market = mkt) → p ∈ todo) →
      (∀ p, PortfolioOf c pid dex p → ∀ l ∈ positions c p, l.market = mkt →
        l.side = SIDE_FLAT ∧ l.lockedMm = 0) →
      todo.Nodup → (∀ p ∈ todo, PortfolioOf c pid dex p) →
      ClaimsInv pid dex vault mkt todo c := by
  intro todo
  intro c
  intro _
  intro _
  intro _
  intro _
  intro _
  intro _
  intro _
  set_option tactic.hygienic false in induction todo generalizing c
  · have h_lem := @claims_nil_inv
    have h_lem_1 := @claims_cons_wrap_inv
    have h_lem_2 := @List.nodup_cons.{0}
    have h_lem_3 := @List.forall_mem_cons.{0}
    rename_i a a_1 a_2 a_3 a_4 a_5 a_6
    have fwd : ClaimsInv pid dex vault mkt [] c := claims_nil_inv a a_1 a_2 a_3
    simp_all only [List.not_mem_nil, imp_false, not_exists, not_and, List.nodup_nil, false_implies,
      implies_true, List.mem_cons, forall_exists_index, and_imp, forall_eq_or_imp, forall_const,
      List.nodup_cons]
  · have h_lem := @claims_nil_inv
    have h_lem_1 := @claims_cons_wrap_inv
    have h_lem_2 := @List.nodup_cons.{0}
    have h_lem_3 := @List.forall_mem_cons.{0}
    rename_i a a_1 a_2 a_3 a_4 a_5 a_6
    have fwd : ClaimsInv pid dex vault mkt (head :: tail) c :=
      claims_cons_wrap_inv head tail a a_1 a_2 a_3 a_4 a_5 a_6 @tail_ih
    simp_all only [forall_exists_index, and_imp, List.mem_cons, forall_eq_or_imp, List.not_mem_nil,
      imp_false, not_exists, not_and, forall_const, List.nodup_cons, implies_true]

private theorem claims_inv {pid dex vault mkt : Pubkey} :
    ∀ (todo : List Pubkey) {c : Chain},
      Exit.Ready c pid dex vault → MarketOf c pid dex mkt →
      (marketAt c mkt).status = STATUS_RESOLVED →
      (∀ p, PortfolioOf c pid dex p → (∃ l ∈ positions c p, l.market = mkt) → p ∈ todo) →
      (∀ p, PortfolioOf c pid dex p → ∀ l ∈ positions c p, l.market = mkt →
        l.side = SIDE_FLAT ∧ l.lockedMm = 0) →
      todo.Nodup → (∀ p ∈ todo, PortfolioOf c pid dex p) →
      ∃ n c', n ≤ todo.length ∧ Unsigned pid c n c' ∧
        Exit.Ready c' pid dex vault ∧ MarketOf c' pid dex mkt ∧
        (marketAt c' mkt).status = STATUS_RESOLVED ∧
        (∀ p, PortfolioOf c' pid dex p → ∀ l ∈ positions c' p, l.market ≠ mkt) ∧
        (marketAt c' mkt).resolvedNum = (marketAt c mkt).resolvedNum ∧
        (marketAt c' mkt).resolvedDen = (marketAt c mkt).resolvedDen ∧
        (∀ p ∈ todo, Headline.money c' p = Headline.money c p +
          Audit.Exit.gainKept c mkt p * (marketAt c mkt).resolvedNum.toNat /
            (marketAt c mkt).resolvedDen.toNat) ∧
        (∀ q, q ∉ todo → PortfolioOf c pid dex q → c'.acctOrEmpty q = c.acctOrEmpty q) ∧
        WayInv c c' pid dex := by
  intro todo
  intro c
  intro _
  intro _
  intro _
  intro _
  intro _
  intro _
  intro _
  have h_lem := @claims_inv_aux
  rename_i a a_1 a_2 a_3 a_4 a_5 a_6
  have fwd : ClaimsInv pid dex vault mkt todo c := claims_inv_aux todo a a_1 a_2 a_3 a_4 a_5 a_6
  simp_all only [forall_exists_index, and_imp, ClaimsInv, ne_eq, exists_and_left]

private theorem c2_non_holder_same {c c₁ c₂ : Chain} {pid dex : Pubkey}
    {holders : List Pubkey} (way0 : WayInv c c₁ pid dex) (way1 : WayInv c₁ c₂ pid dex)
    (pos1 : ∀ p, PortfolioOf c pid dex p → positions c₁ p = positions c p)
    (untouched : ∀ q, q ∉ holders → PortfolioOf c₁ pid dex q →
      c₂.acctOrEmpty q = c₁.acctOrEmpty q)
    (p : Pubkey) (np : p ∉ holders) (is2 : PortfolioOf c₂ pid dex p) :
    PortfolioOf c pid dex p ∧ positions c₂ p = positions c p := by
  have h_use := way0.portfolioIff
  have h_use_1 := way1.portfolioIff
  have h_use_2 := pos1
  have h_use_3 := untouched
  simp_all only [positions, ne_eq, decide_not, not_false_eq_true, implies_true, and_self]

private theorem c2_non_holder_covered {c c₁ c₂ : Chain} {pid dex mkt : Pubkey}
    {holders : List Pubkey} (all : Holders c pid dex mkt holders)
    (way0 : WayInv c c₁ pid dex) (way1 : WayInv c₁ c₂ pid dex)
    (untouched : ∀ q, q ∉ holders → PortfolioOf c₁ pid dex q →
      c₂.acctOrEmpty q = c₁.acctOrEmpty q)
    (p : Pubkey) (np : p ∉ holders) (is2 : PortfolioOf c₂ pid dex p)
    (l : Rec.Leg) (hl : l ∈ positions c₂ p) : l.market ≠ mkt := by
  have his1 : PortfolioOf c₁ pid dex p :=
    by
    have h_use := way1.portfolioIff
    simp_all only
  have his0 : PortfolioOf c pid dex p :=
    by
    have h_use := way0.portfolioIff
    have h_use_1 := his1
    have fwd : c₂.acctOrEmpty p = c₁.acctOrEmpty p := untouched p np his1
    simp_all only [not_false_eq_true]
  have hpos2 : positions c₂ p = positions c₁ p :=
    by
    have h_use := untouched p np his1
    simp_all only [positions, ne_eq, decide_not, not_false_eq_true, List.mem_filter, List.mem_map,
      List.mem_range, Bool.not_eq_eq_eq_not, Bool.not_true, decide_eq_false_iff_not]
  have h_use := way0.positionsSub p his0
  have h_use_1 := all.2.2
  have h_use_2 := hpos2
  have fwd : c₂.acctOrEmpty p = c₁.acctOrEmpty p := untouched p np his1
  simp_all only [forall_exists_index, and_imp, not_false_eq_true, ne_eq]
  have fwd : c₂.acctOrEmpty p = c₁.acctOrEmpty p := untouched p np his1
  have fwd_1 : ∃ (l_1 : Rec.Leg), l_1 ∈ positions c p ∧ l_1.market = l.market := h_use l hl
  simp_all only [not_false_eq_true]
  apply Not.intro
  intro a
  subst a
  (grind [])

private theorem c2_flat_and_covered {c c₁ c₂ : Chain} {pid dex mkt : Pubkey}
    {holders : List Pubkey} (all : Holders c pid dex mkt holders)
    (way0 : WayInv c c₁ pid dex) (way1 : WayInv c₁ c₂ pid dex)
    (freed : ∀ p ∈ holders, Exit.Freed c₂ mkt p)
    (untouched : ∀ q, q ∉ holders → PortfolioOf c₁ pid dex q →
      c₂.acctOrEmpty q = c₁.acctOrEmpty q) :
    (∀ p, PortfolioOf c₂ pid dex p → (∃ l ∈ positions c₂ p, l.market = mkt) → p ∈ holders) ∧
      (∀ p, PortfolioOf c₂ pid dex p → ∀ l ∈ positions c₂ p, l.market = mkt →
        l.side = SIDE_FLAT ∧ l.lockedMm = 0) := by
  have hcov :
    ∀ p, PortfolioOf c₂ pid dex p → (∃ l ∈ positions c₂ p, l.market = mkt) → p ∈ holders :=
    by
    intro p
    intro _
    intro _
    have h_use := c2_non_holder_covered all way0 way1 untouched
    have h_lem := @Classical.byContradiction
    rename_i a_1
    simp_all only [ne_eq, imp_false, Classical.not_not, implies_true]
    obtain ⟨w, h⟩ := a_1
    obtain ⟨left, right⟩ := h
    subst right
    (grind [])
  have hflat :
    ∀ p,
      PortfolioOf c₂ pid dex p →
        ∀ l ∈ positions c₂ p, l.market = mkt → l.side = SIDE_FLAT ∧ l.lockedMm = 0 :=
    by
    intro p
    intro _
    intro l
    intro _
    intro _
    have h_use :=
      (fun p hp l hl hm => freed p (hcov p hp (Exists.intro l (And.intro hl hm))) l hl hm)
    rename_i a_2
    subst a_2
    simp_all only [forall_exists_index, and_imp]
    (grind [])
  have h_use := hcov
  have h_use_1 := hflat
  simp_all only [implies_true, forall_exists_index, and_imp]
  (grind [])

private theorem resolve_after_facts {c₂ : Chain} {pid dex mkt : Pubkey}
    {holders : List Pubkey} (each2 : ∀ p ∈ holders, PortfolioOf c₂ pid dex p)
    (is2 : MarketOf c₂ pid dex mkt) (d : Audit.Resolve.ResolveCall) (atC : d.c = c₂)
    (is3 : MarketOf d.after pid dex mkt)
    (out : ∀ k, k ≠ mkt → d.after.acctOrEmpty k = c₂.acctOrEmpty k) :
    (∀ p, PortfolioOf d.after pid dex p →
      PortfolioOf c₂ pid dex p ∧ positions d.after p = positions c₂ p) ∧
      (∀ p ∈ holders, PortfolioOf d.after pid dex p) := by
  have hne2 : ∀ p, PortfolioOf c₂ pid dex p → p ≠ mkt :=
    by
    intro p
    intro _
    have h_use : ∀ {x_0 : Pubkey}, PortfolioOf c₂ pid dex x_0 → mkt ≠ x_0 := market_ne_portfolio is2
    rename_i a
    subst atC
    simp_all only [PortfolioOf, UInt64.toNat_add, UInt64.toNat_mul, Nat.reducePow, Nat.add_mod_mod,
      portfolioAt, ne_eq, and_imp]
    obtain ⟨left, right⟩ := a
    obtain ⟨left_1, right⟩ := right
    obtain ⟨left_2, right⟩ := right
    subst left right
    apply Not.intro
    intro a
    subst a
    (grind [PortfolioOf, portfolioAt, positions])
  have hne3 : ∀ p, PortfolioOf d.after pid dex p → p ≠ mkt :=
    by
    intro p
    intro _
    have h_use : ∀ {x_0 : Pubkey}, PortfolioOf (Attempt.after d) pid dex x_0 → mkt ≠ x_0 :=
      market_ne_portfolio is3
    rename_i a
    subst atC
    have fwd : mkt ≠ p := h_use a
    simp_all only [PortfolioOf, UInt64.toNat_add, UInt64.toNat_mul, Nat.reducePow, Nat.add_mod_mod,
      portfolioAt, ne_eq, and_imp, not_false_eq_true]
    obtain ⟨left, right⟩ := a
    obtain ⟨left_1, right⟩ := right
    obtain ⟨left_2, right⟩ := right
    subst left right
    apply Not.intro
    intro a
    subst a
    (grind [PortfolioOf, portfolioAt, positions])
  have h_use := hne2
  have h_use_1 := hne3
  have h_use_2 := out
  subst atC
  simp_all only [PortfolioOf, UInt64.toNat_add, UInt64.toNat_mul, Nat.reducePow, Nat.add_mod_mod,
    portfolioAt, ne_eq, and_imp, not_false_eq_true, implies_true, positions, decide_not, and_true]
  (grind [PortfolioOf, portfolioAt, positions])

private theorem release_paidOut_room1 {c c₁ : Chain} {pid mkt dex : Pubkey}
    {holders : List Pubkey} (each : ∀ p ∈ holders, PortfolioOf c pid dex p)
    (same1 : ∀ p, PortfolioOf c pid dex p → Exit.rawRise c₁ mkt p = Exit.rawRise c mkt p)
    (owed1 : (marketAt c₁ mkt).totalPosPnl = (marketAt c mkt).totalPosPnl)
    (room : NoGainCut c mkt holders) :
    NoGainCut c₁ mkt holders := by
  have hmap : holders.map (Exit.rawRise c₁ mkt) = holders.map (Exit.rawRise c mkt) :=
    by
    have h_use := same1
    have h_use_1 := each
    have h_lem := @List.map_congr_left.{0, 0}
    simp_all only [implies_true, NoGainCut, List.mem_filter, decide_eq_true_eq, and_imp,
      List.map_inj_left]
  have hsum :
    (List.map
          (fun p =>
            (((positions c₁ p).filter (·.market = mkt)).map fun l =>
                (Exit.rawResult (marketAt c₁ mkt) l).toNat).sum)
          holders).sum =
      (List.map
          (fun p =>
            (((positions c p).filter (·.market = mkt)).map fun l =>
                (Exit.rawResult (marketAt c mkt) l).toNat).sum)
          holders).sum :=
    by
    have h_use := congrArg List.sum hmap
    simp_all only [Exit.rawRise, NoGainCut, List.map_inj_left, implies_true]
    exact h_use
  have h_use := room
  have h_use_1 := owed1
  have h_use_2 := hsum
  simp_all only [NoGainCut, List.map_inj_left, implies_true]

private theorem gainKept_eq_of_acct_eq {c₃ c₂ : Chain} {mkt p : Pubkey}
    (h : c₃.acctOrEmpty p = c₂.acctOrEmpty p) :
    Audit.Exit.gainKept c₃ mkt p = Audit.Exit.gainKept c₂ mkt p := by
  have h_use := h
  simp_all only [Exit.gainKept, positions, ne_eq, decide_not, List.filter_filter]

private theorem nat_add_le_add_mid (a b c d : Nat) (h : a ≤ b + c) : a + d ≤ b + d + c := by
  have h_lem := @Nat.add_le_add_right
  have h_lem_1 := @Nat.add_right_comm
  simp_all only [Nat.add_le_add_iff_right, implies_true]

private theorem nat_add_le_add_mid_eq {a b c d e : Nat} (h1 : a ≤ b + c) (h2 : e = b + d) :
    a + d ≤ e + c := by
  have h_lem := @nat_add_le_add_mid
  subst h2
  simp_all only

private theorem release_paidOut_mem {c c₁ c₂ c₃ c₄ : Chain} {pid dex mkt : Pubkey}
    {holders : List Pubkey} (each : ∀ p ∈ holders, PortfolioOf c pid dex p)
    (same1 : ∀ p, PortfolioOf c pid dex p →
      Headline.money c₁ p = Headline.money c p ∧
        Audit.Exit.lossNow c₁ p = Audit.Exit.lossNow c p ∧
        Audit.Exit.gainNow c₁ mkt p = Audit.Exit.gainNow c mkt p ∧
        Exit.rawRise c₁ mkt p = Exit.rawRise c mkt p ∧
        Audit.Exit.gainKept c₁ mkt p = Audit.Exit.gainKept c mkt p)
    (money2 : ∀ p ∈ holders, Headline.money c₁ p ≤ Headline.money c₂ p + Audit.Exit.lossNow c₁ p)
    (gains2 : ∀ p ∈ holders, Audit.Exit.gainKept c₂ mkt p = Audit.Exit.gainNow c₁ mkt p)
    (num4 : (marketAt c₄ mkt).resolvedNum = (marketAt c₃ mkt).resolvedNum)
    (den4 : (marketAt c₄ mkt).resolvedDen = (marketAt c₃ mkt).resolvedDen)
    (paid4 : ∀ p ∈ holders, Headline.money c₄ p = Headline.money c₃ p +
      Audit.Exit.gainKept c₃ mkt p * (marketAt c₃ mkt).resolvedNum.toNat /
        (marketAt c₃ mkt).resolvedDen.toNat)
    (acct3 : ∀ p ∈ holders, c₃.acctOrEmpty p = c₂.acctOrEmpty p) :
    ∀ p ∈ holders,
      Headline.money c p + Audit.Exit.gainNow c mkt p * (marketAt c₄ mkt).resolvedNum.toNat /
        (marketAt c₄ mkt).resolvedDen.toNat ≤ Headline.money c₄ p + Audit.Exit.lossNow c p := by
  intro p
  intro _
  have hbefore : ∀ p ∈ holders, Headline.money c₃ p = Headline.money c₂ p :=
    by
    intro p
    intro _
    have h_use := acct3
    rename_i p_1 a a_1
    have fwd : c₃.acctOrEmpty p_1 = c₂.acctOrEmpty p_1 := acct3 p_1 a
    have fwd_1 : c₃.acctOrEmpty p = c₂.acctOrEmpty p := acct3 p a_1
    have fwd_2 : PortfolioOf c pid dex p_1 := each p_1 a
    have fwd_3 : PortfolioOf c pid dex p := each p a_1
    have fwd_4 : Exit.gainKept c₂ mkt p = Exit.gainNow c₁ mkt p := gains2 p a_1
    have fwd_5 : Exit.gainKept c₂ mkt p_1 = Exit.gainNow c₁ mkt p_1 := gains2 p_1 a
    have fwd_6 : Headline.money c₁ p_1 ≤ Headline.money c₂ p_1 + Exit.lossNow c₁ p_1 := money2 p_1 a
    have fwd_7 : Headline.money c₁ p ≤ Headline.money c₂ p + Exit.lossNow c₁ p := money2 p a_1
    have fwd_8 :
      Headline.money c₄ p_1 =
        Headline.money c₃ p_1 +
          Exit.gainKept c₃ mkt p_1 * (marketAt c₃ mkt).resolvedNum.toNat /
            (marketAt c₃ mkt).resolvedDen.toNat :=
      paid4 p_1 a
    have fwd_9 :
      Headline.money c₄ p =
        Headline.money c₃ p +
          Exit.gainKept c₃ mkt p * (marketAt c₃ mkt).resolvedNum.toNat /
            (marketAt c₃ mkt).resolvedDen.toNat :=
      paid4 p a_1
    have fwd_10 :
      Headline.money c₁ p = Headline.money c p ∧
        Exit.lossNow c₁ p = Exit.lossNow c p ∧
          Exit.gainNow c₁ mkt p = Exit.gainNow c mkt p ∧
            Exit.rawRise c₁ mkt p = Exit.rawRise c mkt p ∧
              Exit.gainKept c₁ mkt p = Exit.gainKept c mkt p :=
      same1 p fwd_3
    have fwd_11 :
      Headline.money c₁ p_1 = Headline.money c p_1 ∧
        Exit.lossNow c₁ p_1 = Exit.lossNow c p_1 ∧
          Exit.gainNow c₁ mkt p_1 = Exit.gainNow c mkt p_1 ∧
            Exit.rawRise c₁ mkt p_1 = Exit.rawRise c mkt p_1 ∧
              Exit.gainKept c₁ mkt p_1 = Exit.gainKept c mkt p_1 :=
      same1 p_1 fwd_2
    simp_all only [Headline.money, portfolioAt, implies_true, Nat.add_left_cancel_iff, and_self]
  have hgain : ∀ p ∈ holders, Audit.Exit.gainKept c₃ mkt p = Audit.Exit.gainNow c mkt p :=
    by
    intro p
    intro _
    have h_use := acct3
    have h_use_1 := gains2
    have h_use_2 := same1
    have h_use_3 := each
    have h_lem := @gainKept_eq_of_acct_eq
    rename_i p_1 a a_1
    have fwd : c₃.acctOrEmpty p = c₂.acctOrEmpty p := acct3 p a_1
    have fwd_1 : c₃.acctOrEmpty p_1 = c₂.acctOrEmpty p_1 := acct3 p_1 a
    have fwd_2 : PortfolioOf c pid dex p_1 := each p_1 a
    have fwd_3 : PortfolioOf c pid dex p := each p a_1
    have fwd_4 : Exit.gainKept c₂ mkt p = Exit.gainNow c₁ mkt p := gains2 p a_1
    have fwd_5 : Exit.gainKept c₂ mkt p_1 = Exit.gainNow c₁ mkt p_1 := gains2 p_1 a
    have fwd_6 : Headline.money c₃ p_1 = Headline.money c₂ p_1 := hbefore p_1 a
    have fwd_7 : Headline.money c₃ p = Headline.money c₂ p := hbefore p a_1
    have fwd_8 : Headline.money c₁ p ≤ Headline.money c₂ p + Exit.lossNow c₁ p := money2 p a_1
    have fwd_9 : Headline.money c₁ p_1 ≤ Headline.money c₂ p_1 + Exit.lossNow c₁ p_1 := money2 p_1 a
    have fwd_10 :
      Headline.money c₄ p_1 =
        Headline.money c₃ p_1 +
          Exit.gainKept c₃ mkt p_1 * (marketAt c₃ mkt).resolvedNum.toNat /
            (marketAt c₃ mkt).resolvedDen.toNat :=
      paid4 p_1 a
    have fwd_11 :
      Headline.money c₄ p =
        Headline.money c₃ p +
          Exit.gainKept c₃ mkt p * (marketAt c₃ mkt).resolvedNum.toNat /
            (marketAt c₃ mkt).resolvedDen.toNat :=
      paid4 p a_1
    have fwd_12 :
      Headline.money c₁ p = Headline.money c p ∧
        Exit.lossNow c₁ p = Exit.lossNow c p ∧
          Exit.gainNow c₁ mkt p = Exit.gainNow c mkt p ∧
            Exit.rawRise c₁ mkt p = Exit.rawRise c mkt p ∧
              Exit.gainKept c₁ mkt p = Exit.gainKept c mkt p :=
      same1 p fwd_3
    have fwd_13 :
      Headline.money c₁ p_1 = Headline.money c p_1 ∧
        Exit.lossNow c₁ p_1 = Exit.lossNow c p_1 ∧
          Exit.gainNow c₁ mkt p_1 = Exit.gainNow c mkt p_1 ∧
            Exit.rawRise c₁ mkt p_1 = Exit.rawRise c mkt p_1 ∧
              Exit.gainKept c₁ mkt p_1 = Exit.gainKept c mkt p_1 :=
      same1 p_1 fwd_2
    have fwd_14 : Exit.gainKept c₃ mkt p = Exit.gainKept c₂ mkt p := gainKept_eq_of_acct_eq fwd
    have fwd_15 : Exit.gainKept c₃ p_1 p_1 = Exit.gainKept c₂ p_1 p_1 :=
      gainKept_eq_of_acct_eq fwd_1
    have fwd_16 : Exit.gainKept c₃ dex p = Exit.gainKept c₂ dex p := gainKept_eq_of_acct_eq fwd
    have fwd_17 : Exit.gainKept c₃ dex p_1 = Exit.gainKept c₂ dex p_1 :=
      gainKept_eq_of_acct_eq fwd_1
    have fwd_18 : Exit.gainKept c₃ p p_1 = Exit.gainKept c₂ p p_1 := gainKept_eq_of_acct_eq fwd_1
    have fwd_19 : Exit.gainKept c₃ p p = Exit.gainKept c₂ p p := gainKept_eq_of_acct_eq fwd
    have fwd_20 : Exit.gainKept c₃ pid p_1 = Exit.gainKept c₂ pid p_1 :=
      gainKept_eq_of_acct_eq fwd_1
    have fwd_21 : Exit.gainKept c₃ p_1 p = Exit.gainKept c₂ p_1 p := gainKept_eq_of_acct_eq fwd
    have fwd_22 : Exit.gainKept c₃ pid p = Exit.gainKept c₂ pid p := gainKept_eq_of_acct_eq fwd
    have fwd_23 : Exit.gainKept c₃ mkt p_1 = Exit.gainKept c₂ mkt p_1 :=
      gainKept_eq_of_acct_eq fwd_1
    simp_all only [implies_true, and_self, Nat.add_left_cancel_iff]
  have hlow : ∀ p ∈ holders, Headline.money c p ≤ Headline.money c₂ p + Audit.Exit.lossNow c p :=
    by
    intro p
    intro _
    have h_use := each
    have h_use_1 := same1
    have h_use_2 := money2
    rename_i p_1 a a_1
    have fwd : c₃.acctOrEmpty p_1 = c₂.acctOrEmpty p_1 := acct3 p_1 a
    have fwd_1 : c₃.acctOrEmpty p = c₂.acctOrEmpty p := acct3 p a_1
    have fwd_2 : PortfolioOf c pid dex p_1 := each p_1 a
    have fwd_3 : PortfolioOf c pid dex p := each p a_1
    have fwd_4 : Exit.gainKept c₂ mkt p = Exit.gainNow c₁ mkt p := gains2 p a_1
    have fwd_5 : Exit.gainKept c₂ mkt p_1 = Exit.gainNow c₁ mkt p_1 := gains2 p_1 a
    have fwd_6 : Headline.money c₃ p_1 = Headline.money c₂ p_1 := hbefore p_1 a
    have fwd_7 : Headline.money c₃ p = Headline.money c₂ p := hbefore p a_1
    have fwd_8 : Exit.gainKept c₃ mkt p_1 = Exit.gainNow c mkt p_1 := hgain p_1 a
    have fwd_9 : Exit.gainKept c₃ mkt p = Exit.gainNow c mkt p := hgain p a_1
    have fwd_10 : Headline.money c₁ p_1 ≤ Headline.money c₂ p_1 + Exit.lossNow c₁ p_1 :=
      money2 p_1 a
    have fwd_11 : Headline.money c₁ p ≤ Headline.money c₂ p + Exit.lossNow c₁ p := money2 p a_1
    have fwd_12 :
      Headline.money c₄ p_1 =
        Headline.money c₃ p_1 +
          Exit.gainKept c₃ mkt p_1 * (marketAt c₃ mkt).resolvedNum.toNat /
            (marketAt c₃ mkt).resolvedDen.toNat :=
      paid4 p_1 a
    have fwd_13 :
      Headline.money c₄ p =
        Headline.money c₃ p +
          Exit.gainKept c₃ mkt p * (marketAt c₃ mkt).resolvedNum.toNat /
            (marketAt c₃ mkt).resolvedDen.toNat :=
      paid4 p a_1
    have fwd_14 :
      Headline.money c₁ p = Headline.money c p ∧
        Exit.lossNow c₁ p = Exit.lossNow c p ∧
          Exit.gainNow c₁ mkt p = Exit.gainNow c mkt p ∧
            Exit.rawRise c₁ mkt p = Exit.rawRise c mkt p ∧
              Exit.gainKept c₁ mkt p = Exit.gainKept c mkt p :=
      same1 p fwd_3
    have fwd_15 :
      Headline.money c₁ p_1 = Headline.money c p_1 ∧
        Exit.lossNow c₁ p_1 = Exit.lossNow c p_1 ∧
          Exit.gainNow c₁ mkt p_1 = Exit.gainNow c mkt p_1 ∧
            Exit.rawRise c₁ mkt p_1 = Exit.rawRise c mkt p_1 ∧
              Exit.gainKept c₁ mkt p_1 = Exit.gainKept c mkt p_1 :=
      same1 p_1 fwd_2
    simp_all only [implies_true, and_self, Nat.add_left_cancel_iff]
  have hnow :
    ∀ p ∈ holders,
      Headline.money c₄ p =
        Headline.money c₂ p +
          Audit.Exit.gainNow c mkt p * (marketAt c₄ mkt).resolvedNum.toNat /
            (marketAt c₄ mkt).resolvedDen.toNat :=
    by
    intro p
    intro _
    have h_use := hbefore
    have h_use_1 := hgain
    have h_use_2 := paid4
    have h_use_3 := num4
    have h_use_4 := den4
    rename_i p_1 a a_1
    have fwd : c₃.acctOrEmpty p = c₂.acctOrEmpty p := acct3 p a_1
    have fwd_1 : c₃.acctOrEmpty p_1 = c₂.acctOrEmpty p_1 := acct3 p_1 a
    have fwd_2 : PortfolioOf c pid dex p_1 := each p_1 a
    have fwd_3 : PortfolioOf c pid dex p := each p a_1
    have fwd_4 : Exit.gainKept c₂ mkt p = Exit.gainNow c₁ mkt p := gains2 p a_1
    have fwd_5 : Exit.gainKept c₂ mkt p_1 = Exit.gainNow c₁ mkt p_1 := gains2 p_1 a
    have fwd_6 : Headline.money c₃ p_1 = Headline.money c₂ p_1 := hbefore p_1 a
    have fwd_7 : Headline.money c₃ p = Headline.money c₂ p := hbefore p a_1
    have fwd_8 : Exit.gainKept c₃ mkt p_1 = Exit.gainNow c mkt p_1 := hgain p_1 a
    have fwd_9 : Exit.gainKept c₃ mkt p = Exit.gainNow c mkt p := hgain p a_1
    have fwd_10 : Headline.money c p ≤ Headline.money c₂ p + Exit.lossNow c p := hlow p a_1
    have fwd_11 : Headline.money c p_1 ≤ Headline.money c₂ p_1 + Exit.lossNow c p_1 := hlow p_1 a
    have fwd_12 : Headline.money c₁ p ≤ Headline.money c₂ p + Exit.lossNow c₁ p := money2 p a_1
    have fwd_13 : Headline.money c₁ p_1 ≤ Headline.money c₂ p_1 + Exit.lossNow c₁ p_1 :=
      money2 p_1 a
    have fwd_14 :
      Headline.money c₄ p_1 =
        Headline.money c₃ p_1 +
          Exit.gainKept c₃ mkt p_1 * (marketAt c₃ mkt).resolvedNum.toNat /
            (marketAt c₃ mkt).resolvedDen.toNat :=
      paid4 p_1 a
    have fwd_15 :
      Headline.money c₄ p =
        Headline.money c₃ p +
          Exit.gainKept c₃ mkt p * (marketAt c₃ mkt).resolvedNum.toNat /
            (marketAt c₃ mkt).resolvedDen.toNat :=
      paid4 p a_1
    have fwd_16 :
      Headline.money c₁ p = Headline.money c p ∧
        Exit.lossNow c₁ p = Exit.lossNow c p ∧
          Exit.gainNow c₁ mkt p = Exit.gainNow c mkt p ∧
            Exit.rawRise c₁ mkt p = Exit.rawRise c mkt p ∧
              Exit.gainKept c₁ mkt p = Exit.gainKept c mkt p :=
      same1 p fwd_3
    have fwd_17 :
      Headline.money c₁ p_1 = Headline.money c p_1 ∧
        Exit.lossNow c₁ p_1 = Exit.lossNow c p_1 ∧
          Exit.gainNow c₁ mkt p_1 = Exit.gainNow c mkt p_1 ∧
            Exit.rawRise c₁ mkt p_1 = Exit.rawRise c mkt p_1 ∧
              Exit.gainKept c₁ mkt p_1 = Exit.gainKept c mkt p_1 :=
      same1 p_1 fwd_2
    simp_all only [implies_true, Nat.add_left_cancel_iff, and_self]
  have h_use := (fun p hp => nat_add_le_add_mid_eq (hlow p hp) (hnow p hp))
  rename_i a
  have fwd : c₃.acctOrEmpty p = c₂.acctOrEmpty p := acct3 p a
  have fwd_1 : PortfolioOf c pid dex p := each p a
  have fwd_2 : Exit.gainKept c₂ mkt p = Exit.gainNow c₁ mkt p := gains2 p a
  have fwd_3 : Headline.money c₃ p = Headline.money c₂ p := hbefore p a
  have fwd_4 : Exit.gainKept c₃ mkt p = Exit.gainNow c mkt p := hgain p a
  have fwd_5 : Headline.money c p ≤ Headline.money c₂ p + Exit.lossNow c p := hlow p a
  have fwd_6 :
    Headline.money c₄ p =
      Headline.money c₂ p +
        Exit.gainNow c mkt p * (marketAt c₄ mkt).resolvedNum.toNat /
          (marketAt c₄ mkt).resolvedDen.toNat :=
    hnow p a
  have fwd_7 : Headline.money c₁ p ≤ Headline.money c₂ p + Exit.lossNow c₁ p := money2 p a
  have fwd_8 :
    Headline.money c₄ p =
      Headline.money c₃ p +
        Exit.gainKept c₃ mkt p * (marketAt c₃ mkt).resolvedNum.toNat /
          (marketAt c₃ mkt).resolvedDen.toNat :=
    paid4 p a
  have fwd_9 :
    Headline.money c₁ p = Headline.money c p ∧
      Exit.lossNow c₁ p = Exit.lossNow c p ∧
        Exit.gainNow c₁ mkt p = Exit.gainNow c mkt p ∧
          Exit.rawRise c₁ mkt p = Exit.rawRise c mkt p ∧
            Exit.gainKept c₁ mkt p = Exit.gainKept c mkt p :=
    same1 p fwd_1
  have fwd_10 :
    Headline.money c p +
        Exit.gainNow c mkt p * (marketAt c₄ mkt).resolvedNum.toNat /
          (marketAt c₄ mkt).resolvedDen.toNat ≤
      Headline.money c₄ p + Exit.lossNow c p :=
    h_use p a
  simp_all only [implies_true, Nat.add_left_cancel_iff, and_self]

private theorem release_paidOut {c c₁ c₂ c₃ c₄ : Chain} {pid dex mkt : Pubkey}
    {holders : List Pubkey} (each : ∀ p ∈ holders, PortfolioOf c pid dex p)
    (same1 : ∀ p, PortfolioOf c pid dex p →
      Headline.money c₁ p = Headline.money c p ∧
        Audit.Exit.lossNow c₁ p = Audit.Exit.lossNow c p ∧
        Audit.Exit.gainNow c₁ mkt p = Audit.Exit.gainNow c mkt p ∧
        Exit.rawRise c₁ mkt p = Exit.rawRise c mkt p ∧
        Audit.Exit.gainKept c₁ mkt p = Audit.Exit.gainKept c mkt p)
    (owed1 : (marketAt c₁ mkt).totalPosPnl = (marketAt c mkt).totalPosPnl)
    (pool1 : (marketAt c₁ mkt).realizedPool = (marketAt c mkt).realizedPool)
    (money2 : ∀ p ∈ holders, Headline.money c₁ p ≤ Headline.money c₂ p + Audit.Exit.lossNow c₁ p)
    (gains2 : NoGainCut c₁ mkt holders →
      ∀ p ∈ holders, Audit.Exit.gainKept c₂ mkt p = Audit.Exit.gainNow c₁ mkt p)
    (pool2 : (marketAt c₁ mkt).realizedPool.toNat ≤ (marketAt c₂ mkt).realizedPool.toNat)
    (owed2 : NoGainCut c₁ mkt holders →
      (marketAt c₂ mkt).totalPosPnl.toNat + (holders.map (Audit.Exit.gainKept c₁ mkt)).sum =
        (marketAt c₁ mkt).totalPosPnl.toNat + (holders.map (Audit.Exit.gainNow c₁ mkt)).sum)
    (ratio : (marketAt c₃ mkt).resolvedNum ≤ (marketAt c₃ mkt).resolvedDen)
    (fixed : (marketAt c₃ mkt).resolvedNum = min (marketAt c₂ mkt).realizedPool (marketAt c₂ mkt).totalPosPnl ∧
      (marketAt c₃ mkt).resolvedDen = (marketAt c₂ mkt).totalPosPnl)
    (num4 : (marketAt c₄ mkt).resolvedNum = (marketAt c₃ mkt).resolvedNum)
    (den4 : (marketAt c₄ mkt).resolvedDen = (marketAt c₃ mkt).resolvedDen)
    (paid4 : ∀ p ∈ holders, Headline.money c₄ p = Headline.money c₃ p +
      Audit.Exit.gainKept c₃ mkt p * (marketAt c₃ mkt).resolvedNum.toNat /
        (marketAt c₃ mkt).resolvedDen.toNat)
    (acct3 : ∀ p ∈ holders, c₃.acctOrEmpty p = c₂.acctOrEmpty p)
    (room : NoGainCut c mkt holders) :
    PaidOut c c₄ mkt holders := by
  have hroom1 : NoGainCut c₁ mkt holders :=
    by
    have h_use := release_paidOut_room1 each (fun p hp => (same1 p hp).2.2.2.1) owed1 room
    have fwd :
      (marketAt c₂ mkt).totalPosPnl.toNat + (List.map (Exit.gainKept c₁ mkt) holders).sum =
        (marketAt c₁ mkt).totalPosPnl.toNat + (List.map (Exit.gainNow c₁ mkt) holders).sum :=
      owed2 h_use
    simp_all only [forall_const, Nat.add_left_cancel_iff, imp_self]
  have hkept_eq :
    holders.map (Audit.Exit.gainKept c₁ mkt) = holders.map (Audit.Exit.gainKept c mkt) :=
    by
    have h_use := same1
    have h_use_1 := each
    have h_lem := @List.map_congr_left.{0, 0}
    have fwd :
      (marketAt c₂ mkt).totalPosPnl.toNat + (List.map (Exit.gainKept c₁ mkt) holders).sum =
        (marketAt c₁ mkt).totalPosPnl.toNat + (List.map (Exit.gainNow c₁ mkt) holders).sum :=
      owed2 hroom1
    have fwd_1 : List.map c₃.acctOrEmpty holders = List.map c₂.acctOrEmpty holders :=
      List.map_congr_left acct3
    have fwd_2 :
      List.map (Headline.money c₄) holders =
        List.map
          (fun (a : Pubkey) =>
            Headline.money c₃ a +
              Exit.gainKept c₃ mkt a * (marketAt c₃ mkt).resolvedNum.toNat /
                (marketAt c₃ mkt).resolvedDen.toNat)
          holders :=
      List.map_congr_left paid4
    simp_all only [implies_true, and_self, forall_const, Nat.add_left_cancel_iff, imp_self,
      List.map_inj_left, List.map_congr_left]
  have hgain_eq :
    holders.map (Audit.Exit.gainNow c₁ mkt) = holders.map (Audit.Exit.gainNow c mkt) :=
    by
    have h_use := same1
    have h_use_1 := each
    have h_lem := @List.map_congr_left.{0, 0}
    have fwd :
      (marketAt c₂ mkt).totalPosPnl.toNat + (List.map (Exit.gainKept c₁ mkt) holders).sum =
        (marketAt c₁ mkt).totalPosPnl.toNat + (List.map (Exit.gainNow c₁ mkt) holders).sum :=
      owed2 hroom1
    have fwd_1 : List.map c₃.acctOrEmpty holders = List.map c₂.acctOrEmpty holders :=
      List.map_congr_left acct3
    have fwd_2 :
      List.map (Headline.money c₄) holders =
        List.map
          (fun (a : Pubkey) =>
            Headline.money c₃ a +
              Exit.gainKept c₃ mkt a * (marketAt c₃ mkt).resolvedNum.toNat /
                (marketAt c₃ mkt).resolvedDen.toNat)
          holders :=
      List.map_congr_left paid4
    simp_all only [implies_true, and_self, forall_const, List.map_inj_left, List.map_congr_left,
      Nat.add_left_cancel_iff]
  have hden : (marketAt c₄ mkt).resolvedDen.toNat = Audit.Exit.owedThen c mkt holders :=
    by
    have h_use := den4
    have h_use_1 := fixed.2
    have h_use_2 := owed2 hroom1
    have h_use_3 := hkept_eq
    have h_use_4 := hgain_eq
    have h_use_5 := owed1
    simp_all only [forall_const, and_true, Nat.add_left_cancel_iff, List.map_inj_left, implies_true,
      Exit.owedThen]
    (omega)
  have hnum :
    min (marketAt c mkt).realizedPool.toNat (Audit.Exit.owedThen c mkt holders) ≤
      (marketAt c₄ mkt).resolvedNum.toNat :=
    by
    have h_use := num4
    have h_use_1 := den4
    have h_use_2 := fixed.1
    have h_use_3 := fixed.2
    have h_use_4 := pool1
    have h_use_5 := pool2
    have h_use_6 := hden
    have h_lem := @UInt64.min_def
    have h_lem_1 := @Nat.min_le_right
    have fwd :
      (marketAt c₂ mkt).totalPosPnl.toNat + (List.map (Exit.gainKept c₁ mkt) holders).sum =
        (marketAt c₁ mkt).totalPosPnl.toNat + (List.map (Exit.gainNow c₁ mkt) holders).sum :=
      owed2 hroom1
    simp_all only [forall_const, and_self, List.map_inj_left, implies_true, ge_iff_le,
      Nat.add_left_cancel_iff]
    (grind [UInt64.min_def, Nat.min_le_right, Audit.Exit.PaidOut])
  have hmem :
    ∀ p ∈ holders,
      Headline.money c p +
          Audit.Exit.gainNow c mkt p * (marketAt c₄ mkt).resolvedNum.toNat /
            (marketAt c₄ mkt).resolvedDen.toNat ≤
        Headline.money c₄ p + Audit.Exit.lossNow c p :=
    by
    intro p
    intro _
    have h_use := release_paidOut_mem each same1 money2 (gains2 hroom1) num4 den4 paid4 acct3
    rename_i a
    have fwd : c₃.acctOrEmpty p = c₂.acctOrEmpty p := acct3 p a
    have fwd_1 : PortfolioOf c pid dex p := each p a
    have fwd_2 : Exit.gainKept c₂ mkt p = Exit.gainNow c₁ mkt p := gains2 hroom1 p a
    have fwd_3 : Headline.money c₁ p ≤ Headline.money c₂ p + Exit.lossNow c₁ p := money2 p a
    have fwd_4 :
      (marketAt c₂ mkt).totalPosPnl.toNat + (List.map (Exit.gainKept c₁ mkt) holders).sum =
        (marketAt c₁ mkt).totalPosPnl.toNat + (List.map (Exit.gainNow c₁ mkt) holders).sum :=
      owed2 hroom1
    have fwd_5 :
      Headline.money c₄ p =
        Headline.money c₃ p +
          Exit.gainKept c₃ mkt p * (marketAt c₃ mkt).resolvedNum.toNat /
            (marketAt c₃ mkt).resolvedDen.toNat :=
      paid4 p a
    have fwd_6 :
      Headline.money c₁ p = Headline.money c p ∧
        Exit.lossNow c₁ p = Exit.lossNow c p ∧
          Exit.gainNow c₁ mkt p = Exit.gainNow c mkt p ∧
            Exit.rawRise c₁ mkt p = Exit.rawRise c mkt p ∧
              Exit.gainKept c₁ mkt p = Exit.gainKept c mkt p :=
      same1 p fwd_1
    have fwd_7 :
      Headline.money c p +
          Exit.gainNow c mkt p * (marketAt c₄ mkt).resolvedNum.toNat /
            (marketAt c₄ mkt).resolvedDen.toNat ≤
        Headline.money c₄ p + Exit.lossNow c p :=
      h_use p a
    simp_all only [forall_const, List.map_inj_left, implies_true, Nat.add_left_cancel_iff, and_self]
  have h_use := hden
  have h_use_1 := hnum
  have h_use_2 := num4
  have h_use_3 := den4
  have h_use_4 := ratio
  have h_use_5 := hmem
  have fwd :
    (marketAt c₂ mkt).totalPosPnl.toNat + (List.map (Exit.gainKept c₁ mkt) holders).sum =
      (marketAt c₁ mkt).totalPosPnl.toNat + (List.map (Exit.gainNow c₁ mkt) holders).sum :=
    owed2 hroom1
  simp_all only [forall_const, List.map_inj_left, implies_true, PaidOut, and_self]

private theorem release_assemble {dep : Deployment} {c c₁ c₂ c₃ c₄ : Chain}
    {dex mkt : Pubkey} {holders : List Pubkey} {n0 n1 n2 : Nat}
    (pay : Payable c dep.progId dex (vaultOf c dex))
    (all : Holders c dep.progId dex mkt holders)
    (here : ∀ p ∈ holders, ∀ l ∈ positions c p, l.market = mkt)
    (hn0 : n0 ≤ 1) (hn1 : n1 ≤ 2 * holders.length) (hn2 : n2 ≤ holders.length)
    (path0 : ∀ m c', Unsigned dep.progId c₁ m c' → Unsigned dep.progId c (n0 + m) c')
    (path1 : ∀ m c', Unsigned dep.progId c₂ m c' → Unsigned dep.progId c₁ (n1 + m) c')
    (d : Audit.Resolve.ResolveCall) (atC : d.c = c₂) (atPid : d.pid = dep.progId)
    (nobody : d.sg = []) (ok : d.ok) (atAfter : d.after = c₃)
    (run2 : Unsigned dep.progId c₃ n2 c₄)
    (ready4 : Exit.Ready c₄ dep.progId dex (vaultOf c dex))
    (is4 : MarketOf c₄ dep.progId dex mkt)
    (resolved4 : (marketAt c₄ mkt).status = STATUS_RESOLVED)
    (gone4 : ∀ p, PortfolioOf c₄ dep.progId dex p → ∀ l ∈ positions c₄ p, l.market ≠ mkt)
    (way0 : WayInv c c₁ dep.progId dex) (way1 : WayInv c₁ c₂ dep.progId dex)
    (way2 : WayInv c₂ c₃ dep.progId dex) (way3 : WayInv c₃ c₄ dep.progId dex)
    (hp : NoGainCut c mkt holders → PaidOut c c₄ mkt holders) :
    ∃ calls c', calls ≤ 2 + 3 * holders.length ∧ Unsigned dep.progId c calls c' ∧
      Released c' dep.progId dex mkt ∧ (NoGainCut c mkt holders → PaidOut c c' mkt holders) ∧
      Payable c' dep.progId dex (vaultOf c dex) ∧ c'.slot = c.slot ∧
      (∀ p ∈ holders, PortfolioOf c' dep.progId dex p ∧ positions c' p = [] ∧
        (portfolioAt c' p).owner = (portfolioAt c p).owner) ∧
      ∀ k, ¬ MarketOf c dep.progId dex k → ¬ PortfolioOf c dep.progId dex k →
        c'.acctOrEmpty k = c.acctOrEmpty k := by
  have hway : WayInv c c₄ dep.progId dex :=
    by
    have h_use := WayInv.trans (WayInv.trans way0 way1) (WayInv.trans way2 way3)
    subst atC atAfter
    simp_all only [ne_eq]
  have hstep : Unsigned dep.progId c₂ (1 + n2) c₄ :=
    by
    have h_use :
      ∀ {x_0 : Nat} {x_1 : Chain},
        Unsigned d.pid (Attempt.after d) x_0 x_1 → Unsigned d.pid d.c (x_0 + 1) x_1 :=
      Exit.of_call Percolator.Core.itself d nobody ok
    have h_use_1 := atC
    have h_use_2 := atPid
    have h_use_3 := atAfter
    have h_use_4 := run2
    have h_lem := @Nat.add_comm
    subst atC atAfter
    simp_all only [ne_eq]
  have hrun : Unsigned dep.progId c (n0 + (n1 + (1 + n2))) c₄ :=
    by
    have h_use := path0
    have h_use_1 := path1
    have h_use_2 := hstep
    subst atC atAfter
    simp_all only [implies_true, ne_eq]
  have hrel : Released c₄ dep.progId dex mkt :=
    by
    have h_use := is4
    have h_use_1 := resolved4
    have h_use_2 := gone4
    subst atC atAfter
    simp_all only [ne_eq, Released, true_and]
    intro p a l a_1
    have fwd : ¬l.market = mkt := gone4 p a l a_1
    simp_all only [not_false_eq_true]
  have hpay : Payable c₄ dep.progId dex (vaultOf c dex) :=
    by
    have h_use := wayInv_payable pay ready4 hway
    subst atC atAfter
    simp_all only [ne_eq]
  have hpos : ∀ p ∈ holders, positions c₄ p = [] :=
    by
    intro p
    intro _
    have h_use := (fun p hp => wayInv_positions_empty hway (all.2.1 p hp) (here p hp) hrel)
    rename_i a
    subst atC atAfter
    have fwd : positions c₄ p = [] := h_use p a
    simp_all only [ne_eq]
  have hhold :
    ∀ p ∈ holders,
      PortfolioOf c₄ dep.progId dex p ∧
        positions c₄ p = [] ∧ (portfolioAt c₄ p).owner = (portfolioAt c p).owner :=
    by
    intro p
    intro _
    have h_use := all.2.1
    have h_use_1 := hway.portfolioIff
    have h_use_2 := hpos
    have h_use_3 := hway.owners
    rename_i a
    subst atC atAfter
    have fwd : positions c₄ p = [] := hpos p a
    have fwd_1 : PortfolioOf c dep.progId dex p := h_use p a
    have fwd_2 : (portfolioAt c₄ p).owner = (portfolioAt c p).owner := h_use_3 p fwd_1
    simp_all only [ne_eq, implies_true, and_self]
  have h_use := hrun
  have h_use_1 := hrel
  have h_use_2 := hpay
  have h_use_3 := hway.slot
  have h_use_4 := hhold
  have h_use_5 := hway.untouched
  subst atC atAfter
  simp_all only [ne_eq, implies_true, and_self, exists_and_left]
  (grind [])

private theorem release_with_d {dep : Deployment} {c c₁ c₂ : Chain}
    {dex mkt : Pubkey} {holders : List Pubkey} {n0 n1 : Nat}
    (pay : Payable c dep.progId dex (vaultOf c dex))
    (all : Holders c dep.progId dex mkt holders)
    (here : ∀ p ∈ holders, ∀ l ∈ positions c p, l.market = mkt)
    (hn0 : n0 ≤ 1) (hn1 : n1 ≤ 2 * holders.length)
    (path0 : ∀ m c', Unsigned dep.progId c₁ m c' → Unsigned dep.progId c (n0 + m) c')
    (path1 : ∀ m c', Unsigned dep.progId c₂ m c' → Unsigned dep.progId c₁ (n1 + m) c')
    (way0 : WayInv c c₁ dep.progId dex) (way1 : WayInv c₁ c₂ dep.progId dex)
    (each2 : ∀ p ∈ holders, PortfolioOf c₂ dep.progId dex p)
    (is2 : MarketOf c₂ dep.progId dex mkt)
    (same1 : ∀ p, PortfolioOf c dep.progId dex p →
      Headline.money c₁ p = Headline.money c p ∧
        Audit.Exit.lossNow c₁ p = Audit.Exit.lossNow c p ∧
        Audit.Exit.gainNow c₁ mkt p = Audit.Exit.gainNow c mkt p ∧
        Exit.rawRise c₁ mkt p = Exit.rawRise c mkt p ∧
        Audit.Exit.gainKept c₁ mkt p = Audit.Exit.gainKept c mkt p)
    (owed1 : (marketAt c₁ mkt).totalPosPnl = (marketAt c mkt).totalPosPnl)
    (pool1 : (marketAt c₁ mkt).realizedPool = (marketAt c mkt).realizedPool)
    (money2 : ∀ p ∈ holders, Headline.money c₁ p ≤ Headline.money c₂ p + Audit.Exit.lossNow c₁ p)
    (gains2 : NoGainCut c₁ mkt holders →
      ∀ p ∈ holders, Audit.Exit.gainKept c₂ mkt p = Audit.Exit.gainNow c₁ mkt p)
    (pool2 : (marketAt c₁ mkt).realizedPool.toNat ≤ (marketAt c₂ mkt).realizedPool.toNat)
    (owed2 : NoGainCut c₁ mkt holders →
      (marketAt c₂ mkt).totalPosPnl.toNat + (holders.map (Audit.Exit.gainKept c₁ mkt)).sum =
        (marketAt c₁ mkt).totalPosPnl.toNat + (holders.map (Audit.Exit.gainNow c₁ mkt)).sum)
    (covered2 : ∀ p, PortfolioOf c₂ dep.progId dex p →
      (∃ l ∈ positions c₂ p, l.market = mkt) → p ∈ holders)
    (flat2 : ∀ p, PortfolioOf c₂ dep.progId dex p → ∀ l ∈ positions c₂ p, l.market = mkt →
      l.side = SIDE_FLAT ∧ l.lockedMm = 0)
    (d : Audit.Resolve.ResolveCall) (atC : d.c = c₂) (atPid : d.pid = dep.progId)
    (nobody : d.sg = []) (ok : d.ok)
    (ready3 : Exit.Ready d.after dep.progId dex (vaultOf c dex))
    (is3 : MarketOf d.after dep.progId dex mkt)
    (resolved3 : (marketAt d.after mkt).status = STATUS_RESOLVED)
    (ratio : (marketAt d.after mkt).resolvedNum ≤ (marketAt d.after mkt).resolvedDen)
    (fixed : (marketAt d.after mkt).resolvedNum =
        min (marketAt c₂ mkt).realizedPool (marketAt c₂ mkt).totalPosPnl ∧
      (marketAt d.after mkt).resolvedDen = (marketAt c₂ mkt).totalPosPnl)
    (out3 : ∀ k, k ≠ mkt → d.after.acctOrEmpty k = c₂.acctOrEmpty k) :
    ∃ calls c', calls ≤ 2 + 3 * holders.length ∧ Unsigned dep.progId c calls c' ∧
      Released c' dep.progId dex mkt ∧ (NoGainCut c mkt holders → PaidOut c c' mkt holders) ∧
      Payable c' dep.progId dex (vaultOf c dex) ∧ c'.slot = c.slot ∧
      (∀ p ∈ holders, PortfolioOf c' dep.progId dex p ∧ positions c' p = [] ∧
        (portfolioAt c' p).owner = (portfolioAt c p).owner) ∧
      ∀ k, ¬ MarketOf c dep.progId dex k → ¬ PortfolioOf c dep.progId dex k →
        c'.acctOrEmpty k = c.acctOrEmpty k := by
  have hway2 : WayInv c₂ d.after dep.progId dex :=
    by
    have h_use := resolve_wayInv d atC atPid ok is2 is3 out3
    subst atC
    simp_all only [forall_exists_index, and_imp, ne_eq]
  have hflat3 :
    (∀ p,
        PortfolioOf d.after dep.progId dex p →
          PortfolioOf c₂ dep.progId dex p ∧ positions d.after p = positions c₂ p) ∧
      (∀ p ∈ holders, PortfolioOf d.after dep.progId dex p) :=
    by
    have h_use := resolve_after_facts each2 is2 d atC is3 out3
    subst atC
    simp_all only [implies_true, forall_exists_index, and_imp, ne_eq, and_self]
  have hcov3 :
    ∀ p,
      PortfolioOf d.after dep.progId dex p →
        (∃ l ∈ positions d.after p, l.market = mkt) → p ∈ holders :=
    by
    intro p
    intro _
    intro _
    have h_use := hflat3.1
    have h_use_1 := covered2
    rename_i a a_1
    subst atC
    have fwd : PortfolioOf d.c dep.progId dex p ∧ positions (Attempt.after d) p = positions d.c p :=
      h_use p a
    simp_all only [implies_true, ne_eq, and_self, true_and, forall_exists_index, and_imp]
    have fwd : PortfolioOf d.c dep.progId dex p ∧ positions (Attempt.after d) p = positions d.c p :=
      h_use p a
    simp_all only [and_self]
    obtain ⟨w, h⟩ := a_1
    obtain ⟨left, right⟩ := fixed
    obtain ⟨left_1, right_1⟩ := h
    subst right_1
    (grind [ClaimsInv])
  have hclo3 :
    ∀ p,
      PortfolioOf d.after dep.progId dex p →
        ∀ l ∈ positions d.after p, l.market = mkt → l.side = SIDE_FLAT ∧ l.lockedMm = 0 :=
    by
    intro p
    intro _
    intro l
    intro _
    intro _
    have h_use := hflat3.1
    have h_use_1 := flat2
    rename_i a a_1 a_2
    subst atC a_2
    have fwd : PortfolioOf d.c dep.progId dex p ∧ positions (Attempt.after d) p = positions d.c p :=
      h_use p a
    simp_all only [implies_true, and_self, true_and, forall_exists_index, and_imp, ne_eq]
    obtain ⟨left, right⟩ := fixed
    (grind [ClaimsInv])
  have hacct3 : ∀ p ∈ holders, d.after.acctOrEmpty p = c₂.acctOrEmpty p :=
    by
    intro p
    intro _
    have h_use := out3
    have h_use_1 : ∀ {x_0 : Pubkey}, PortfolioOf c₂ dep.progId dex x_0 → mkt ≠ x_0 :=
      market_ne_portfolio is2
    have h_use_2 := each2
    rename_i a
    subst atC
    have fwd : Headline.money c₁ p ≤ Headline.money d.c p + Exit.lossNow c₁ p := money2 p a
    simp_all only [implies_true, forall_exists_index, and_imp, ne_eq, not_false_eq_true]
    have fwd : Headline.money c₁ p ≤ Headline.money d.c p + Exit.lossNow c₁ p := money2 p a
    simp_all only
    obtain ⟨left, right⟩ := fixed
    obtain ⟨left_1, right_1⟩ := hflat3
    (grind [ClaimsInv])
  have hc : ClaimsInv dep.progId dex (vaultOf c dex) mkt holders d.after :=
    by
    have h_use := claims_inv_aux holders ready3 is3 resolved3 hcov3 hclo3 all.1 hflat3.2
    subst atC
    simp_all only [implies_true, ClaimsInv, ne_eq, exists_and_left, forall_exists_index, and_imp]
  have h_use :
    ∀ (x_0 : Chain),
      (marketAt x_0 mkt).resolvedNum = (marketAt (Attempt.after d) mkt).resolvedNum →
        (marketAt x_0 mkt).resolvedDen = (marketAt (Attempt.after d) mkt).resolvedDen →
          (∀ (p : Pubkey),
              p ∈ holders →
                Headline.money x_0 p =
                  Headline.money (Attempt.after d) p +
                    Exit.gainKept (Attempt.after d) mkt p *
                        (marketAt (Attempt.after d) mkt).resolvedNum.toNat /
                      (marketAt (Attempt.after d) mkt).resolvedDen.toNat) →
            NoGainCut c mkt holders → PaidOut c x_0 mkt holders :=
    fun (x_0 : Chain)
      (x_1 : (marketAt x_0 mkt).resolvedNum = (marketAt (Attempt.after d) mkt).resolvedNum)
      (x_2 : (marketAt x_0 mkt).resolvedDen = (marketAt (Attempt.after d) mkt).resolvedDen)
      (x_3 :
        ∀ (p : Pubkey),
          p ∈ holders →
            Headline.money x_0 p =
              Headline.money (Attempt.after d) p +
                Exit.gainKept (Attempt.after d) mkt p *
                    (marketAt (Attempt.after d) mkt).resolvedNum.toNat /
                  (marketAt (Attempt.after d) mkt).resolvedDen.toNat) =>
    release_paidOut all.right.left same1 owed1 pool1 money2 gains2 pool2 owed2 ratio fixed x_1 x_2
      x_3 hacct3
  have h_use_1 :
    ∀ (x_0 : Chain) (x_1 : Nat),
      x_1 ≤ holders.length →
        Unsigned dep.progId (Attempt.after d) x_1 x_0 →
          Exit.Ready x_0 dep.progId dex (vaultOf c dex) →
            MarketOf x_0 dep.progId dex mkt →
              (marketAt x_0 mkt).status = STATUS_RESOLVED →
                (∀ (p : Pubkey),
                    PortfolioOf x_0 dep.progId dex p →
                      ∀ (l : Rec.Leg), l ∈ positions x_0 p → l.market ≠ mkt) →
                  WayInv (Attempt.after d) x_0 dep.progId dex →
                    (NoGainCut c mkt holders → PaidOut c x_0 mkt holders) →
                      ∃ (calls : Nat),
                        ∃ (c' : Chain),
                          calls ≤ 2 + 3 * holders.length ∧
                            Unsigned dep.progId c calls c' ∧
                              Released c' dep.progId dex mkt ∧
                                (NoGainCut c mkt holders → PaidOut c c' mkt holders) ∧
                                  Payable c' dep.progId dex (vaultOf c dex) ∧
                                    c'.slot = c.slot ∧
                                      (∀ (p : Pubkey),
                                          p ∈ holders →
                                            PortfolioOf c' dep.progId dex p ∧
                                              positions c' p = [] ∧
                                                (portfolioAt c' p).owner =
                                                  (portfolioAt c p).owner) ∧
                                        ∀ (k : Pubkey),
                                          ¬MarketOf c dep.progId dex k →
                                            ¬PortfolioOf c dep.progId dex k →
                                              c'.acctOrEmpty k = c.acctOrEmpty k :=
    fun (x_0 : Chain) (x_1 : Nat) (x_2 : x_1 ≤ holders.length)
      (x_3 : Unsigned dep.progId (Attempt.after d) x_1 x_0)
      (x_4 : Exit.Ready x_0 dep.progId dex (vaultOf c dex)) (x_5 : MarketOf x_0 dep.progId dex mkt)
      (x_6 : (marketAt x_0 mkt).status = STATUS_RESOLVED)
      (x_7 :
        ∀ (p : Pubkey),
          PortfolioOf x_0 dep.progId dex p →
            ∀ (l : Rec.Leg), l ∈ positions x_0 p → l.market ≠ mkt) =>
    release_assemble pay all here hn0 hn1 x_2 path0 path1 d atC atPid nobody ok rfl x_3 x_4 x_5 x_6
      x_7 way0 way1 hway2
  subst atC
  simp_all only [implies_true, ClaimsInv, ne_eq, exists_and_left, forall_exists_index, and_imp]
  obtain ⟨w, h⟩ := hc
  obtain ⟨left, right⟩ := fixed
  obtain ⟨left_1, right_1⟩ := hflat3
  obtain ⟨left_2, right_2⟩ := h
  obtain ⟨w_1, h⟩ := right_2
  obtain ⟨left_3, right_2⟩ := h
  obtain ⟨left_4, right_2⟩ := right_2
  obtain ⟨left_5, right_2⟩ := right_2
  obtain ⟨left_6, right_2⟩ := right_2
  obtain ⟨left_7, right_2⟩ := right_2
  obtain ⟨left_8, right_2⟩ := right_2
  obtain ⟨left_9, right_2⟩ := right_2
  obtain ⟨left_10, right_2⟩ := right_2
  obtain ⟨left_11, right_2⟩ := right_2
  (grind [ClaimsInv])

private theorem release_from_c2 {dep : Deployment} {c c₁ c₂ : Chain}
    {dex mkt : Pubkey} {holders : List Pubkey} {n0 n1 : Nat}
    (pay : Payable c dep.progId dex (vaultOf c dex))
    (all : Holders c dep.progId dex mkt holders)
    (here : ∀ p ∈ holders, ∀ l ∈ positions c p, l.market = mkt)
    (hn0 : n0 ≤ 1) (hn1 : n1 ≤ 2 * holders.length)
    (path0 : ∀ m c', Unsigned dep.progId c₁ m c' → Unsigned dep.progId c (n0 + m) c')
    (path1 : ∀ m c', Unsigned dep.progId c₂ m c' → Unsigned dep.progId c₁ (n1 + m) c')
    (way0 : WayInv c c₁ dep.progId dex) (way1 : WayInv c₁ c₂ dep.progId dex)
    (same1 : ∀ p, PortfolioOf c dep.progId dex p →
      Headline.money c₁ p = Headline.money c p ∧
        Audit.Exit.lossNow c₁ p = Audit.Exit.lossNow c p ∧
        Audit.Exit.gainNow c₁ mkt p = Audit.Exit.gainNow c mkt p ∧
        Exit.rawRise c₁ mkt p = Exit.rawRise c mkt p ∧
        Audit.Exit.gainKept c₁ mkt p = Audit.Exit.gainKept c mkt p)
    (owed1 : (marketAt c₁ mkt).totalPosPnl = (marketAt c mkt).totalPosPnl)
    (pool1 : (marketAt c₁ mkt).realizedPool = (marketAt c mkt).realizedPool)
    (ready2 : Exit.Ready c₂ dep.progId dex (vaultOf c dex))
    (is2 : MarketOf c₂ dep.progId dex mkt)
    (winding2 : (marketAt c₂ mkt).status = STATUS_WINDDOWN)
    (freed : ∀ p ∈ holders, Exit.Freed c₂ mkt p)
    (untouched2 : ∀ q, q ∉ holders → PortfolioOf c₁ dep.progId dex q →
      c₂.acctOrEmpty q = c₁.acctOrEmpty q)
    (money2 : ∀ p ∈ holders, Headline.money c₁ p ≤ Headline.money c₂ p + Audit.Exit.lossNow c₁ p)
    (gains2 : NoGainCut c₁ mkt holders →
      ∀ p ∈ holders, Audit.Exit.gainKept c₂ mkt p = Audit.Exit.gainNow c₁ mkt p)
    (pool2 : (marketAt c₁ mkt).realizedPool.toNat ≤ (marketAt c₂ mkt).realizedPool.toNat)
    (owed2 : NoGainCut c₁ mkt holders →
      (marketAt c₂ mkt).totalPosPnl.toNat + (holders.map (Audit.Exit.gainKept c₁ mkt)).sum =
        (marketAt c₁ mkt).totalPosPnl.toNat + (holders.map (Audit.Exit.gainNow c₁ mkt)).sum) :
    ∃ calls c', calls ≤ 2 + 3 * holders.length ∧ Unsigned dep.progId c calls c' ∧
      Released c' dep.progId dex mkt ∧ (NoGainCut c mkt holders → PaidOut c c' mkt holders) ∧
      Payable c' dep.progId dex (vaultOf c dex) ∧ c'.slot = c.slot ∧
      (∀ p ∈ holders, PortfolioOf c' dep.progId dex p ∧ positions c' p = [] ∧
        (portfolioAt c' p).owner = (portfolioAt c p).owner) ∧
      ∀ k, ¬ MarketOf c dep.progId dex k → ¬ PortfolioOf c dep.progId dex k →
        c'.acctOrEmpty k = c.acctOrEmpty k := by
  have hc2 :
    (∀ p, PortfolioOf c₂ dep.progId dex p → (∃ l ∈ positions c₂ p, l.market = mkt) → p ∈ holders) ∧
      (∀ p,
        PortfolioOf c₂ dep.progId dex p →
          ∀ l ∈ positions c₂ p, l.market = mkt → l.side = SIDE_FLAT ∧ l.lockedMm = 0) :=
    by
    have h_use := c2_flat_and_covered all way0 way1 freed untouched2
    simp_all only [forall_exists_index, and_imp]
    obtain ⟨left, right⟩ := h_use
    (grind [])
  have heach2 : ∀ p ∈ holders, PortfolioOf c₂ dep.progId dex p :=
    by
    intro p
    intro _
    have h_use := all.2.1
    have h_use_1 := way0.portfolioIff
    have h_use_2 := way1.portfolioIff
    rename_i a
    have fwd : Exit.Freed c₂ mkt p := freed p a
    have fwd_1 : Headline.money c₁ p ≤ Headline.money c₂ p + Exit.lossNow c₁ p := money2 p a
    have fwd_2 : PortfolioOf c dep.progId dex p := h_use p a
    have fwd_3 :
      Headline.money c₁ p = Headline.money c p ∧
        Exit.lossNow c₁ p = Exit.lossNow c p ∧
          Exit.gainNow c₁ mkt p = Exit.gainNow c mkt p ∧
            Exit.rawRise c₁ mkt p = Exit.rawRise c mkt p ∧
              Exit.gainKept c₁ mkt p = Exit.gainKept c mkt p :=
      same1 p fwd_2
    simp_all only [forall_exists_index, and_imp, and_self]
  have hd :
    ∃ d : Audit.Resolve.ResolveCall,
      d.c = c₂ ∧
        d.pid = dep.progId ∧
          d.sg = [] ∧
            d.ok ∧
              Exit.Ready d.after dep.progId dex (vaultOf c dex) ∧
                MarketOf d.after dep.progId dex mkt ∧
                  (marketAt d.after mkt).status = STATUS_RESOLVED ∧
                    (marketAt d.after mkt).resolvedNum ≤ (marketAt d.after mkt).resolvedDen ∧
                      ((marketAt d.after mkt).resolvedNum =
                            min (marketAt c₂ mkt).realizedPool (marketAt c₂ mkt).totalPosPnl ∧
                          (marketAt d.after mkt).resolvedDen = (marketAt c₂ mkt).totalPosPnl) ∧
                        ∀ k, k ≠ mkt → d.after.acctOrEmpty k = c₂.acctOrEmpty k :=
    by
    have h_use :=
      Exit.resolve ready2 is2 winding2 holders hc2.1 (fun p x l hl hm => (hc2.2 p x l hl hm).1)
    simp_all only [forall_exists_index, and_imp, ne_eq]
  have h_use :=
    release_with_d pay all here hn0 hn1 path0 path1 way0 way1 heach2 is2 same1 owed1 pool1 money2
      gains2 pool2 owed2 hc2.1 hc2.2
  simp_all only [forall_exists_index, and_imp, ne_eq, exists_and_left]
  obtain ⟨left, right⟩ := hc2
  obtain ⟨w, h⟩ := hd
  obtain ⟨left_1, right_1⟩ := h
  obtain ⟨left_2, right_1⟩ := right_1
  obtain ⟨left_3, right_1⟩ := right_1
  obtain ⟨left_4, right_1⟩ := right_1
  obtain ⟨left_5, right_1⟩ := right_1
  obtain ⟨left_6, right_1⟩ := right_1
  obtain ⟨left_7, right_1⟩ := right_1
  obtain ⟨left_8, right_1⟩ := right_1
  obtain ⟨left_9, right_1⟩ := right_1
  obtain ⟨left_9, right_2⟩ := left_9
  subst left_1
  simp_all only
  (grind [])

private theorem release_from_c1 {dep : Deployment} {c c₁ : Chain}
    {dex mkt : Pubkey} {holders : List Pubkey} {n0 : Nat}
    (pay : Payable c dep.progId dex (vaultOf c dex))
    (all : Holders c dep.progId dex mkt holders)
    (here : ∀ p ∈ holders, ∀ l ∈ positions c p, l.market = mkt)
    (hn0 : n0 ≤ 1)
    (path0 : ∀ m c', Unsigned dep.progId c₁ m c' → Unsigned dep.progId c (n0 + m) c')
    (ready1 : Exit.Ready c₁ dep.progId dex (vaultOf c dex))
    (is1 : MarketOf c₁ dep.progId dex mkt)
    (winding1 : (marketAt c₁ mkt).status = STATUS_WINDDOWN)
    (there1 : DexOf c₁ dep.progId dex) (lives1 : (c₁.acctOrEmpty dex).lamports ≠ 0)
    (numbers1 : Exit.Numbers c₁ dep.progId dex) (way0 : WayInv c c₁ dep.progId dex)
    (can1 : ∀ p ∈ holders, Exit.Settles c₁ p)
    (same1 : ∀ p, PortfolioOf c dep.progId dex p →
      Headline.money c₁ p = Headline.money c p ∧
        Audit.Exit.lossNow c₁ p = Audit.Exit.lossNow c p ∧
        Audit.Exit.gainNow c₁ mkt p = Audit.Exit.gainNow c mkt p ∧
        Exit.rawRise c₁ mkt p = Exit.rawRise c mkt p ∧
        Audit.Exit.gainKept c₁ mkt p = Audit.Exit.gainKept c mkt p)
    (owed1 : (marketAt c₁ mkt).totalPosPnl = (marketAt c mkt).totalPosPnl)
    (pool1 : (marketAt c₁ mkt).realizedPool = (marketAt c mkt).realizedPool) :
    ∃ calls c', calls ≤ 2 + 3 * holders.length ∧ Unsigned dep.progId c calls c' ∧
      Released c' dep.progId dex mkt ∧ (NoGainCut c mkt holders → PaidOut c c' mkt holders) ∧
      Payable c' dep.progId dex (vaultOf c dex) ∧ c'.slot = c.slot ∧
      (∀ p ∈ holders, PortfolioOf c' dep.progId dex p ∧ positions c' p = [] ∧
        (portfolioAt c' p).owner = (portfolioAt c p).owner) ∧
      ∀ k, ¬ MarketOf c dep.progId dex k → ¬ PortfolioOf c dep.progId dex k →
        c'.acctOrEmpty k = c.acctOrEmpty k := by
  have heach1 : ∀ p ∈ holders, PortfolioOf c₁ dep.progId dex p ∧ Exit.Settles c₁ p :=
    by
    intro p
    intro _
    have h_use := all.2.1
    have h_use_1 := way0.portfolioIff
    have h_use_2 := can1
    rename_i a
    have fwd : Exit.Settles c₁ p := can1 p a
    have fwd_1 : PortfolioOf c dep.progId dex p := h_use p a
    have fwd_2 :
      Headline.money c₁ p = Headline.money c p ∧
        Exit.lossNow c₁ p = Exit.lossNow c p ∧
          Exit.gainNow c₁ mkt p = Exit.gainNow c mkt p ∧
            Exit.rawRise c₁ mkt p = Exit.rawRise c mkt p ∧
              Exit.gainKept c₁ mkt p = Exit.gainKept c mkt p :=
      same1 p fwd_1
    simp_all only [ne_eq, implies_true, and_self]
  have hr : ReleaseInv dep.progId dex (vaultOf c dex) mkt holders c₁ :=
    by
    have h_use :=
      release_inv_aux Exit.keepsCounts holders all.1 ready1 there1 lives1 numbers1 is1 winding1
        heach1
    simp_all only [ne_eq, implies_true, ReleaseInv, exists_and_left]
  have h_use :
    ∀ (x_0 : Chain) (x_1 : Nat),
      x_1 ≤ 2 * holders.length →
        (∀ (m : Nat) (c' : Chain),
            Unsigned dep.progId x_0 m c' → Unsigned dep.progId c₁ (x_1 + m) c') →
          WayInv c₁ x_0 dep.progId dex →
            (∀ (p : Pubkey),
                PortfolioOf c dep.progId dex p →
                  Headline.money c₁ p = Headline.money c p ∧
                    Exit.lossNow c₁ p = Exit.lossNow c p ∧
                      Exit.gainNow c₁ mkt p = Exit.gainNow c mkt p ∧
                        Exit.rawRise c₁ mkt p = Exit.rawRise c mkt p ∧
                          Exit.gainKept c₁ mkt p = Exit.gainKept c mkt p) →
              (marketAt c₁ mkt).totalPosPnl = (marketAt c mkt).totalPosPnl →
                (marketAt c₁ mkt).realizedPool = (marketAt c mkt).realizedPool →
                  Exit.Ready x_0 dep.progId dex (vaultOf c dex) →
                    MarketOf x_0 dep.progId dex mkt →
                      (marketAt x_0 mkt).status = STATUS_WINDDOWN →
                        (∀ (p : Pubkey), p ∈ holders → Exit.Freed x_0 mkt p) →
                          (∀ (q : Pubkey),
                              ¬q ∈ holders →
                                PortfolioOf c₁ dep.progId dex q →
                                  x_0.acctOrEmpty q = c₁.acctOrEmpty q) →
                            (∀ (p : Pubkey),
                                p ∈ holders →
                                  Headline.money c₁ p ≤ Headline.money x_0 p + Exit.lossNow c₁ p) →
                              (NoGainCut c₁ mkt holders →
                                  ∀ (p : Pubkey),
                                    p ∈ holders → Exit.gainKept x_0 mkt p = Exit.gainNow c₁ mkt p) →
                                (marketAt c₁ mkt).realizedPool.toNat ≤
                                    (marketAt x_0 mkt).realizedPool.toNat →
                                  (NoGainCut c₁ mkt holders →
                                      (marketAt x_0 mkt).totalPosPnl.toNat +
                                          (List.map (Exit.gainKept c₁ mkt) holders).sum =
                                        (marketAt c₁ mkt).totalPosPnl.toNat +
                                          (List.map (Exit.gainNow c₁ mkt) holders).sum) →
                                    ∃ (calls : Nat),
                                      ∃ (c' : Chain),
                                        calls ≤ 2 + 3 * holders.length ∧
                                          Unsigned dep.progId c calls c' ∧
                                            Released c' dep.progId dex mkt ∧
                                              (NoGainCut c mkt holders → PaidOut c c' mkt holders) ∧
                                                Payable c' dep.progId dex (vaultOf c dex) ∧
                                                  c'.slot = c.slot ∧
                                                    (∀ (p : Pubkey),
                                                        p ∈ holders →
                                                          PortfolioOf c' dep.progId dex p ∧
                                                            positions c' p = [] ∧
                                                              (portfolioAt c' p).owner =
                                                                (portfolioAt c p).owner) ∧
                                                      ∀ (k : Pubkey),
                                                        ¬MarketOf c dep.progId dex k →
                                                          ¬PortfolioOf c dep.progId dex k →
                                                            c'.acctOrEmpty k = c.acctOrEmpty k :=
    fun (x_0 : Chain) (x_1 : Nat) (x_2 : x_1 ≤ 2 * holders.length)
      (x_3 :
        ∀ (m : Nat) (c' : Chain),
          Unsigned dep.progId x_0 m c' → Unsigned dep.progId c₁ (x_1 + m) c') =>
    release_from_c2 pay all here hn0 x_2 path0 x_3 way0
  simp_all only [ne_eq, implies_true, ReleaseInv, exists_and_left, and_self, forall_const]
  obtain ⟨w, h⟩ := hr
  obtain ⟨left, right⟩ := h
  obtain ⟨w_1, h⟩ := right
  obtain ⟨left_1, right⟩ := h
  obtain ⟨left_2, right⟩ := right
  obtain ⟨left_3, right⟩ := right
  obtain ⟨left_4, right⟩ := right
  obtain ⟨left_5, right⟩ := right
  obtain ⟨left_6, right⟩ := right
  obtain ⟨left_7, right⟩ := right
  obtain ⟨left_8, right⟩ := right
  obtain ⟨left_9, right⟩ := right
  obtain ⟨left_10, right⟩ := right
  (grind [ReleaseInv])

/-- The way out leaves everything that the withdrawals need. This is the larger half of the work. `Exit.wayOut` does not
say it. Hint: `windDown`, `release`, `resolve` and `claims` already carry `Ready` or can, and which portfolios there
are. They do not carry that other accounts stay, that owners stay, and that no position is new. Every single call has
these (`NothingElse`-like sentences and `PositionsStay` of its audit page), so the inductions have to be repeated with
them. -/
theorem release_leaves_the_rest {dep : Deployment} {c : Chain} {dex mkt : Pubkey} {holders : List Pubkey}
    (dead : DeadMarket dep c dex mkt) (all : Holders c dep.progId dex mkt holders)
    (here : ∀ p ∈ holders, ∀ l ∈ positions c p, l.market = mkt) (order : TokenInOrder c dex) :
    ∃ calls c₁, calls ≤ 2 + 3 * holders.length ∧ Unsigned dep.progId c calls c₁ ∧
      Released c₁ dep.progId dex mkt ∧ (NoGainCut c mkt holders → PaidOut c c₁ mkt holders) ∧
      Payable c₁ dep.progId dex (vaultOf c dex) ∧ c₁.slot = c.slot ∧
      (∀ p ∈ holders, PortfolioOf c₁ dep.progId dex p ∧ positions c₁ p = [] ∧
        (portfolioAt c₁ p).owner = (portfolioAt c p).owner) ∧
      ∀ k, ¬ MarketOf c dep.progId dex k → ¬ PortfolioOf c dep.progId dex k →
        c₁.acctOrEmpty k = c.acctOrEmpty k := by
  have hpay : Payable c dep.progId dex (vaultOf c dex) :=
    by
    have h_use := payable dead.1 dead.2.1 dead.2.2.1 order
    have h_lem := @release_from_c1
    simp_all only [ne_eq, exists_and_left]
  have hready : Exit.Ready c dep.progId dex (vaultOf c dex) :=
    by
    have h_use :=
      Exit.reachedReady Proofs.Never.opsStep dead.1 dead.2.1 dead.2.2.1 dead.2.2.2.1 dead.2.2.2.2.1
    have h_lem := @release_from_c1
    simp_all only [ne_eq, exists_and_left]
    exact h_use
  have hlives : (c.acctOrEmpty dex).lamports ≠ 0 :=
    by
    have h_use := hready.sane.2.2.2 dex (Or.inl (And.intro rfl dead.2.1))
    have h_lem := @release_from_c1
    simp_all only [ne_eq, exists_and_left, not_false_eq_true]
  have hnums : Exit.Numbers c dep.progId dex :=
    by
    have h_use := (fun k (is : MarketOf c dep.progId dex k) => numbered hready.sane is)
    have h_lem := @release_from_c1
    simp_all only [ne_eq, exists_and_left]
    exact h_use
  have h_use :=
    windsDown_inv hready dead.2.1 hlives hnums dead.2.2.2.2.2.1 dead.2.2.2.2.2.2 holders all.2.1
      here
  have h_lem := @release_from_c1
  simp_all only [ne_eq, exists_and_left]
  obtain ⟨w, h⟩ := h_use
  obtain ⟨left, right⟩ := h
  obtain ⟨w_1, h⟩ := right
  obtain ⟨left_1, right⟩ := h
  obtain ⟨left_2, right⟩ := right
  obtain ⟨left_3, right⟩ := right
  obtain ⟨left_4, right⟩ := right
  obtain ⟨left_5, right⟩ := right
  obtain ⟨left_6, right⟩ := right
  obtain ⟨left_7, right⟩ := right
  obtain ⟨left_8, right⟩ := right
  obtain ⟨left_9, right⟩ := right
  obtain ⟨left_10, right⟩ := right
  obtain ⟨left_11, right⟩ := right
  (grind [release_from_c1])

private theorem commitIx_ro_exec (c : Chain) (ms : List TxAccMeta) (sg : List Pubkey)
    (post : SvmState) (k : Pubkey) (h : metaIsWritable ms k = false) :
    ((commitIx c ms sg post).acctOrEmpty k).executable = (c.acctOrEmpty k).executable := by
  have hacct : (commitIx c ms sg post).accts k = c.accts k :=
    by
    have h_use := commitIx_readOnly_eq c ms sg post h
    simp_all only
  have h_use := hacct
  simp_all only [Chain.acctOrEmpty]

private theorem commitIx_rw_exec (c : Chain) (ms : List TxAccMeta) (sg : List Pubkey)
    (post : SvmState) (k : Pubkey) (h : metaIsWritable ms k = true) :
    ((commitIx c ms sg post).acctOrEmpty k).executable = (c.acctOrEmpty k).executable := by
  have hw :
    ∃ ptr,
      (commitIx c ms sg post).accts k =
        some (readChainAcctFromSlot post k ptr (c.acctOrEmpty k).executable) :=
    by
    have h_use := DslCreateRecord.commitIx_writable_slot c ms sg post h
    simp_all only [readChainAcctFromSlot, Chain.acctOrEmpty]
    obtain ⟨w, h_1⟩ := h_use
    obtain ⟨w_1, h_1⟩ := h_1
    obtain ⟨left, right⟩ := h_1
    obtain ⟨left_1, right⟩ := right
    subst left
    simp_all only [Option.some.injEq, ChainAcct.mk.injEq, and_true, true_and]
    (grind [Chain.acctOrEmpty, readChainAcctFromSlot])
  set_option tactic.hygienic false in cases h_case_9 : hw
  subst h_case_9
  simp_all only [readChainAcctFromSlot, Chain.acctOrEmpty]

private theorem commitIx_executable (c : Chain) (ms : List TxAccMeta) (sg : List Pubkey)
    (post : SvmState) (k : Pubkey) :
    ((commitIx c ms sg post).acctOrEmpty k).executable = (c.acctOrEmpty k).executable := by
  set_option tactic.hygienic false in cases h_case_12 : metaIsWritable ms k
  · have h_lem := @commitIx_ro_exec
    have h_lem_1 := @commitIx_rw_exec
    have fwd : ((commitIx c ms sg post).acctOrEmpty k).executable = (c.acctOrEmpty k).executable :=
      commitIx_ro_exec c ms sg post k h_case_12
    simp_all only
  · have h_lem := @commitIx_ro_exec
    have h_lem_1 := @commitIx_rw_exec
    have fwd : ((commitIx c ms sg post).acctOrEmpty k).executable = (c.acctOrEmpty k).executable :=
      commitIx_rw_exec c ms sg post k h_case_12
    simp_all only

private theorem committed_executable {entry : Ptr → SolanaM Unit} {op : UInt8} {n : Nat}
    (d : Attempt entry op n) (ok : d.ok) (k : Pubkey) :
    (d.committed.acctOrEmpty k).executable = (d.c.acctOrEmpty k).executable := by
  have h_lem := @commitIx_executable
  simp_all only [Attempt.ok, Attempt.committed]
  obtain ⟨w, h⟩ := ok
  simp_all only

private theorem withdraw_dest_lives {d : Withdraw.Call} {vault : Pubkey} (ok : d.ok)
    (usable : Headline.VaultUsable d.c d.dex.key) (named : vaultOf d.c d.dex.key = vault)
    (lives : (d.c.acctOrEmpty vault).lamports ≠ 0) (can : CanReceive d.c d.dex.key d.pfl.key d.dest.key) :
    (d.after.acctOrEmpty d.dest.key).isInitSplTokenV1 ∧
      (d.after.acctOrEmpty d.dest.key).splMint = (dexAt d.c d.dex.key).quoteMint ∧
      (d.after.acctOrEmpty d.dest.key).splIsNative = 0 ∧ (d.after.acctOrEmpty d.dest.key).lamports ≠ 0 ∧
      (d.after.acctOrEmpty d.dest.key).executable = false := by
  have hallow : d.Allowed := by
    have h_lem := @Withdraw.allowed_of_ok
    subst named
    have fwd : d.Allowed := Withdraw.allowed_of_ok d ok
    simp_all only [ne_eq]
  have hvault : d.vault.key = vault := by
    have h_use := hallow
    subst named
    simp_all only [Withdraw.Call.Allowed, Withdraw.Call.Basic, List.map_take, ne_eq, Nat.reducePow,
      not_false_eq_true, and_self, implies_true, vaultOf]
    obtain ⟨left, right⟩ := hallow
    obtain ⟨left, right_1⟩ := left
    obtain ⟨left_1, right⟩ := right
    obtain ⟨left_2, right_1⟩ := right_1
    obtain ⟨left_3, right⟩ := right
    obtain ⟨left_4, right_1⟩ := right_1
    obtain ⟨left_5, right⟩ := right
    obtain ⟨left_6, right_1⟩ := right_1
    obtain ⟨left_7, right_1⟩ := right_1
    obtain ⟨left_8, right_1⟩ := right_1
    obtain ⟨left_9, right_1⟩ := right_1
    obtain ⟨left_10, right_1⟩ := right_1
    obtain ⟨left_11, right_1⟩ := right_1
    obtain ⟨left_12, right_1⟩ := right_1
    obtain ⟨left_13, right_1⟩ := right_1
    obtain ⟨left_14, right_1⟩ := right_1
    obtain ⟨left_15, right_1⟩ := right_1
    obtain ⟨left_16, right_1⟩ := right_1
    obtain ⟨left_17, right_1⟩ := right_1
    obtain ⟨left_18, right_1⟩ := right_1
    obtain ⟨left_19, right_1⟩ := right_1
    rfl
  have hfunded : FundedTransfer d.vault.old d.dest.old d.amount :=
    by
    have h_use := hallow
    have h_use_1 := usable
    have h_use_2 := can.lives
    subst named
    simp_all only [Headline.VaultUsable, Attempt.account, Attempt.accountAt, Fin.val_zero,
      Fin.val_one, Withdraw.Call.dest, and_self, ne_eq, vaultOf, Withdraw.Call.vault,
      FundedTransfer, not_false_eq_true, not_true_eq_false, false_implies]
  have htrans :
    Transferred d.c d.after d.dex.before.quoteMint d.vault.key d.dest.key d.vault.key d.amount :=
    by
    have h_use := Withdraw.tokensArrive d ok hfunded
    subst named
    simp_all only [ne_eq]
  have hsame :
    Percolator.Core.Proofs.Never.SameVault (d.c.acctOrEmpty d.dest.key)
      (d.after.acctOrEmpty d.dest.key) :=
    by
    have h_use := HistoryMoneyPayments.sameVault_of htrans.destinationBytes can.token.2.2
    subst named
    simp_all only [ne_eq]
  have hexe : (d.committed.acctOrEmpty d.dest.key).executable = false :=
    by
    have h_use := committed_executable d ok d.dest.key
    have h_use_1 := can.lives.2
    subst named
    simp_all only [ne_eq]
  have h_use := hsame.init
  have h_use_1 := hsame.mint
  have h_use_2 := hsame.native
  have h_use_3 := hsame.funded
  have h_use_4 := can.token
  have h_use_5 := can.lives
  have h_use_6 :
    ∀ {x_0 : Pubkey},
      ((Attempt.after d).acctOrEmpty x_0).lamports ≠ 0 →
        (Attempt.after d).acctOrEmpty x_0 = (Attempt.committed d).acctOrEmpty x_0 :=
    d.after_survivor ok
  have h_use_7 := hexe
  subst named
  simp_all only [ne_eq, not_false_eq_true, forall_const, true_and]
  have fwd :
    (Attempt.after d).acctOrEmpty d.dest.key = (Attempt.committed d).acctOrEmpty d.dest.key :=
    h_use_6 h_use_3
  simp_all only [not_false_eq_true, and_self]

private theorem paidTo_asking (c : Chain) (leavers : Leavers) (k : Pubkey) :
    paidTo c (asking c leavers) k = paidTo c leavers k := by
  set_option tactic.hygienic false in induction leavers
  · simp_all only [paidTo, free, asking, ne_eq, List.filter_nil, List.map_nil, List.sum_nil]
  · simp_all only [paidTo, free, asking, ne_eq, List.filter_filter]
    obtain ⟨fst, snd⟩ := head
    (grind [paidTo, asking, free])

private theorem paidTo_le_sum (c : Chain) (leavers : Leavers) (k : Pubkey) :
    paidTo c leavers k ≤ (leavers.map fun l => free c l.1).sum := by
  set_option tactic.hygienic false in induction leavers
  · simp_all only [paidTo, List.filter_nil, List.map_nil, List.sum_nil, Std.le_refl]
  · simp_all only [paidTo, List.map_cons, List.sum_cons]
    obtain ⟨fst, snd⟩ := head
    simp_all only
    (grind [paidTo])

private theorem free_eq_money {c : Chain} {pid dex p : Pubkey} (sane : Sane c pid dex)
    (is : PortfolioOf c pid dex p) (closed : NoOpenPosition c p) :
    free c p = Headline.money c p ∧ Headline.money c p = owedBy c pid dex p := by
  have h_lem := @nothing_locked
  have h_lem_1 := @Booked.owedBy_portfolio
  have h_lem_2 := @ite_eq_left.{1}
  have h_lem_3 := @ite_eq_left.{0}
  have fwd :
    owedBy c pid p p =
      if dex = p then (portfolioAt c p).capital.toNat + (portfolioAt c p).totalLockedMm.toNat
      else 0 :=
    Booked.owedBy_portfolio is
  have fwd_1 :
    owedBy c pid pid p =
      if dex = pid then (portfolioAt c p).capital.toNat + (portfolioAt c p).totalLockedMm.toNat
      else 0 :=
    Booked.owedBy_portfolio is
  have fwd_2 :
    owedBy c pid dex p =
      if dex = dex then (portfolioAt c p).capital.toNat + (portfolioAt c p).totalLockedMm.toNat
      else 0 :=
    Booked.owedBy_portfolio is
  have fwd_3 : (portfolioAt c p).totalLockedMm = 0 ∧ (portfolioAt c p).totalIm = 0 :=
    nothing_locked sane is closed
  simp_all only [↓reduceIte, implies_true, imp_self, UInt64.toNat_zero, Nat.add_zero, free,
    Headline.money, and_self]

private theorem dex_ne_portfolio {c : Chain} {pid dex p : Pubkey}
    (isD : DexOf c pid dex) (isP : PortfolioOf c pid dex p) : dex ≠ p := by
  have h_use := isD.2.1
  have h_use_1 := isP.2.1
  simp_all only [DexOf, true_and, PortfolioOf, UInt64.toNat_add, UInt64.toNat_mul, Nat.reducePow,
    Nat.add_mod_mod, ne_eq]
  obtain ⟨left, right⟩ := isD
  obtain ⟨left_1, right_1⟩ := isP
  obtain ⟨left_2, right_1⟩ := right_1
  subst left right_1
  apply Not.intro
  intro a
  simp_all only
  exact absurd h_use (by decide)

private theorem dex_ne_token {c : Chain} {pid dex t : Pubkey}
    (isD : DexOf c pid dex) (isT : (c.acctOrEmpty t).isInitSplTokenV1) : dex ≠ t := by
  have h_use := isD.2.1
  have h_use_1 := isT.2.1
  simp_all only [DexOf, true_and, ne_eq]
  obtain ⟨left, right⟩ := isD
  subst left
  apply Not.intro
  intro a
  subst a
  simp_all only
  exact absurd h_use (by decide)

private theorem portfolio_ne_token {c : Chain} {pid dex p t : Pubkey}
    (isP : PortfolioOf c pid dex p) (isT : (c.acctOrEmpty t).isInitSplTokenV1) : p ≠ t := by
  have h_use := isP.2.1
  have h_use_1 := isT.2.1
  simp_all only [PortfolioOf, UInt64.toNat_add, UInt64.toNat_mul, Nat.reducePow, Nat.add_mod_mod,
    true_and, ne_eq]
  obtain ⟨left, right⟩ := isP
  obtain ⟨left_1, right⟩ := right
  subst left right
  apply Not.intro
  intro a
  subst a
  simp_all only
  exact absurd h_use (by decide)

private theorem leave_step_other_pfl {c c' : Chain} {pid dex vault p to q : Pubkey}
    (isQ : PortfolioOf c pid dex q) (hvault : (c.acctOrEmpty vault).isInitSplTokenV1)
    (hto : (c.acctOrEmpty to).isInitSplTokenV1) (ne : q ≠ p)
    (out : ∀ k, k ≠ p → k ≠ to → k ≠ vault → c'.acctOrEmpty k = c.acctOrEmpty k) :
    c'.acctOrEmpty q = c.acctOrEmpty q := by
  have h_use := portfolio_ne_token isQ hvault
  have h_use_1 := portfolio_ne_token isQ hto
  have h_use_2 := out q
  have fwd : c'.acctOrEmpty q = c.acctOrEmpty q := out q ne h_use_1 h_use
  simp_all only [ne_eq, not_false_eq_true, imp_self]

private theorem leave_step_rest_untouched {c c' : Chain} {pid dex vault p to : Pubkey}
    (ready : Payable c pid dex vault) (isP : PortfolioOf c pid dex p) (canP : CanReceive c dex p to)
    (out : ∀ k, k ≠ p → k ≠ to → k ≠ vault → c'.acctOrEmpty k = c.acctOrEmpty k)
    {rest : Leavers} (noP : p ∉ rest.map (·.1))
    (each : ∀ l ∈ rest, PortfolioOf c pid dex l.1 ∧ NoOpenPosition c l.1) :
    c'.acctOrEmpty dex = c.acctOrEmpty dex ∧ ∀ l ∈ rest, c'.acctOrEmpty l.1 = c.acctOrEmpty l.1 := by
  have hvault : (c.acctOrEmpty vault).isInitSplTokenV1 :=
    by
    have h_use := ready.named
    have h_use_1 := ready.usable.1
    subst h_use
    simp_all only [List.mem_map, Prod.exists, exists_and_right, exists_eq_right, not_exists,
      Prod.forall, vaultOf, ne_eq]
  have hdex : c'.acctOrEmpty dex = c.acctOrEmpty dex :=
    by
    have h_use := dex_ne_portfolio ready.dexIs isP
    have h_use_1 := dex_ne_token ready.dexIs canP.token.1
    have h_use_2 := dex_ne_token ready.dexIs hvault
    have h_use_3 := out dex
    have fwd : c'.acctOrEmpty dex = c.acctOrEmpty dex := out dex h_use h_use_1 h_use_2
    simp_all only [ne_eq, List.mem_map, Prod.exists, exists_and_right, exists_eq_right, not_exists,
      Prod.forall, not_false_eq_true, imp_self]
  have hrest : ∀ l ∈ rest, c'.acctOrEmpty l.1 = c.acctOrEmpty l.1 :=
    by
    intro l
    intro _
    have h_use :
      ∀ (x_0 : Chain) (x_1 x_2 x_3 x_4 : Pubkey),
        PortfolioOf c x_1 x_2 x_4 →
          x_4 ≠ x_3 →
            (∀ (k : Pubkey), k ≠ x_3 → k ≠ to → k ≠ vault → x_0.acctOrEmpty k = c.acctOrEmpty k) →
              x_0.acctOrEmpty x_4 = c.acctOrEmpty x_4 :=
      fun (x_0 : Chain) (x_1 x_2 x_3 x_4 : Pubkey) (x_5 : PortfolioOf c x_1 x_2 x_4) =>
      leave_step_other_pfl x_5 hvault canP.token.left
    have h_use_1 := out
    have h_use_2 := each
    have h_use_3 := noP
    rename_i a
    have fwd : PortfolioOf c pid dex l.fst ∧ NoOpenPosition c l.fst := each l a
    simp_all only [ne_eq, not_false_eq_true, implies_true, and_self, Prod.forall, List.mem_map,
      Prod.exists, exists_and_right, exists_eq_right, not_exists]
    obtain ⟨fst, snd⟩ := l
    obtain ⟨left, right⟩ := fwd
    simp_all only [not_false_eq_true]
    apply h_use
    · exact left
    apply Not.intro
    intro a_1
    (rotate_left 1; (focus intro k a_1 a_2 a_3); rotate_right 1)
    (rotate_left 1; (focus have h_fwd := @h_use_1 k a_1 a_2 a_3); rotate_right 1)
    subst a_1
    simp_all only [not_false_eq_true]
    simp_all only [not_false_eq_true]
  have h_use := hdex
  have h_use_1 := hrest
  simp_all only [ne_eq, List.mem_map, Prod.exists, exists_and_right, exists_eq_right, not_exists,
    Prod.forall, implies_true, true_and]
  intro a b a_1
  (grind [])

private theorem leave_step_asking_eq {c c' : Chain} (rest : Leavers)
    (hrest : ∀ l ∈ rest, c'.acctOrEmpty l.1 = c.acctOrEmpty l.1) :
    asking c' rest = asking c rest ∧
      ∀ k, paidTo c' (asking c' rest) k = paidTo c (asking c rest) k := by
  have hask : asking c' rest = asking c rest :=
    by
    have h_use := hrest
    have h_lem := @List.filter_congr.{0}
    simp_all only [implies_true, Prod.forall, asking, free, portfolioAt, ne_eq]
    (grind [asking, free, portfolioAt, List.filter_congr])
  have hpaid : ∀ k, paidTo c' (asking c' rest) k = paidTo c (asking c rest) k :=
    by
    intro k
    have h_use := hask
    have h_use_1 := hrest
    have h_lem := @paidTo_asking
    have h_lem_1 := @List.map_congr_left.{0, 0}
    have h_lem_2 := @List.mem_filter.{0}
    have fwd :
      Eq (α := List ChainAcct) (List.map (fun (a : Pubkey × Pubkey) => c'.acctOrEmpty a.fst) rest)
        (List.map (fun (a : Pubkey × Pubkey) => c.acctOrEmpty a.fst) rest) :=
      List.map_congr_left hrest
    (grind [paidTo, free, portfolioAt, paidTo_asking, List.map_congr_left])
  have h_use := hask
  have h_use_1 := hpaid
  simp_all only [Prod.forall, implies_true, and_self]

private theorem leave_step_canReceive {c c' : Chain} {pid dex vault p to q to' : Pubkey}
    (ready : Payable c pid dex vault) (isP : PortfolioOf c pid dex p)
    (isQ : PortfolioOf c pid dex q) (canQ : CanReceive c dex q to')
    (hdex : c'.acctOrEmpty dex = c.acctOrEmpty dex) (hq : c'.acctOrEmpty q = c.acctOrEmpty q)
    (hdest : (c'.acctOrEmpty to).isInitSplTokenV1 ∧
      (c'.acctOrEmpty to).splMint = (dexAt c dex).quoteMint ∧
      (c'.acctOrEmpty to).splIsNative = 0 ∧ (c'.acctOrEmpty to).lamports ≠ 0 ∧
      (c'.acctOrEmpty to).executable = false)
    (out : ∀ k, k ≠ p → k ≠ to → k ≠ vault → c'.acctOrEmpty k = c.acctOrEmpty k) :
    CanReceive c' dex q to' := by
  have hne_p : to' ≠ p := by
    have h_use := portfolio_ne_token isP canQ.token.1
    simp_all only [dexAt, ne_eq]
    obtain ⟨left, right⟩ := hdest
    obtain ⟨left_1, right⟩ := right
    obtain ⟨left_2, right⟩ := right
    obtain ⟨left_3, right⟩ := right
    apply Not.intro
    intro a
    subst a
    simp_all only [not_true_eq_false]
  have hne_v : to' ≠ vault := by
    have h_use := ready.named
    have h_use_1 := canQ.differ
    subst h_use
    simp_all only [dexAt, ne_eq, portfolioAt, vaultOf, List.nodup_cons, List.mem_cons,
      List.not_mem_nil, or_false, not_or, not_false_eq_true, List.nodup_nil, and_self, and_true]
  have h_use := canQ.token
  have h_use_1 := canQ.lives
  have h_use_2 := canQ.differ
  have h_use_3 := hdex
  have h_use_4 := hq
  have h_use_5 := hdest
  have h_use_6 : to' ≠ to → c'.acctOrEmpty to' = c.acctOrEmpty to' := fun (x_0 : to' ≠ to) =>
    out to' hne_p x_0 hne_v
  by_cases h_case_15 : to' = to
  · subst h_case_15
    simp_all only [ne_eq, dexAt, portfolioAt, vaultOf, List.nodup_cons, List.mem_cons,
      List.not_mem_nil, or_false, not_or, not_false_eq_true, List.nodup_nil, and_self, and_true,
      not_true_eq_false, implies_true]
    obtain ⟨left, right⟩ := h_use
    obtain ⟨left_1, right_1⟩ := h_use_1
    obtain ⟨left_2, right_2⟩ := h_use_2
    obtain ⟨left_3, right_3⟩ := h_use_5
    obtain ⟨left_4, right⟩ := right
    obtain ⟨left_2, right_4⟩ := left_2
    obtain ⟨left_5, right_2⟩ := right_2
    obtain ⟨left_6, right_3⟩ := right_3
    obtain ⟨left_7, right_4⟩ := right_4
    obtain ⟨left_5, right_5⟩ := left_5
    obtain ⟨left_8, right_2⟩ := right_2
    obtain ⟨left_9, right_3⟩ := right_3
    obtain ⟨left_10, right_4⟩ := right_4
    obtain ⟨left_11, right_5⟩ := right_5
    obtain ⟨left_8, right_6⟩ := left_8
    obtain ⟨left_12, right_2⟩ := right_2
    obtain ⟨left_13, right_3⟩ := right_3
    obtain ⟨left_14, right_4⟩ := right_4
    obtain ⟨left_15, right_5⟩ := right_5
    obtain ⟨left_16, right_6⟩ := right_6
    obtain ⟨left_12, right_7⟩ := left_12
    obtain ⟨left_17, right_2⟩ := right_2
    obtain ⟨left_18, right_4⟩ := right_4
    obtain ⟨left_19, right_5⟩ := right_5
    obtain ⟨left_20, right_6⟩ := right_6
    obtain ⟨left_21, right_7⟩ := right_7
    obtain ⟨left_17, right_8⟩ := left_17
    (grind [CanReceive, dexAt, vaultOf, portfolioAt])
  · have fwd : c'.acctOrEmpty to' = c.acctOrEmpty to' := out to' hne_p h_case_15 hne_v
    simp_all only [dexAt, ne_eq, not_false_eq_true, and_self, portfolioAt, vaultOf, List.nodup_cons,
      List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, and_true, imp_self]
    have fwd : c'.acctOrEmpty to' = c.acctOrEmpty to' := out to' hne_p h_case_15 hne_v
    simp_all only [not_false_eq_true]
    obtain ⟨left, right⟩ := h_use
    obtain ⟨left_1, right_1⟩ := h_use_1
    obtain ⟨left_2, right_2⟩ := h_use_2
    obtain ⟨left_3, right_3⟩ := h_use_5
    obtain ⟨left_4, right⟩ := right
    obtain ⟨left_2, right_4⟩ := left_2
    obtain ⟨left_5, right_2⟩ := right_2
    obtain ⟨left_6, right_3⟩ := right_3
    obtain ⟨left_7, right_4⟩ := right_4
    obtain ⟨left_5, right_5⟩ := left_5
    obtain ⟨left_8, right_2⟩ := right_2
    obtain ⟨left_9, right_3⟩ := right_3
    obtain ⟨left_10, right_4⟩ := right_4
    obtain ⟨left_11, right_5⟩ := right_5
    obtain ⟨left_8, right_6⟩ := left_8
    obtain ⟨left_12, right_2⟩ := right_2
    obtain ⟨left_13, right_3⟩ := right_3
    obtain ⟨left_14, right_4⟩ := right_4
    obtain ⟨left_15, right_5⟩ := right_5
    obtain ⟨left_16, right_6⟩ := right_6
    obtain ⟨left_12, right_7⟩ := left_12
    obtain ⟨left_17, right_2⟩ := right_2
    obtain ⟨left_18, right_4⟩ := right_4
    obtain ⟨left_19, right_5⟩ := right_5
    obtain ⟨left_20, right_6⟩ := right_6
    obtain ⟨left_21, right_7⟩ := right_7
    obtain ⟨left_17, right_8⟩ := left_17
    (grind [CanReceive, dexAt, vaultOf, portfolioAt])

private theorem leave_step_preserves {c c' : Chain} {pid dex vault p to : Pubkey}
    (ready : Payable c pid dex vault) (isP : PortfolioOf c pid dex p) (canP : CanReceive c dex p to)
    (hdest : (c'.acctOrEmpty to).isInitSplTokenV1 ∧
      (c'.acctOrEmpty to).splMint = (dexAt c dex).quoteMint ∧
      (c'.acctOrEmpty to).splIsNative = 0 ∧ (c'.acctOrEmpty to).lamports ≠ 0 ∧
      (c'.acctOrEmpty to).executable = false)
    (out : ∀ k, k ≠ p → k ≠ to → k ≠ vault → c'.acctOrEmpty k = c.acctOrEmpty k)
    (tokTo : tokens c' to = tokens c to + free c p)
    {rest : Leavers} (noP : p ∉ rest.map (·.1))
    (each : ∀ l ∈ rest, PortfolioOf c pid dex l.1 ∧ NoOpenPosition c l.1)
    (can : ∀ l ∈ asking c rest, CanReceive c dex l.1 l.2 ∧
      tokens c l.2 + (if l.2 = to then free c p else 0) + paidTo c (asking c rest) l.2 < 2 ^ 64) :
    (∀ l ∈ rest, PortfolioOf c' pid dex l.1 ∧ NoOpenPosition c' l.1) ∧
      asking c' rest = asking c rest ∧
      ∀ l ∈ asking c' rest, CanReceive c' dex l.1 l.2 ∧
        tokens c' l.2 + paidTo c' (asking c' rest) l.2 < 2 ^ 64 := by
  have h1 :
    c'.acctOrEmpty dex = c.acctOrEmpty dex ∧ ∀ l ∈ rest, c'.acctOrEmpty l.1 = c.acctOrEmpty l.1 :=
    by
    have h_use := leave_step_rest_untouched ready isP canP out noP each
    simp_all only [ne_eq, List.mem_map, Prod.exists, exists_and_right, exists_eq_right, not_exists,
      Prod.forall, Nat.reducePow, true_and]
    intro a b a_1
    obtain ⟨left, right⟩ := hdest
    obtain ⟨left_1, right_1⟩ := h_use
    obtain ⟨left_2, right⟩ := right
    obtain ⟨left_3, right⟩ := right
    obtain ⟨left_4, right⟩ := right
    (grind [NoOpenPosition, positions, PortfolioOf, portfolioAt])
  have h2 :
    asking c' rest = asking c rest ∧
      ∀ k, paidTo c' (asking c' rest) k = paidTo c (asking c rest) k :=
    by
    have h_use := leave_step_asking_eq rest h1.2
    simp_all only [ne_eq, List.mem_map, Prod.exists, exists_and_right, exists_eq_right, not_exists,
      Prod.forall, Nat.reducePow, true_and]
    intro k
    obtain ⟨left, right⟩ := hdest
    obtain ⟨left_1, right_1⟩ := h1
    obtain ⟨left_2, right_2⟩ := h_use
    obtain ⟨left_3, right⟩ := right
    obtain ⟨left_4, right⟩ := right
    obtain ⟨left_5, right⟩ := right
    simp_all only
  have hmem : ∀ l ∈ asking c rest, l ∈ rest := by
    intro l
    intro _
    have h_lem := @List.mem_filter.{0}
    rename_i a
    have fwd :
      CanReceive c dex l.fst l.snd ∧
        (tokens c l.snd + if l.snd = to then free c p else 0) + paidTo c (asking c rest) l.snd <
          2 ^ 64 :=
      can l a
    simp_all only [ne_eq, List.mem_map, Prod.exists, exists_and_right, exists_eq_right, not_exists,
      Prod.forall, asking, decide_not, Bool.not_eq_eq_eq_not, Bool.not_true,
      decide_eq_false_iff_not, Nat.reducePow, and_imp, List.mem_filter, implies_true,
      not_false_eq_true, and_self]
  have hcan : ∀ l ∈ asking c rest, CanReceive c' dex l.1 l.2 :=
    by
    intro l
    intro _
    have h_use :
      ∀ (x_0 x_1 : Pubkey),
        PortfolioOf c pid dex x_0 →
          CanReceive c dex x_0 x_1 →
            c'.acctOrEmpty x_0 = c.acctOrEmpty x_0 → CanReceive c' dex x_0 x_1 :=
      fun (x_0 x_1 : Pubkey) (x_2 : PortfolioOf c pid dex x_0) (x_3 : CanReceive c dex x_0 x_1)
        (x_4 : c'.acctOrEmpty x_0 = c.acctOrEmpty x_0) =>
      leave_step_canReceive ready isP x_2 x_3 h1.left x_4 hdest out
    have h_use_1 := each
    have h_use_2 := can
    have h_use_3 := hmem
    have h_use_4 := h1.2
    rename_i a
    have fwd :
      CanReceive c dex l.fst l.snd ∧
        (tokens c l.snd + if l.snd = to then free c p else 0) + paidTo c (asking c rest) l.snd <
          2 ^ 64 :=
      can l a
    have fwd_1 : l ∈ rest := hmem l a
    have fwd_2 : PortfolioOf c pid dex l.fst ∧ NoOpenPosition c l.fst := each l fwd_1
    have fwd_3 : c'.acctOrEmpty l.fst = c.acctOrEmpty l.fst := h_use_4 l fwd_1
    simp_all only [ne_eq, List.mem_map, Prod.exists, exists_and_right, exists_eq_right, not_exists,
      and_self, implies_true, Nat.reducePow, and_true, Prod.forall]
  have hroom : ∀ l ∈ asking c rest, tokens c' l.2 + paidTo c (asking c rest) l.2 < 2 ^ 64 :=
    by
    intro l
    intro _
    have hvault : (c.acctOrEmpty vault).isInitSplTokenV1 :=
      by
      have h_use := ready.named
      have h_use_1 := ready.usable.1
      rename_i a
      subst h_use
      have fwd :
        CanReceive c dex l.fst l.snd ∧
          (tokens c l.snd + if l.snd = to then free c p else 0) + paidTo c (asking c rest) l.snd <
            2 ^ 64 :=
        can l a
      have fwd_1 : CanReceive c' dex l.fst l.snd := hcan l a
      have fwd_2 : l ∈ rest := hmem l a
      have fwd_3 : PortfolioOf c pid dex l.fst ∧ NoOpenPosition c l.fst := each l fwd_2
      simp_all only [ne_eq, List.mem_map, Prod.exists, exists_and_right, exists_eq_right,
        not_exists, Prod.forall, Nat.reducePow, vaultOf, and_self]
    have htok : ∀ l ∈ asking c rest, l.2 ≠ to → tokens c' l.2 = tokens c l.2 :=
      by
      intro l
      intro _
      intro _
      have h_use := out
      have h_use_1 : ∀ {x_0 : Pubkey}, (c.acctOrEmpty x_0).isInitSplTokenV1 → p ≠ x_0 :=
        portfolio_ne_token isP
      have h_use_2 := ready.named
      have h_use_3 := can
      have h_lem := @CanReceive.token
      have h_lem_1 := @CanReceive.differ
      rename_i l_1 a a_1 a_2
      subst h_use_2
      have fwd :
        CanReceive c dex l.fst l.snd ∧
          (tokens c l.snd + if l.snd = to then free c p else 0) + paidTo c (asking c rest) l.snd <
            2 ^ 64 :=
        can l a_1
      have fwd_1 :
        CanReceive c dex l_1.fst l_1.snd ∧
          (tokens c l_1.snd + if l_1.snd = to then free c p else 0) +
              paidTo c (asking c rest) l_1.snd <
            2 ^ 64 :=
        can l_1 a
      have fwd_2 : CanReceive c' dex l_1.fst l_1.snd := hcan l_1 a
      have fwd_3 : CanReceive c' dex l.fst l.snd := hcan l a_1
      have fwd_4 : l ∈ rest := hmem l a_1
      have fwd_5 : l_1 ∈ rest := hmem l_1 a
      have fwd_6 : PortfolioOf c pid dex l.fst ∧ NoOpenPosition c l.fst := each l fwd_4
      have fwd_7 : PortfolioOf c pid dex l_1.fst ∧ NoOpenPosition c l_1.fst := each l_1 fwd_5
      have fwd_8 :
        [dex, l.fst, (portfolioAt c' l.fst).owner, l.snd, (dexAt c' dex).quoteMint, vaultOf c' dex,
            splTokenProgId].Nodup :=
        fwd_3.differ
      have fwd_9 :
        [dex, p, (portfolioAt c p).owner, to, (dexAt c dex).quoteMint, vaultOf c dex,
            splTokenProgId].Nodup :=
        canP.differ
      have fwd_10 :
        [dex, l_1.fst, (portfolioAt c' l_1.fst).owner, l_1.snd, (dexAt c' dex).quoteMint,
            vaultOf c' dex, splTokenProgId].Nodup :=
        fwd_2.differ
      have fwd_11 :
        (c'.acctOrEmpty l_1.snd).isInitSplTokenV1 ∧
          (c'.acctOrEmpty l_1.snd).splMint = (dexAt c' dex).quoteMint ∧
            (c'.acctOrEmpty l_1.snd).splIsNative = 0 :=
        fwd_2.token
      have fwd_12 :
        (c'.acctOrEmpty l.snd).isInitSplTokenV1 ∧
          (c'.acctOrEmpty l.snd).splMint = (dexAt c' dex).quoteMint ∧
            (c'.acctOrEmpty l.snd).splIsNative = 0 :=
        fwd_3.token
      have fwd_13 :
        (c.acctOrEmpty to).isInitSplTokenV1 ∧
          (c.acctOrEmpty to).splMint = (dexAt c dex).quoteMint ∧
            (c.acctOrEmpty to).splIsNative = 0 :=
        canP.token
      have fwd_14 : p ≠ vaultOf c dex := h_use_1 hvault
      obtain ⟨left, right⟩ := hdest
      obtain ⟨left_1, right_1⟩ := h1
      obtain ⟨left_2, right_2⟩ := h2
      obtain ⟨fst, snd⟩ := l_1
      obtain ⟨fst_1, snd_1⟩ := l
      obtain ⟨left_3, right_3⟩ := fwd_13
      obtain ⟨left_4, right⟩ := right
      obtain ⟨left_5, right_4⟩ := fwd_1
      obtain ⟨left_6, right_5⟩ := fwd_7
      obtain ⟨left_7, right_6⟩ := fwd_11
      obtain ⟨left_8, right_7⟩ := fwd
      obtain ⟨left_9, right_8⟩ := fwd_6
      obtain ⟨left_10, right_9⟩ := fwd_12
      obtain ⟨left_11, right_3⟩ := right_3
      obtain ⟨left_12, right⟩ := right
      obtain ⟨left_13, right_6⟩ := right_6
      obtain ⟨left_14, right_9⟩ := right_9
      obtain ⟨left_15, right⟩ := right
      have fwd_15 :
        CanReceive c dex (fst, snd).fst (fst, snd).snd ∧
          (tokens c (fst, snd).snd + if (fst, snd).snd = to then free c p else 0) +
              paidTo c (asking c rest) (fst, snd).snd <
            2 ^ 64 :=
        can (fst, snd) a
      have fwd_16 :
        CanReceive c dex (fst_1, snd_1).fst (fst_1, snd_1).snd ∧
          (tokens c (fst_1, snd_1).snd + if (fst_1, snd_1).snd = to then free c p else 0) +
              paidTo c (asking c rest) (fst_1, snd_1).snd <
            2 ^ 64 :=
        can (fst_1, snd_1) a_1
      have fwd_17 : PortfolioOf c pid dex (fst, snd).fst ∧ NoOpenPosition c (fst, snd).fst :=
        each (fst, snd) fwd_5
      have fwd_18 :
        PortfolioOf c pid dex (fst_1, snd_1).fst ∧ NoOpenPosition c (fst_1, snd_1).fst :=
        each (fst_1, snd_1) fwd_4
      have fwd_19 :
        [dex, (fst_1, snd_1).fst, (portfolioAt c (fst_1, snd_1).fst).owner, (fst_1, snd_1).snd,
            (dexAt c dex).quoteMint, vaultOf c dex, splTokenProgId].Nodup :=
        left_8.differ
      have fwd_20 :
        [dex, (fst, snd).fst, (portfolioAt c (fst, snd).fst).owner, (fst, snd).snd,
            (dexAt c dex).quoteMint, vaultOf c dex, splTokenProgId].Nodup :=
        left_5.differ
      have fwd_21 :
        (c.acctOrEmpty (fst_1, snd_1).snd).isInitSplTokenV1 ∧
          (c.acctOrEmpty (fst_1, snd_1).snd).splMint = (dexAt c dex).quoteMint ∧
            (c.acctOrEmpty (fst_1, snd_1).snd).splIsNative = 0 :=
        left_8.token
      have fwd_22 :
        (c.acctOrEmpty (fst, snd).snd).isInitSplTokenV1 ∧
          (c.acctOrEmpty (fst, snd).snd).splMint = (dexAt c dex).quoteMint ∧
            (c.acctOrEmpty (fst, snd).snd).splIsNative = 0 :=
        left_5.token
      have fwd_23 :
        (c'.acctOrEmpty (fst_1, snd_1).snd).isInitSplTokenV1 ∧
          (c'.acctOrEmpty (fst_1, snd_1).snd).splMint = (dexAt c' dex).quoteMint ∧
            (c'.acctOrEmpty (fst_1, snd_1).snd).splIsNative = 0 :=
        fwd_3.token
      have fwd_24 :
        (c'.acctOrEmpty (fst, snd).snd).isInitSplTokenV1 ∧
          (c'.acctOrEmpty (fst, snd).snd).splMint = (dexAt c' dex).quoteMint ∧
            (c'.acctOrEmpty (fst, snd).snd).splIsNative = 0 :=
        fwd_2.token
      have fwd_25 : p ≠ to := h_use_1 left_3
      obtain ⟨left_16, right_10⟩ := fwd_15
      obtain ⟨left_17, right_11⟩ := fwd_16
      obtain ⟨left_18, right_12⟩ := fwd_17
      obtain ⟨left_19, right_13⟩ := fwd_18
      obtain ⟨left_20, right_14⟩ := fwd_21
      obtain ⟨left_21, right_15⟩ := fwd_22
      obtain ⟨left_22, right_16⟩ := fwd_23
      obtain ⟨left_23, right_17⟩ := fwd_24
      obtain ⟨left_24, right_14⟩ := right_14
      obtain ⟨left_25, right_15⟩ := right_15
      obtain ⟨left_26, right_16⟩ := right_16
      obtain ⟨left_27, right_17⟩ := right_17
      have fwd_26 : p ≠ (fst, snd).snd := h_use_1 left_21
      have fwd_27 : p ≠ (fst_1, snd_1).snd := h_use_1 left_20
      (grind [tokens, CanReceive.token, CanReceive.differ, NoOpenPosition, positions, PortfolioOf,
          portfolioAt])
    have h_use := can
    have h_use_1 := tokTo
    have h_use_2 := htok
    rename_i a
    have fwd :
      CanReceive c dex l.fst l.snd ∧
        (tokens c l.snd + if l.snd = to then free c p else 0) + paidTo c (asking c rest) l.snd <
          2 ^ 64 :=
      can l a
    have fwd_1 : CanReceive c' dex l.fst l.snd := hcan l a
    have fwd_2 : l ∈ rest := hmem l a
    have fwd_3 : PortfolioOf c pid dex l.fst ∧ NoOpenPosition c l.fst := each l fwd_2
    simp_all only [ne_eq, Nat.add_left_cancel_iff, List.mem_map, Prod.exists, exists_and_right,
      exists_eq_right, not_exists, Prod.forall, Nat.reducePow, and_self, implies_true,
      not_false_eq_true, gt_iff_lt]
    obtain ⟨fst, snd⟩ := l
    obtain ⟨left, right⟩ := hdest
    obtain ⟨left_1, right_1⟩ := h1
    obtain ⟨left_2, right_2⟩ := h2
    obtain ⟨left_3, right_3⟩ := fwd_3
    obtain ⟨left_4, right⟩ := right
    obtain ⟨left_5, right⟩ := right
    obtain ⟨left_6, right⟩ := right
    simp_all only
    (grind [NoOpenPosition, positions, PortfolioOf, portfolioAt])
  have h_use := h1.2
  have h_use_1 := h2.1
  have h_use_2 := h2.2
  have h_use_3 := hcan
  have h_use_4 := hroom
  have h_use_5 := each
  simp_all only [ne_eq, List.mem_map, Prod.exists, exists_and_right, exists_eq_right, not_exists,
    and_self, implies_true, Nat.reducePow, Prod.forall, and_true, true_and]
  obtain ⟨left, right⟩ := hdest
  obtain ⟨left_1, right⟩ := right
  obtain ⟨left_2, right⟩ := right
  obtain ⟨left_3, right⟩ := right
  (grind [NoOpenPosition, positions, PortfolioOf, portfolioAt])

private def LeavePost (pid dex vault : Pubkey) (todo : Leavers) (c c' : Chain) : Prop :=
  Leave pid dex c (asking c todo) c' ∧ c'.slot = c.slot ∧
  (∀ l ∈ asking c todo, tokens c' l.2 = tokens c l.2 + paidTo c (asking c todo) l.2) ∧
  tokens c' vault + (todo.map fun l => free c l.1).sum = tokens c vault ∧
  (∀ l ∈ todo, Headline.money c' l.1 = 0 ∧ positions c' l.1 = positions c l.1 ∧
    portfolioAt c' l.1 = { portfolioAt c l.1 with capital := 0 }) ∧
  ∀ k, k ∉ todo.map (·.1) → k ∉ (asking c todo).map (·.2) → k ≠ vault →
    c'.acctOrEmpty k = c.acctOrEmpty k

private theorem paidTo_cons_pos {c : Chain} {p to : Pubkey} (rest : Leavers) (some : free c p ≠ 0)
    (k : Pubkey) :
    paidTo c (asking c ((p, to) :: rest)) k =
      (if to = k then free c p else 0) + paidTo c (asking c rest) k := by
  have h_use := some
  by_cases h_case_11 : to = k
  · have h_lem := @List.filter_cons.{0}
    subst h_case_11
    simp_all only [ne_eq, not_false_eq_true, List.filter_cons, implies_true, paidTo, asking,
      decide_not, decide_false, Bool.not_false, List.filter_cons_of_pos, decide_true,
      List.filter_filter, List.map_cons, List.sum_cons, ↓reduceIte, Nat.add_left_cancel_iff]
  · have h_lem := @List.filter_cons.{0}
    simp_all only [ne_eq, not_false_eq_true, List.filter_cons, implies_true, paidTo, asking,
      decide_not, decide_false, Bool.not_false, List.filter_cons_of_pos, Bool.false_eq_true,
      List.filter_cons_of_neg, List.filter_filter, ↓reduceIte, Nat.zero_add]

private theorem paidTo_not_mem (c : Chain) (leavers : Leavers) {k : Pubkey}
    (no : k ∉ leavers.map (·.2)) : paidTo c leavers k = 0 := by
  set_option tactic.hygienic false in induction leavers
  · have h_lem := @List.filter_cons.{0}
    simp_all only [List.map_nil, List.not_mem_nil, not_false_eq_true, List.filter_cons,
      implies_true, paidTo, List.filter_nil, List.sum_nil]
  · have h_lem := @List.filter_cons.{0}
    obtain ⟨fst, snd⟩ := head
    (grind [paidTo])

private theorem leave_cons_zero {pid dex vault p to : Pubkey} {rest : Leavers} {c c' : Chain}
    (ready : Payable c pid dex vault) (noP : p ∉ rest.map (·.1))
    (isP : PortfolioOf c pid dex p) (closedP : NoOpenPosition c p) (zeroP : free c p = 0)
    (can : ∀ l ∈ asking c ((p, to) :: rest), CanReceive c dex l.1 l.2 ∧
      tokens c l.2 + paidTo c (asking c ((p, to) :: rest)) l.2 < 2 ^ 64)
    (ih : LeavePost pid dex vault rest c c') :
    LeavePost pid dex vault ((p, to) :: rest) c c' := by
  have hask : asking c ((p, to) :: rest) = asking c rest :=
    by
    have h_use := zeroP
    have h_lem := @List.filter_cons.{0}
    simp_all only [List.mem_map, Prod.exists, exists_and_right, exists_eq_right, not_exists, asking,
      ne_eq, decide_not, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
      List.mem_filter, Bool.not_eq_eq_eq_not, decide_eq_false_iff_not, Nat.reducePow, and_imp,
      Prod.forall, LeavePost, Headline.money, portfolioAt, Nat.add_eq_zero_iff, positions, not_and,
      Decidable.not_not, List.filter_cons, implies_true, not_false_eq_true, List.filter_cons_of_neg]
  have hp_out : c'.acctOrEmpty p = c.acctOrEmpty p :=
    by
    have hvault : (c.acctOrEmpty vault).isInitSplTokenV1 :=
      by
      have h_use := ready.named
      have h_use_1 := ready.usable.1
      subst h_use
      simp_all only [List.mem_map, Prod.exists, exists_and_right, exists_eq_right, not_exists,
        Nat.reducePow, Prod.forall, vaultOf, LeavePost, Headline.money, portfolioAt,
        Nat.add_eq_zero_iff, positions, ne_eq, decide_not]
    have hnot_dest : p ∉ (asking c rest).map (·.2) :=
      by
      have h_use : ∀ {x_0 : Pubkey}, (c.acctOrEmpty x_0).isInitSplTokenV1 → p ≠ x_0 :=
        portfolio_ne_token isP
      have h_use_1 := can
      have h_use_2 := hask
      have h_lem := @CanReceive.token
      have fwd : p ≠ vault := h_use hvault
      simp_all only [List.mem_map, Prod.exists, exists_and_right, exists_eq_right, not_exists,
        Nat.reducePow, true_and, Prod.forall, LeavePost, Headline.money, portfolioAt,
        Nat.add_eq_zero_iff, positions, ne_eq, decide_not, not_false_eq_true]
      intro x
      have fwd : ¬p = vault := h_use hvault
      simp_all only [not_false_eq_true]
      obtain ⟨left, right⟩ := ih
      obtain ⟨left_1, right⟩ := right
      obtain ⟨left_2, right⟩ := right
      obtain ⟨left_3, right⟩ := right
      obtain ⟨left_4, right⟩ := right
      apply Not.intro
      intro a
      (grind [CanReceive.token, LeavePost, positions, portfolioAt, Headline.money])
    have h_use := ih.2.2.2.2.2 p
    have h_use_1 := noP
    have h_use_2 := hnot_dest
    have h_use_3 := portfolio_ne_token isP hvault
    have fwd : c'.acctOrEmpty p = c.acctOrEmpty p := h_use noP hnot_dest h_use_3
    simp_all only [not_false_eq_true, Nat.reducePow, Prod.forall, LeavePost, Headline.money,
      portfolioAt, Nat.add_eq_zero_iff, positions, ne_eq, decide_not, List.mem_map, Prod.exists,
      exists_and_right, exists_eq_right, not_exists, imp_self, implies_true]
  have hcap : (portfolioAt c p).capital = 0 :=
    by
    have h_use := zeroP
    have h_lem := @UInt64.toNat_inj
    simp_all only [List.mem_map, Prod.exists, exists_and_right, exists_eq_right, not_exists, free,
      portfolioAt, Nat.reducePow, Prod.forall, LeavePost, Headline.money, Nat.add_eq_zero_iff,
      positions, ne_eq, decide_not, not_false_eq_true, implies_true]
    obtain ⟨left, right⟩ := ih
    obtain ⟨left_1, right⟩ := right
    obtain ⟨left_2, right⟩ := right
    obtain ⟨left_3, right⟩ := right
    obtain ⟨left_4, right⟩ := right
    (grind [free, UInt64.toNat_inj, LeavePost, positions, portfolioAt, Headline.money])
  have hrec : portfolioAt c p = { portfolioAt c p with capital := 0 } :=
    by
    have h_use := hcap
    set_option tactic.hygienic false in cases h_case_16 : portfolioAt c p
    simp_all only [List.mem_map, Prod.exists, exists_and_right, exists_eq_right, not_exists,
      Nat.reducePow, Prod.forall, LeavePost, Headline.money, portfolioAt, Nat.add_eq_zero_iff,
      positions, ne_eq, decide_not, not_false_eq_true, implies_true, Rec.Portfolio.mk.injEq,
      and_self, and_true, true_and]
  have h_use := ih
  have h_use_1 := hask
  have h_use_2 := hp_out
  have h_use_3 := hcap
  have h_use_4 := hrec
  have h_use_5 := zeroP
  have h_use_6 := nothing_locked ready.sane isP closedP
  obtain ⟨left, right⟩ := h_use_6
  (grind [LeavePost, positions, portfolioAt, Headline.money])

private theorem leave_cons_pos_tok {c c' c'' : Chain} {pid dex vault p to q to' : Pubkey}
    {rest : Leavers} (ready : Payable c pid dex vault) (isP : PortfolioOf c pid dex p)
    (someP : free c p ≠ 0) (canP : CanReceive c dex p to)
    (out : ∀ k, k ≠ p → k ≠ to → k ≠ vault → c'.acctOrEmpty k = c.acctOrEmpty k)
    (tokTo : tokens c' to = tokens c to + free c p)
    (eachRest : ∀ l ∈ rest, PortfolioOf c pid dex l.1 ∧ NoOpenPosition c l.1)
    (hrest : ∀ l ∈ rest, c'.acctOrEmpty l.1 = c.acctOrEmpty l.1)
    (ask' : asking c' rest = asking c rest) (ihPost : LeavePost pid dex vault rest c' c'')
    (mem : (q, to') ∈ asking c ((p, to) :: rest))
    (canQ : CanReceive c dex q to') :
    tokens c'' to' = tokens c to' + paidTo c (asking c ((p, to) :: rest)) to' := by
  have hask : asking c ((p, to) :: rest) = (p, to) :: asking c rest :=
    by
    have h_use := someP
    have h_lem := @List.filter_cons.{0}
    have h_lem_1 := @paidTo_not_mem
    simp_all only [ne_eq, not_false_eq_true, Prod.forall, asking, decide_not, decide_false,
      Bool.not_false, ↓reduceIte, List.mem_cons, Prod.mk.injEq, List.mem_filter,
      Bool.not_eq_eq_eq_not, Bool.not_true, decide_eq_false_iff_not, List.filter_cons, implies_true,
      List.mem_map, Prod.exists, exists_eq_right, not_exists, List.filter_cons_of_pos]
  have hpaid : ∀ k, paidTo c' (asking c' rest) k = paidTo c (asking c rest) k :=
    by
    intro k
    have h_use := (leave_step_asking_eq rest hrest).2
    have h_lem := @paidTo_not_mem
    simp_all only [ne_eq, Prod.forall, List.mem_cons, Prod.mk.injEq, List.mem_map, Prod.exists,
      exists_eq_right, not_exists]
  have hto_no : to ∉ rest.map (·.1) :=
    by
    have h_use : ∀ (x_0 x_1 x_2 : Pubkey), PortfolioOf c x_0 x_1 x_2 → x_2 ≠ to :=
      fun (x_0 x_1 x_2 : Pubkey) (x_3 : PortfolioOf c x_0 x_1 x_2) =>
      portfolio_ne_token x_3 canP.token.left
    have h_use_1 := eachRest
    have h_lem := @paidTo_not_mem
    have fwd : p ≠ to := h_use pid dex p isP
    simp_all only [ne_eq, and_self, implies_true, Prod.forall, List.mem_cons, Prod.mk.injEq,
      List.mem_map, Prod.exists, exists_eq_right, not_exists, exists_and_right]
    intro x
    apply Not.intro
    intro a
    (grind [paidTo_not_mem, tokens])
  have hto_v : to ≠ vault := by
    have h_use := ready.named
    have h_use_1 := canP.differ
    have h_lem := @paidTo_not_mem
    subst h_use
    simp_all only [ne_eq, Prod.forall, List.mem_cons, Prod.mk.injEq, List.mem_map, Prod.exists,
      exists_and_right, exists_eq_right, not_exists, vaultOf, List.nodup_cons, List.not_mem_nil,
      or_false, not_or, not_false_eq_true, List.nodup_nil, and_self, and_true]
  have hp_q : to' ≠ p := by
    have h_use := portfolio_ne_token isP canQ.token.1
    have h_lem := @paidTo_not_mem
    simp_all only [ne_eq, Prod.forall, List.mem_cons, Prod.mk.injEq, List.mem_map, Prod.exists,
      exists_and_right, exists_eq_right, not_exists]
    apply Not.intro
    intro a
    subst a
    simp_all only [not_true_eq_false]
  have hq_v : to' ≠ vault := by
    have h_use := ready.named
    have h_use_1 := canQ.differ
    have h_lem := @paidTo_not_mem
    subst h_use
    simp_all only [ne_eq, Prod.forall, List.mem_cons, Prod.mk.injEq, List.mem_map, Prod.exists,
      exists_and_right, exists_eq_right, not_exists, vaultOf, List.nodup_cons, List.not_mem_nil,
      or_false, not_or, not_false_eq_true, List.nodup_nil, and_self, and_true]
  have h_use := ihPost.2.2.1
  have h_use_1 := ihPost.2.2.2.2.2 to
  have h_use_2 := hto_no
  have h_use_3 := hto_v
  have h_use_4 := ask'
  have h_use_5 := tokTo
  have h_use_6 := hpaid
  have h_use_7 :
    ∀ {x_0 : Pubkey},
      paidTo c (asking c ((p, x_0) :: rest)) to' =
        (if x_0 = to' then free c p else 0) + paidTo c (asking c rest) to' :=
    paidTo_cons_pos rest someP to'
  have h_use_8 : to' ≠ to → c'.acctOrEmpty to' = c.acctOrEmpty to' := fun (x_0 : to' ≠ to) =>
    out to' hp_q x_0 hq_v
  have h_use_9 := hask
  have h_use_10 := mem
  by_cases h_case_26 : to' = to
  · by_cases h_case_27 : to ∈ (asking c rest).map (·.2)
    · have h_lem := @paidTo_not_mem
      subst h_case_26
      simp_all only [ne_eq, Prod.forall, not_false_eq_true, implies_true, List.mem_map, Prod.exists,
        exists_eq_right, not_exists, Nat.add_left_cancel_iff, List.mem_cons, Prod.mk.injEq,
        and_true, not_true_eq_false, forall_const, false_implies, imp_self, exists_and_right]
      obtain ⟨w, h⟩ := h_case_27
      (grind [paidTo_not_mem, tokens])
    · have h_lem := @paidTo_not_mem
      subst h_case_26
      have fwd : paidTo c (asking c rest) to' = 0 := paidTo_not_mem c (asking c rest) h_case_27
      have fwd_1 : paidTo c' (asking c rest) to' = 0 := paidTo_not_mem c' (asking c rest) h_case_27
      have fwd_2 : paidTo c'' (asking c rest) to' = 0 :=
        paidTo_not_mem c'' (asking c rest) h_case_27
      simp_all only [ne_eq, Prod.forall, not_false_eq_true, implies_true, Nat.add_zero,
        List.mem_map, Prod.exists, exists_eq_right, not_exists, Nat.add_left_cancel_iff,
        List.mem_cons, Prod.mk.injEq, and_true, forall_const, exists_and_right, not_true_eq_false,
        or_false]
      subst mem
      (grind [paidTo_not_mem, tokens])
  · by_cases h_case_27 : to ∈ (asking c rest).map (·.2)
    · have h_lem := @paidTo_not_mem
      have fwd : c'.acctOrEmpty to' = c.acctOrEmpty to' := out to' hp_q h_case_26 hq_v
      simp_all only [ne_eq, Nat.add_left_cancel_iff, Prod.forall, List.mem_cons, Prod.mk.injEq,
        and_false, false_or, not_false_eq_true, not_true_eq_false, forall_const, false_implies,
        imp_self, List.mem_map, Prod.exists, exists_and_right, exists_eq_right, not_exists,
        implies_true, or_true]
      have fwd : c'.acctOrEmpty to' = c.acctOrEmpty to' := out to' hp_q h_case_26 hq_v
      simp_all only [not_false_eq_true]
      obtain ⟨w, h⟩ := h_case_27
      (grind [paidTo_not_mem, tokens])
    · have h_lem := @paidTo_not_mem
      have fwd : c'.acctOrEmpty to' = c.acctOrEmpty to' := out to' hp_q h_case_26 hq_v
      have fwd_1 : paidTo c'' (asking c rest) to = 0 := paidTo_not_mem c'' (asking c rest) h_case_27
      have fwd_2 : paidTo c (asking c rest) to = 0 := paidTo_not_mem c (asking c rest) h_case_27
      have fwd_3 : paidTo c' (asking c rest) to = 0 := paidTo_not_mem c' (asking c rest) h_case_27
      simp_all only [ne_eq, Nat.add_left_cancel_iff, Prod.forall, List.mem_cons, Prod.mk.injEq,
        and_false, false_or, not_false_eq_true, forall_const, List.mem_map, Prod.exists,
        exists_and_right, exists_eq_right, not_exists, implies_true, imp_self, or_true]
      have fwd : c'.acctOrEmpty to' = c.acctOrEmpty to' := out to' hp_q h_case_26 hq_v
      simp_all only [not_false_eq_true]
      (grind [paidTo_not_mem, tokens])

private theorem leave_nil (pid dex vault : Pubkey) (c : Chain) : LeavePost pid dex vault [] c c := by
  have h_lem := @Leave.done
  simp_all only [LeavePost, asking, ne_eq, decide_not, List.filter_nil, List.not_mem_nil, paidTo,
    List.map_nil, List.sum_nil, Nat.add_zero, implies_true, true_and, false_implies,
    not_false_eq_true, imp_self, and_self]

private theorem leave_cons_zero_step {pid dex vault p to : Pubkey} {rest : Leavers} {c : Chain}
    (ready : Payable c pid dex vault) (noP : p ∉ rest.map (·.1))
    (isP : PortfolioOf c pid dex p) (closedP : NoOpenPosition c p) (zeroP : free c p = 0)
    (eachRest : ∀ l ∈ rest, PortfolioOf c pid dex l.1 ∧ NoOpenPosition c l.1)
    (can : ∀ l ∈ asking c ((p, to) :: rest), CanReceive c dex l.1 l.2 ∧
      tokens c l.2 + paidTo c (asking c ((p, to) :: rest)) l.2 < 2 ^ 64)
    (ih : ∀ {c'}, Payable c' pid dex vault →
      (∀ l ∈ rest, PortfolioOf c' pid dex l.1 ∧ NoOpenPosition c' l.1) →
      (∀ l ∈ asking c' rest, CanReceive c' dex l.1 l.2 ∧
        tokens c' l.2 + paidTo c' (asking c' rest) l.2 < 2 ^ 64) →
      ∃ c'', LeavePost pid dex vault rest c' c'') :
    ∃ c'', LeavePost pid dex vault ((p, to) :: rest) c c'' := by
  have hask : asking c ((p, to) :: rest) = asking c rest :=
    by
    have h_use := zeroP
    have h_lem := @List.filter_cons.{0}
    have h_lem_1 := @leave_cons_zero
    simp_all only [List.mem_map, Prod.exists, exists_and_right, exists_eq_right, not_exists,
      Prod.forall, asking, ne_eq, decide_not, decide_true, Bool.not_true, Bool.false_eq_true,
      ↓reduceIte, List.mem_filter, Bool.not_eq_eq_eq_not, decide_eq_false_iff_not, Nat.reducePow,
      and_imp, List.filter_cons, implies_true, not_false_eq_true, List.filter_cons_of_neg]
  have hcan_rest :
    ∀ l ∈ asking c rest,
      CanReceive c dex l.1 l.2 ∧ tokens c l.2 + paidTo c (asking c rest) l.2 < 2 ^ 64 :=
    by
    intro l
    intro _
    have h_use := can
    have h_use_1 := hask
    have h_lem := @leave_cons_zero
    simp_all only [List.mem_map, Prod.exists, exists_and_right, exists_eq_right, not_exists,
      Prod.forall, Nat.reducePow, true_and, gt_iff_lt]
    obtain ⟨fst, snd⟩ := l
    simp_all only
    (grind [leave_cons_zero])
  set_option tactic.hygienic false in cases h_case_7 : ih ready eachRest hcan_rest
  have h_lem := @leave_cons_zero
  have fwd : ∃ (c'' : Chain), LeavePost pid dex vault rest c c'' := ih ready eachRest hcan_rest
  simp_all only [List.mem_map, Prod.exists, exists_and_right, exists_eq_right, not_exists,
    Nat.reducePow, and_self, implies_true, Prod.forall, not_false_eq_true]
  simp_all only [Prod.forall, Nat.reducePow, not_false_eq_true, implies_true]
  (grind [leave_cons_zero])

private theorem leave_cons_pos_pfls {vault : Pubkey} {rest : Leavers} {c'' : Chain}
    (d : Withdraw.Call) (ready : Payable d.c d.pid d.dex.key vault)
    (noP : d.pfl.key ∉ rest.map (·.1)) (isP : PortfolioOf d.c d.pid d.dex.key d.pfl.key)
    (closedP : NoOpenPosition d.c d.pfl.key) (someP : free d.c d.pfl.key ≠ 0)
    (canP : CanReceive d.c d.dex.key d.pfl.key d.dest.key)
    (pfl' : portfolioAt d.after d.pfl.key = { portfolioAt d.c d.pfl.key with capital := 0 })
    (pos' : positions d.after d.pfl.key = positions d.c d.pfl.key)
    (out : ∀ k, k ≠ d.pfl.key → k ≠ d.dest.key → k ≠ vault →
      d.after.acctOrEmpty k = d.c.acctOrEmpty k)
    (can : ∀ l ∈ asking d.c ((d.pfl.key, d.dest.key) :: rest),
      CanReceive d.c d.dex.key l.1 l.2 ∧
      tokens d.c l.2 + paidTo d.c (asking d.c ((d.pfl.key, d.dest.key) :: rest)) l.2 < 2 ^ 64)
    (hrest : ∀ l ∈ rest, d.after.acctOrEmpty l.1 = d.c.acctOrEmpty l.1)
    (ask' : asking d.after rest = asking d.c rest)
    (ihPost : LeavePost d.pid d.dex.key vault rest d.after c'') :
    (∀ l ∈ (d.pfl.key, d.dest.key) :: rest, Headline.money c'' l.1 = 0 ∧
      positions c'' l.1 = positions d.c l.1 ∧
      portfolioAt c'' l.1 = { portfolioAt d.c l.1 with capital := 0 }) ∧
      ∀ k, k ∉ ((d.pfl.key, d.dest.key) :: rest).map (·.1) →
        k ∉ (asking d.c ((d.pfl.key, d.dest.key) :: rest)).map (·.2) → k ≠ vault →
        c''.acctOrEmpty k = d.c.acctOrEmpty k := by
  have hask :
    asking d.c ((d.pfl.key, d.dest.key) :: rest) = (d.pfl.key, d.dest.key) :: asking d.c rest :=
    by
    have h_use := someP
    have h_lem := @List.filter_cons.{0}
    simp_all only [List.mem_map, Prod.exists, exists_and_right, exists_eq_right, not_exists, ne_eq,
      not_false_eq_true, asking, decide_not, decide_false, Bool.not_false, ↓reduceIte,
      List.mem_cons, List.mem_filter, Bool.not_eq_eq_eq_not, Bool.not_true, decide_eq_false_iff_not,
      Nat.reducePow, forall_eq_or_imp, true_and, and_imp, Prod.forall, List.filter_cons,
      implies_true, List.filter_cons_of_pos]
  have hvault : (d.c.acctOrEmpty vault).isInitSplTokenV1 :=
    by
    have h_use := ready.named
    have h_use_1 := ready.usable.1
    subst h_use
    simp_all only [List.mem_map, Prod.exists, exists_and_right, exists_eq_right, not_exists, ne_eq,
      List.mem_cons, Nat.reducePow, forall_eq_or_imp, true_and, Prod.forall, vaultOf]
  have hp_out : c''.acctOrEmpty d.pfl.key = d.after.acctOrEmpty d.pfl.key :=
    by
    have hp_dest : d.pfl.key ∉ (asking d.after rest).map (·.2) :=
      by
      have h_use := ask'
      have h_use_1 := hask
      have h_use_2 := canP.differ
      have h_use_3 : ∀ {x_0 : Pubkey}, (d.c.acctOrEmpty x_0).isInitSplTokenV1 → d.pfl.key ≠ x_0 :=
        portfolio_ne_token isP
      have h_use_4 := can
      have h_lem := @CanReceive.token
      have fwd :
        (d.c.acctOrEmpty d.dest.key).isInitSplTokenV1 ∧
          (d.c.acctOrEmpty d.dest.key).splMint = (dexAt d.c d.dex.key).quoteMint ∧
            (d.c.acctOrEmpty d.dest.key).splIsNative = 0 :=
        canP.token
      have fwd_1 : d.pfl.key ≠ vault := h_use_3 hvault
      simp_all only [List.mem_map, Prod.exists, exists_and_right, exists_eq_right, not_exists,
        ne_eq, List.mem_cons, Nat.reducePow, true_and, forall_eq_or_imp, Prod.forall,
        List.nodup_cons, List.not_mem_nil, or_false, not_or, false_or, not_false_eq_true,
        List.nodup_nil, and_self, and_true]
      intro x
      have fwd_1 : ¬d.pfl.key = vault := h_use_3 hvault
      simp_all only [not_false_eq_true]
      obtain ⟨left, right⟩ := can
      obtain ⟨left_1, right_1⟩ := h_use_2
      obtain ⟨left_2, right_2⟩ := fwd
      obtain ⟨left_1, right_3⟩ := left_1
      obtain ⟨left_3, right_1⟩ := right_1
      obtain ⟨left_4, right_2⟩ := right_2
      obtain ⟨left_5, right_3⟩ := right_3
      obtain ⟨left_3, right_4⟩ := left_3
      obtain ⟨left_6, right_1⟩ := right_1
      obtain ⟨left_7, right_3⟩ := right_3
      obtain ⟨left_8, right_4⟩ := right_4
      obtain ⟨left_6, right_5⟩ := left_6
      obtain ⟨left_9, right_1⟩ := right_1
      obtain ⟨left_10, right_3⟩ := right_3
      obtain ⟨left_11, right_4⟩ := right_4
      obtain ⟨left_12, right_5⟩ := right_5
      obtain ⟨left_9, right_6⟩ := left_9
      obtain ⟨left_13, right_1⟩ := right_1
      obtain ⟨left_14, right_3⟩ := right_3
      obtain ⟨left_15, right_5⟩ := right_5
      obtain ⟨left_16, right_6⟩ := right_6
      obtain ⟨left_13, right_7⟩ := left_13
      have fwd : ¬d.pfl.key = d.dest.key := h_use_3 left_2
      simp_all only [not_false_eq_true]
      apply Not.intro
      intro a
      (grind [CanReceive.token])
    have h_use := ihPost.2.2.2.2.2 d.pfl.key
    have h_use_1 := noP
    have h_use_2 := hp_dest
    have h_use_3 := portfolio_ne_token isP hvault
    have fwd : c''.acctOrEmpty d.pfl.key = (Attempt.after d).acctOrEmpty d.pfl.key :=
      h_use noP hp_dest h_use_3
    simp_all only [not_false_eq_true, ne_eq, List.mem_cons, Nat.reducePow, forall_eq_or_imp,
      true_and, Prod.forall, List.mem_map, Prod.exists, exists_eq_right, not_exists, exists_const,
      imp_self, exists_and_right]
  have hmoney : Headline.money c'' d.pfl.key = 0 :=
    by
    have hmoney_after : Headline.money d.after d.pfl.key = 0 :=
      by
      have h_use := pfl'
      have h_use_1 := nothing_locked ready.sane isP closedP
      simp_all only [List.mem_map, Prod.exists, exists_and_right, exists_eq_right, not_exists,
        ne_eq, portfolioAt, List.mem_cons, Nat.reducePow, forall_eq_or_imp, true_and, Prod.forall,
        Headline.money, UInt64.toNat_zero, Nat.add_zero]
    have h_use := hp_out
    have h_use_1 := hmoney_after
    simp_all only [List.mem_map, Prod.exists, exists_and_right, exists_eq_right, not_exists, ne_eq,
      portfolioAt, List.mem_cons, Nat.reducePow, forall_eq_or_imp, true_and, Prod.forall,
      Headline.money, UInt64.toNat_zero, Nat.zero_add, Nat.add_zero]
  have hls_head :
    Headline.money c'' d.pfl.key = 0 ∧
      positions c'' d.pfl.key = positions d.c d.pfl.key ∧
        portfolioAt c'' d.pfl.key = { portfolioAt d.c d.pfl.key with capital := 0 } :=
    by
    have h_use := hmoney
    have h_use_1 := hp_out
    have h_use_2 := pos'
    have h_use_3 := pfl'
    simp_all only [List.mem_map, Prod.exists, exists_and_right, exists_eq_right, not_exists, ne_eq,
      portfolioAt, positions, decide_not, List.mem_cons, Nat.reducePow, forall_eq_or_imp, true_and,
      Prod.forall, and_self]
  have hls_rest :
    ∀ l ∈ rest,
      Headline.money c'' l.1 = 0 ∧
        positions c'' l.1 = positions d.c l.1 ∧
          portfolioAt c'' l.1 = { portfolioAt d.c l.1 with capital := 0 } :=
    by
    intro l
    intro _
    have h_use := ihPost.2.2.2.2.1
    have h_use_1 := hrest
    rename_i a
    have fwd : (Attempt.after d).acctOrEmpty l.fst = d.c.acctOrEmpty l.fst := hrest l a
    have fwd_1 :
      Headline.money c'' l.fst = 0 ∧
        positions c'' l.fst = positions (Attempt.after d) l.fst ∧
          portfolioAt c'' l.fst =
            have __src := portfolioAt (Attempt.after d) l.fst;
            { reserved := __src.reserved, dex := __src.dex, owner := __src.owner,
              matcherCtx := __src.matcherCtx, capital := 0, totalLockedMm := __src.totalLockedMm,
              totalMm := __src.totalMm, totalIm := __src.totalIm } :=
      h_use l a
    simp_all only [List.mem_map, Prod.exists, exists_and_right, exists_eq_right, not_exists, ne_eq,
      portfolioAt, positions, decide_not, List.mem_cons, Nat.reducePow, forall_eq_or_imp, true_and,
      Prod.forall, implies_true, Headline.money, UInt64.toNat_zero, Nat.zero_add, Nat.add_zero,
      and_self, Nat.add_eq_zero_iff, and_true]
    obtain ⟨fst, snd⟩ := l
    obtain ⟨left, right⟩ := can
    obtain ⟨left_1, right_1⟩ := fwd_1
    obtain ⟨left_1, right_2⟩ := left_1
    obtain ⟨left_2, right_1⟩ := right_1
    simp_all only [UInt64.toNat_zero]
  have hls :
    ∀ l ∈ (d.pfl.key, d.dest.key) :: rest,
      Headline.money c'' l.1 = 0 ∧
        positions c'' l.1 = positions d.c l.1 ∧
          portfolioAt c'' l.1 = { portfolioAt d.c l.1 with capital := 0 } :=
    by
    intro l
    intro _
    have h_use := hls_head
    have h_use_1 := hls_rest
    simp_all only [List.mem_map, Prod.exists, exists_and_right, exists_eq_right, not_exists, ne_eq,
      List.mem_cons, Nat.reducePow, forall_eq_or_imp, true_and, Prod.forall, and_self, implies_true]
    obtain ⟨fst, snd⟩ := l
    obtain ⟨left, right⟩ := can
    obtain ⟨left_1, right_1⟩ := h_use
    obtain ⟨left_2, right_1⟩ := right_1
    simp_all only [Prod.mk.injEq]
    (grind [])
  have hout :
    ∀ k,
      k ∉ ((d.pfl.key, d.dest.key) :: rest).map (·.1) →
        k ∉ (asking d.c ((d.pfl.key, d.dest.key) :: rest)).map (·.2) →
          k ≠ vault → c''.acctOrEmpty k = d.c.acctOrEmpty k :=
    by
    intro k
    intro _
    intro _
    intro _
    have h_use := ihPost.2.2.2.2.2
    have h_use_1 := out
    have h_use_2 := hask
    have h_use_3 := ask'
    simp_all only [List.mem_map, Prod.exists, exists_and_right, exists_eq_right, not_exists, ne_eq,
      not_false_eq_true, implies_true, List.mem_cons, Nat.reducePow, forall_eq_or_imp, true_and,
      Prod.forall, exists_const, or_true, and_self, List.map_cons, not_or]
  have h_use := hls
  have h_use_1 := hout
  simp_all only [List.mem_map, Prod.exists, exists_and_right, exists_eq_right, not_exists, ne_eq,
    List.mem_cons, Nat.reducePow, forall_eq_or_imp, true_and, Prod.forall, or_true, and_self,
    implies_true, List.map_cons, not_or, exists_const, or_self, not_false_eq_true, and_imp,
    and_true]
  intro a b a_1
  obtain ⟨left, right⟩ := can
  obtain ⟨left_1, right_1⟩ := hls_head
  obtain ⟨left_2, right_1⟩ := right_1
  (grind [])

private theorem leave_cons_pos_join {vault : Pubkey} {rest : Leavers} {c'' : Chain}
    (d : Withdraw.Call) (ready : Payable d.c d.pid d.dex.key vault)
    (noP : d.pfl.key ∉ rest.map (·.1)) (isP : PortfolioOf d.c d.pid d.dex.key d.pfl.key)
    (closedP : NoOpenPosition d.c d.pfl.key) (someP : free d.c d.pfl.key ≠ 0)
    (canP : CanReceive d.c d.dex.key d.pfl.key d.dest.key)
    (atSg : d.sg = [(portfolioAt d.c d.pfl.key).owner])
    (atAmt : d.amount = (portfolioAt d.c d.pfl.key).capital) (ok : d.ok)
    (slot' : d.after.slot = d.c.slot)
    (tokTo : tokens d.after d.dest.key = tokens d.c d.dest.key + free d.c d.pfl.key)
    (tokV : tokens d.after vault + free d.c d.pfl.key = tokens d.c vault)
    (pfl' : portfolioAt d.after d.pfl.key = { portfolioAt d.c d.pfl.key with capital := 0 })
    (pos' : positions d.after d.pfl.key = positions d.c d.pfl.key)
    (out : ∀ k, k ≠ d.pfl.key → k ≠ d.dest.key → k ≠ vault →
      d.after.acctOrEmpty k = d.c.acctOrEmpty k)
    (eachRest : ∀ l ∈ rest, PortfolioOf d.c d.pid d.dex.key l.1 ∧ NoOpenPosition d.c l.1)
    (can : ∀ l ∈ asking d.c ((d.pfl.key, d.dest.key) :: rest),
      CanReceive d.c d.dex.key l.1 l.2 ∧
      tokens d.c l.2 + paidTo d.c (asking d.c ((d.pfl.key, d.dest.key) :: rest)) l.2 < 2 ^ 64)
    (hrest : ∀ l ∈ rest, d.after.acctOrEmpty l.1 = d.c.acctOrEmpty l.1)
    (ask' : asking d.after rest = asking d.c rest)
    (ihPost : LeavePost d.pid d.dex.key vault rest d.after c'') :
    LeavePost d.pid d.dex.key vault ((d.pfl.key, d.dest.key) :: rest) d.c c'' := by
  have hask :
    asking d.c ((d.pfl.key, d.dest.key) :: rest) = (d.pfl.key, d.dest.key) :: asking d.c rest :=
    by
    have h_use := someP
    have h_lem := @List.filter_cons.{0}
    simp_all only [List.mem_map, Prod.exists, exists_and_right, exists_eq_right, not_exists, ne_eq,
      not_false_eq_true, Prod.forall, asking, decide_not, decide_false, Bool.not_false, ↓reduceIte,
      List.mem_cons, List.mem_filter, Bool.not_eq_eq_eq_not, Bool.not_true, decide_eq_false_iff_not,
      Nat.reducePow, forall_eq_or_imp, true_and, and_imp, LeavePost, not_and, Decidable.not_not,
      List.filter_cons, implies_true, List.filter_cons_of_pos]
  have hleave : Leave d.pid d.dex.key d.c (asking d.c ((d.pfl.key, d.dest.key) :: rest)) c'' :=
    by
    have h_use :
      ∀ {x_0 : Leavers} {x_1 : Chain},
        Leave d.pid d.dex.key (Attempt.after d) x_0 x_1 →
          Leave d.pid d.dex.key d.c ((d.pfl.key, d.dest.key) :: x_0) x_1 :=
      Leave.step d rfl rfl rfl rfl atSg atAmt ok
    have h_use_1 := ihPost.1
    have h_use_2 := hask
    have h_use_3 := ask'
    have fwd :
      Leave d.pid d.dex.key d.c ((d.pfl.key, d.dest.key) :: asking (Attempt.after d) rest) c'' :=
      h_use h_use_1
    simp_all only [List.mem_map, Prod.exists, exists_and_right, exists_eq_right, not_exists, ne_eq,
      Prod.forall, List.mem_cons, Nat.reducePow, forall_eq_or_imp, true_and, LeavePost]
  have hslot : c''.slot = d.c.slot := by
    have h_use := ihPost.2.1
    have h_use_1 := slot'
    simp_all only [List.mem_map, Prod.exists, exists_and_right, exists_eq_right, not_exists, ne_eq,
      Prod.forall, List.mem_cons, Nat.reducePow, forall_eq_or_imp, true_and, LeavePost]
  have htoks :
    ∀ l ∈ asking d.c ((d.pfl.key, d.dest.key) :: rest),
      tokens c'' l.2 =
        tokens d.c l.2 + paidTo d.c (asking d.c ((d.pfl.key, d.dest.key) :: rest)) l.2 :=
    by
    intro l
    intro _
    have h_use :
      ∀ {x_0 x_1 : Pubkey},
        (x_0, x_1) ∈ asking d.c ((d.pfl.key, d.dest.key) :: rest) →
          CanReceive d.c d.dex.key x_0 x_1 →
            tokens c'' x_1 =
              tokens d.c x_1 + paidTo d.c (asking d.c ((d.pfl.key, d.dest.key) :: rest)) x_1 :=
      leave_cons_pos_tok ready isP someP canP out tokTo eachRest hrest ask' ihPost
    have h_use_1 := can
    rename_i a
    have fwd :
      CanReceive d.c d.dex.key l.fst l.snd ∧
        tokens d.c l.snd + paidTo d.c (asking d.c ((d.pfl.key, d.dest.key) :: rest)) l.snd <
          2 ^ 64 :=
      can l a
    simp_all only [List.mem_map, Prod.exists, exists_and_right, exists_eq_right, not_exists, ne_eq,
      Prod.forall, List.mem_cons, Nat.reducePow, true_and, forall_eq_or_imp, LeavePost,
      Prod.mk.injEq, and_self]
    obtain ⟨fst, snd⟩ := l
    obtain ⟨left, right⟩ := can
    obtain ⟨left_1, right_1⟩ := ihPost
    obtain ⟨left_2, right_2⟩ := fwd
    obtain ⟨left_3, right_1⟩ := right_1
    obtain ⟨left_4, right_1⟩ := right_1
    obtain ⟨left_5, right_1⟩ := right_1
    simp_all only [Prod.mk.injEq]
    (grind [LeavePost])
  have hsum :
    tokens c'' vault + (((d.pfl.key, d.dest.key) :: rest).map fun l => free d.c l.1).sum =
      tokens d.c vault :=
    by
    have hfree : (rest.map fun l => free d.after l.1) = rest.map fun l => free d.c l.1 :=
      by
      have h_use := hrest
      have h_lem := @List.map_congr_left.{0, 0}
      have fwd :
        Eq (α := List Nat)
          (List.map (fun (a : Pubkey × Pubkey) => tokens c'' a.snd)
            (asking d.c ((d.pfl.key, d.dest.key) :: rest)))
          (List.map
            (fun (a : Pubkey × Pubkey) =>
              tokens d.c a.snd + paidTo d.c (asking d.c ((d.pfl.key, d.dest.key) :: rest)) a.snd)
            (asking d.c ((d.pfl.key, d.dest.key) :: rest))) :=
        List.map_congr_left htoks
      have fwd_1 :
        Eq (α := List ChainAcct)
          (List.map (fun (a : Pubkey × Pubkey) => (Attempt.after d).acctOrEmpty a.fst) rest)
          (List.map (fun (a : Pubkey × Pubkey) => d.c.acctOrEmpty a.fst) rest) :=
        List.map_congr_left hrest
      simp_all only [List.mem_map, Prod.exists, exists_and_right, exists_eq_right, not_exists, free,
        portfolioAt, ne_eq, Prod.forall, List.mem_cons, Nat.reducePow, forall_eq_or_imp, true_and,
        implies_true, LeavePost, or_true, List.map_inj_left, List.map_cons, List.cons.injEq,
        Nat.add_left_cancel_iff]
      intro a b a_1
      obtain ⟨left, right⟩ := can
      obtain ⟨left_1, right_1⟩ := ihPost
      obtain ⟨left_2, right_2⟩ := htoks
      obtain ⟨left_3, right_1⟩ := right_1
      obtain ⟨left_4, right_1⟩ := right_1
      obtain ⟨left_5, right_1⟩ := right_1
      (grind [free, portfolioAt, List.map_congr_left, LeavePost])
    have h_use := ihPost.2.2.2.1
    have h_use_1 := tokV
    have h_use_2 := hfree
    simp_all only [List.mem_map, Prod.exists, exists_and_right, exists_eq_right, not_exists, ne_eq,
      Prod.forall, List.mem_cons, Nat.reducePow, forall_eq_or_imp, true_and, LeavePost, or_true,
      List.map_inj_left, List.map_cons, List.sum_cons]
    obtain ⟨left, right⟩ := can
    obtain ⟨left_1, right_1⟩ := ihPost
    obtain ⟨left_2, right_2⟩ := htoks
    obtain ⟨left_3, right_1⟩ := right_1
    obtain ⟨left_4, right_1⟩ := right_1
    obtain ⟨left_5, right_1⟩ := right_1
    (omega)
  have hpfls :
    (∀ l ∈ (d.pfl.key, d.dest.key) :: rest,
        Headline.money c'' l.1 = 0 ∧
          positions c'' l.1 = positions d.c l.1 ∧
            portfolioAt c'' l.1 = { portfolioAt d.c l.1 with capital := 0 }) ∧
      ∀ k,
        k ∉ ((d.pfl.key, d.dest.key) :: rest).map (·.1) →
          k ∉ (asking d.c ((d.pfl.key, d.dest.key) :: rest)).map (·.2) →
            k ≠ vault → c''.acctOrEmpty k = d.c.acctOrEmpty k :=
    by
    have h_use :=
      leave_cons_pos_pfls d ready noP isP closedP someP canP pfl' pos' out can hrest ask' ihPost
    simp_all only [List.mem_map, Prod.exists, exists_and_right, exists_eq_right, not_exists, ne_eq,
      Prod.forall, List.mem_cons, Nat.reducePow, forall_eq_or_imp, true_and, LeavePost, or_true,
      Rec.Portfolio.mk.injEq, List.map_cons, List.sum_cons, not_or, not_false_eq_true, implies_true,
      and_true, and_self]
    intro a b a_1
    obtain ⟨left, right⟩ := can
    obtain ⟨left_1, right_1⟩ := ihPost
    obtain ⟨left_2, right_2⟩ := htoks
    obtain ⟨left_3, right_3⟩ := h_use
    obtain ⟨left_4, right_1⟩ := right_1
    obtain ⟨left_3, right_4⟩ := left_3
    obtain ⟨left_5, right_1⟩ := right_1
    obtain ⟨left_6, right_4⟩ := right_4
    obtain ⟨left_7, right_1⟩ := right_1
    (grind [LeavePost])
  have h_use := hleave
  have h_use_1 := hslot
  have h_use_2 := htoks
  have h_use_3 := hsum
  have h_use_4 := hpfls
  simp_all only [List.mem_map, Prod.exists, exists_and_right, exists_eq_right, not_exists, ne_eq,
    Prod.forall, List.mem_cons, Nat.reducePow, forall_eq_or_imp, true_and, LeavePost, or_true,
    Rec.Portfolio.mk.injEq, Nat.add_left_cancel_iff, implies_true, List.map_cons, List.sum_cons,
    and_self, not_or, exists_const, or_self, not_false_eq_true, and_true]
  obtain ⟨left, right⟩ := can
  obtain ⟨left_1, right_1⟩ := ihPost
  obtain ⟨left_2, right_2⟩ := h_use_2
  obtain ⟨left_3, right_3⟩ := h_use_4
  obtain ⟨left_4, right_1⟩ := right_1
  obtain ⟨left_3, right_4⟩ := left_3
  obtain ⟨left_5, right_1⟩ := right_1
  obtain ⟨left_6, right_4⟩ := right_4
  obtain ⟨left_7, right_1⟩ := right_1
  (grind [LeavePost])

private theorem leave_cons_pos_step {vault : Pubkey} {rest : Leavers} (d : Withdraw.Call)
    (ready : Payable d.c d.pid d.dex.key vault) (noP : d.pfl.key ∉ rest.map (·.1))
    (isP : PortfolioOf d.c d.pid d.dex.key d.pfl.key)
    (closedP : NoOpenPosition d.c d.pfl.key) (someP : free d.c d.pfl.key ≠ 0)
    (canP : CanReceive d.c d.dex.key d.pfl.key d.dest.key)
    (atSg : d.sg = [(portfolioAt d.c d.pfl.key).owner])
    (atAmt : d.amount = (portfolioAt d.c d.pfl.key).capital) (ok : d.ok)
    (ready' : Payable d.after d.pid d.dex.key vault) (slot' : d.after.slot = d.c.slot)
    (tokTo : tokens d.after d.dest.key = tokens d.c d.dest.key + free d.c d.pfl.key)
    (tokV : tokens d.after vault + free d.c d.pfl.key = tokens d.c vault)
    (pfl' : portfolioAt d.after d.pfl.key = { portfolioAt d.c d.pfl.key with capital := 0 })
    (pos' : positions d.after d.pfl.key = positions d.c d.pfl.key)
    (out : ∀ k, k ≠ d.pfl.key → k ≠ d.dest.key → k ≠ vault →
      d.after.acctOrEmpty k = d.c.acctOrEmpty k)
    (eachRest : ∀ l ∈ rest, PortfolioOf d.c d.pid d.dex.key l.1 ∧ NoOpenPosition d.c l.1)
    (can : ∀ l ∈ asking d.c ((d.pfl.key, d.dest.key) :: rest),
      CanReceive d.c d.dex.key l.1 l.2 ∧
      tokens d.c l.2 + paidTo d.c (asking d.c ((d.pfl.key, d.dest.key) :: rest)) l.2 < 2 ^ 64)
    (ih : ∀ {c'}, Payable c' d.pid d.dex.key vault →
      (∀ l ∈ rest, PortfolioOf c' d.pid d.dex.key l.1 ∧ NoOpenPosition c' l.1) →
      (∀ l ∈ asking c' rest, CanReceive c' d.dex.key l.1 l.2 ∧
        tokens c' l.2 + paidTo c' (asking c' rest) l.2 < 2 ^ 64) →
      ∃ c'', LeavePost d.pid d.dex.key vault rest c' c'') :
    ∃ c'', LeavePost d.pid d.dex.key vault ((d.pfl.key, d.dest.key) :: rest) d.c c'' := by
  have hdest :
    (d.after.acctOrEmpty d.dest.key).isInitSplTokenV1 ∧
      (d.after.acctOrEmpty d.dest.key).splMint = (dexAt d.c d.dex.key).quoteMint ∧
        (d.after.acctOrEmpty d.dest.key).splIsNative = 0 ∧
          (d.after.acctOrEmpty d.dest.key).lamports ≠ 0 ∧
            (d.after.acctOrEmpty d.dest.key).executable = false :=
    by
    have h_use := withdraw_dest_lives ok ready.usable ready.named ready.lives canP
    simp_all only [List.mem_map, Prod.exists, exists_and_right, exists_eq_right, not_exists, ne_eq,
      Prod.forall, Nat.reducePow, not_false_eq_true, and_self]
  have hcan_split :
    ∀ l ∈ asking d.c rest,
      CanReceive d.c d.dex.key l.1 l.2 ∧
        tokens d.c l.2 + (if l.2 = d.dest.key then free d.c d.pfl.key else 0) +
            paidTo d.c (asking d.c rest) l.2 <
          2 ^ 64 :=
    by
    intro l
    intro _
    have hask :
      asking d.c ((d.pfl.key, d.dest.key) :: rest) = (d.pfl.key, d.dest.key) :: asking d.c rest :=
      by
      have h_use := someP
      have h_lem := @List.filter_cons.{0}
      simp_all only [List.mem_map, Prod.exists, exists_and_right, exists_eq_right, not_exists,
        ne_eq, not_false_eq_true, Prod.forall, asking, decide_not, decide_false, Bool.not_false,
        ↓reduceIte, List.mem_cons, List.mem_filter, Bool.not_eq_eq_eq_not, Bool.not_true,
        decide_eq_false_iff_not, Nat.reducePow, forall_eq_or_imp, true_and, and_imp,
        List.filter_cons, implies_true, List.filter_cons_of_pos]
    have h_use := can
    have h_use_1 := hask
    have h_use_2 :
      ∀ {x_0 : Pubkey} (k : Pubkey),
        paidTo d.c (asking d.c ((d.pfl.key, x_0) :: rest)) k =
          (if x_0 = k then free d.c d.pfl.key else 0) + paidTo d.c (asking d.c rest) k :=
      paidTo_cons_pos rest someP
    simp_all only [List.mem_map, Prod.exists, exists_and_right, exists_eq_right, not_exists, ne_eq,
      Prod.forall, List.mem_cons, Nat.reducePow, true_and, forall_eq_or_imp, and_self, gt_iff_lt]
    obtain ⟨fst, snd⟩ := l
    obtain ⟨left, right⟩ := can
    obtain ⟨left_1, right_1⟩ := hdest
    obtain ⟨left_2, right_1⟩ := right_1
    obtain ⟨left_3, right_1⟩ := right_1
    obtain ⟨left_4, right_1⟩ := right_1
    simp_all only
    (grind [])
  have hpres :
    (∀ l ∈ rest, PortfolioOf d.after d.pid d.dex.key l.1 ∧ NoOpenPosition d.after l.1) ∧
      asking d.after rest = asking d.c rest ∧
        ∀ l ∈ asking d.after rest,
          CanReceive d.after d.dex.key l.1 l.2 ∧
            tokens d.after l.2 + paidTo d.after (asking d.after rest) l.2 < 2 ^ 64 :=
    by
    have h_use := leave_step_preserves ready isP canP hdest out tokTo noP eachRest hcan_split
    simp_all only [List.mem_map, Prod.exists, exists_and_right, exists_eq_right, not_exists, ne_eq,
      Prod.forall, Nat.reducePow, true_and]
    obtain ⟨left, right⟩ := hdest
    obtain ⟨left_1, right_1⟩ := h_use
    obtain ⟨left_2, right⟩ := right
    obtain ⟨left_3, right_1⟩ := right_1
    obtain ⟨left_4, right⟩ := right
    obtain ⟨left_5, right⟩ := right
    simp_all only
    (grind [])
  have hrest_eq :
    d.after.acctOrEmpty d.dex.key = d.c.acctOrEmpty d.dex.key ∧
      ∀ l ∈ rest, d.after.acctOrEmpty l.1 = d.c.acctOrEmpty l.1 :=
    by
    have h_use := leave_step_rest_untouched ready isP canP out noP eachRest
    simp_all only [List.mem_map, Prod.exists, exists_and_right, exists_eq_right, not_exists, ne_eq,
      Prod.forall, Nat.reducePow, true_and]
    intro a b a_1
    obtain ⟨left, right⟩ := hdest
    obtain ⟨left_1, right_1⟩ := hpres
    obtain ⟨left_2, right_2⟩ := h_use
    obtain ⟨left_3, right⟩ := right
    obtain ⟨left_4, right_1⟩ := right_1
    obtain ⟨left_5, right⟩ := right
    obtain ⟨left_6, right⟩ := right
    simp_all only
    (grind [])
  have h_use :
    ∀ {x_0 : Chain},
      LeavePost d.pid d.dex.key vault rest (Attempt.after d) x_0 →
        LeavePost d.pid d.dex.key vault ((d.pfl.key, d.dest.key) :: rest) d.c x_0 :=
    leave_cons_pos_join d ready noP isP closedP someP canP atSg atAmt ok slot' tokTo tokV pfl' pos'
      out eachRest can hrest_eq.2 hpres.2.1
  set_option tactic.hygienic false in cases h_case_56 : ih ready' hpres.1 hpres.2.2
  have fwd : LeavePost d.pid d.dex.key vault ((d.pfl.key, d.dest.key) :: rest) d.c w := h_use h
  simp_all only [List.mem_map, Prod.exists, exists_and_right, exists_eq_right, not_exists, ne_eq,
    Prod.forall, Nat.reducePow, and_self, implies_true]
  simp_all only [Prod.forall, Nat.reducePow]
  have fwd : LeavePost d.pid d.dex.key vault ((d.pfl.key, d.dest.key) :: rest) d.c w := h_use h
  simp_all only
  obtain ⟨left, right⟩ := hpres
  obtain ⟨left_1, right_1⟩ := hdest
  obtain ⟨left_2, right_2⟩ := hrest_eq
  obtain ⟨left_3, right⟩ := right
  obtain ⟨left_4, right_1⟩ := right_1
  obtain ⟨left_5, right_1⟩ := right_1
  obtain ⟨left_6, right_1⟩ := right_1
  simp_all only
  (grind [])

private theorem leave_cons_pos {pid dex vault p to : Pubkey} {rest : Leavers} {c : Chain}
    (ready : Payable c pid dex vault) (noP : p ∉ rest.map (·.1))
    (isP : PortfolioOf c pid dex p) (closedP : NoOpenPosition c p) (someP : free c p ≠ 0)
    (eachRest : ∀ l ∈ rest, PortfolioOf c pid dex l.1 ∧ NoOpenPosition c l.1)
    (can : ∀ l ∈ asking c ((p, to) :: rest), CanReceive c dex l.1 l.2 ∧
      tokens c l.2 + paidTo c (asking c ((p, to) :: rest)) l.2 < 2 ^ 64)
    (ih : ∀ {c'}, Payable c' pid dex vault →
      (∀ l ∈ rest, PortfolioOf c' pid dex l.1 ∧ NoOpenPosition c' l.1) →
      (∀ l ∈ asking c' rest, CanReceive c' dex l.1 l.2 ∧
        tokens c' l.2 + paidTo c' (asking c' rest) l.2 < 2 ^ 64) →
      ∃ c'', LeavePost pid dex vault rest c' c'') :
    ∃ c'', LeavePost pid dex vault ((p, to) :: rest) c c'' := by
  have hmem_p : (p, to) ∈ asking c ((p, to) :: rest) :=
    by
    have h_use := someP
    have h_lem := @List.filter_cons.{0}
    have h_lem_1 := @leave_cons_pos_step
    simp_all only [List.mem_map, Prod.exists, exists_and_right, exists_eq_right, not_exists, ne_eq,
      not_false_eq_true, Prod.forall, asking, decide_not, decide_false, Bool.not_false, ↓reduceIte,
      List.mem_cons, List.mem_filter, Bool.not_eq_eq_eq_not, Bool.not_true, decide_eq_false_iff_not,
      Nat.reducePow, forall_eq_or_imp, and_imp, List.filter_cons, implies_true,
      List.filter_cons_of_pos, true_and, and_true, or_false]
  have hcanP :
    CanReceive c dex p to ∧ tokens c to + paidTo c (asking c ((p, to) :: rest)) to < 2 ^ 64 :=
    by
    have h_use := can (p, to) hmem_p
    have h_lem := @leave_cons_pos_step
    simp_all only [List.mem_map, Prod.exists, exists_and_right, exists_eq_right, not_exists, ne_eq,
      Prod.forall, Nat.reducePow, true_and, and_self]
  have hroom : tokens c to + free c p < 2 ^ 64 :=
    by
    have h_use := hcanP.2
    have h_use_1 :
      ∀ {x_0 : Pubkey},
        paidTo c (asking c ((p, x_0) :: rest)) to =
          (if x_0 = to then free c p else 0) + paidTo c (asking c rest) to :=
      paidTo_cons_pos rest someP to
    have h_lem := @leave_cons_pos_step
    simp_all only [List.mem_map, Prod.exists, exists_and_right, exists_eq_right, not_exists, ne_eq,
      Prod.forall, Nat.reducePow, ↓reduceIte, true_and, gt_iff_lt]
    (omega)
  set_option tactic.hygienic false in
    cases h_case_66 : one_leaves ready isP closedP someP hcanP.1 hroom
  have h_lem := @leave_cons_pos_step
  simp_all only [List.mem_map, Prod.exists, exists_and_right, exists_eq_right, not_exists,
    Prod.forall, Nat.reducePow, ne_eq]
  simp_all only [ne_eq, Nat.reducePow, true_and]
  obtain ⟨left, right⟩ := h
  obtain ⟨left_1, right⟩ := right
  obtain ⟨left_2, right⟩ := right
  obtain ⟨left_3, right⟩ := right
  obtain ⟨left_4, right⟩ := right
  obtain ⟨left_5, right⟩ := right
  obtain ⟨left_6, right⟩ := right
  obtain ⟨left_7, right⟩ := right
  obtain ⟨left_8, right⟩ := right
  obtain ⟨left_9, right⟩ := right
  obtain ⟨left_10, right⟩ := right
  obtain ⟨left_11, right⟩ := right
  obtain ⟨left_12, right⟩ := right
  obtain ⟨left_13, right⟩ := right
  subst left left_1 left_2 left_3 left_4
  (grind [leave_cons_pos_step])

private theorem leave_step_cons {pid dex vault p to : Pubkey} {rest : Leavers} {c : Chain}
    (ready : Payable c pid dex vault) (noP : p ∉ rest.map (·.1))
    (isP : PortfolioOf c pid dex p) (closedP : NoOpenPosition c p)
    (eachRest : ∀ l ∈ rest, PortfolioOf c pid dex l.1 ∧ NoOpenPosition c l.1)
    (can : ∀ l ∈ asking c ((p, to) :: rest), CanReceive c dex l.1 l.2 ∧
      tokens c l.2 + paidTo c (asking c ((p, to) :: rest)) l.2 < 2 ^ 64)
    (ih : ∀ {c'}, Payable c' pid dex vault →
      (∀ l ∈ rest, PortfolioOf c' pid dex l.1 ∧ NoOpenPosition c' l.1) →
      (∀ l ∈ asking c' rest, CanReceive c' dex l.1 l.2 ∧
        tokens c' l.2 + paidTo c' (asking c' rest) l.2 < 2 ^ 64) →
      ∃ c'', LeavePost pid dex vault rest c' c'') :
    ∃ c'', LeavePost pid dex vault ((p, to) :: rest) c c'' := by
  by_cases h_case_57 : free c p = 0
  · have h_lem := @leave_cons_zero_step
    have h_lem_1 := @leave_cons_pos
    have fwd : ∃ (c'' : Chain), LeavePost pid dex vault ((p, to) :: rest) c c'' :=
      leave_cons_zero_step ready noP isP closedP h_case_57 eachRest can @ih
    simp_all only [List.mem_map, Prod.exists, exists_and_right, exists_eq_right, not_exists,
      Prod.forall, Nat.reducePow, exists_const, not_false_eq_true, ne_eq, implies_true]
  · have h_lem := @leave_cons_zero_step
    have h_lem_1 := @leave_cons_pos
    have fwd : ∃ (c'' : Chain), LeavePost pid dex vault ((p, to) :: rest) c c'' :=
      leave_cons_pos ready noP isP closedP h_case_57 eachRest can @ih
    simp_all only [List.mem_map, Prod.exists, exists_and_right, exists_eq_right, not_exists,
      Prod.forall, Nat.reducePow, exists_const, not_false_eq_true, ne_eq, implies_true]

private theorem leave_from_payable {pid dex vault : Pubkey} : ∀ (todo : Leavers) {c : Chain},
    Payable c pid dex vault → (todo.map (·.1)).Nodup →
    (∀ l ∈ todo, PortfolioOf c pid dex l.1 ∧ NoOpenPosition c l.1) →
    (∀ l ∈ asking c todo, CanReceive c dex l.1 l.2 ∧ tokens c l.2 + paidTo c (asking c todo) l.2 < 2 ^ 64) →
    ∃ c', LeavePost pid dex vault todo c c' := by
  intro todo
  intro c
  intro _
  intro _
  intro _
  intro _
  set_option tactic.hygienic false in induction todo generalizing c
  · have h_lem := @leave_nil
    have h_lem_1 := @leave_step_cons
    simp_all only [List.map_nil, List.nodup_nil, List.not_mem_nil, false_implies, implies_true,
      Nat.reducePow, Prod.forall, List.mem_map, Prod.exists, exists_and_right, exists_eq_right,
      not_exists]
    apply Exists.intro
    · apply h_lem
  · have h_lem := @leave_nil
    have h_lem_1 := @leave_step_cons
    rename_i a_1 a_2 a_3
    simp_all only [Prod.forall, Nat.reducePow, List.map_cons, List.nodup_cons, List.mem_map,
      Prod.exists, exists_and_right, exists_eq_right, not_exists, List.mem_cons, forall_eq_or_imp,
      not_false_eq_true, implies_true, forall_const]
    obtain ⟨fst, snd⟩ := head
    obtain ⟨left, right⟩ := a_1
    obtain ⟨left_1, right_1⟩ := a_2
    obtain ⟨left_1, right_2⟩ := left_1
    simp_all only [not_false_eq_true, implies_true]
    (grind [leave_nil, leave_step_cons])

private theorem market_ne_token {c : Chain} {pid dex m t : Pubkey}
    (isM : MarketOf c pid dex m) (isT : (c.acctOrEmpty t).isInitSplTokenV1) : m ≠ t := by
  have h_use := isM.2.1
  have h_use_1 := isT.2.1
  simp_all only [MarketOf, true_and, ne_eq]
  obtain ⟨left, right⟩ := isM
  obtain ⟨left_1, right⟩ := right
  subst left right
  apply Not.intro
  intro a
  subst a
  simp_all only
  exact absurd h_use (by decide)

private theorem dex_ne_market {c : Chain} {pid dex m : Pubkey}
    (isD : DexOf c pid dex) (isM : MarketOf c pid dex m) : dex ≠ m := by
  have h_use := isD.2.1
  have h_use_1 := isM.2.1
  simp_all only [DexOf, true_and, MarketOf, ne_eq]
  obtain ⟨left, right⟩ := isD
  obtain ⟨left_1, right_1⟩ := isM
  obtain ⟨left_2, right_1⟩ := right_1
  subst left right_1
  apply Not.intro
  intro a
  simp_all only
  exact absurd h_use (by decide)

private theorem paidTo_le_vault {c c₁ : Chain} {pid dex : Pubkey} {holders : List Pubkey}
    (into : Pubkey → Pubkey) (once : holders.Nodup) (sane₁ : Sane c₁ pid dex)
    (backed₁ : VaultCovers c₁ pid dex (vaultOf c dex))
    (hp₁ : ∀ p ∈ holders, PortfolioOf c₁ pid dex p ∧ positions c₁ p = [])
    (vaultSame : tokens c₁ (vaultOf c dex) = tokens c (vaultOf c dex)) (k : Pubkey) :
    paidTo c₁ (holders.map fun p => (p, into p)) k ≤ tokens c (vaultOf c dex) := by
  have hle :
    paidTo c₁ (holders.map fun p => (p, into p)) k ≤
      ((holders.map fun p => (p, into p)).map fun l => free c₁ l.1).sum :=
    by
    have h_lem := @paidTo_le_sum
    simp_all only [List.map_map, ge_iff_le]
    (grind [paidTo_le_sum, owedByAll])
  have hmap :
    ((holders.map fun p => (p, into p)).map fun l => free c₁ l.1) = holders.map (free c₁) :=
    by
    have h_lem := @List.map_map.{0, 0, 0}
    simp_all only [List.map_map, implies_true, List.map_inj_left, Function.comp_apply]
  have heq : holders.map (free c₁) = holders.map (owedBy c₁ pid dex) :=
    by
    have h_use :
      ∀ {x_0 : Pubkey},
        PortfolioOf c₁ pid dex x_0 →
          NoOpenPosition c₁ x_0 →
            free c₁ x_0 = Headline.money c₁ x_0 ∧ Headline.money c₁ x_0 = owedBy c₁ pid dex x_0 :=
      free_eq_money sane₁
    have h_use_1 := hp₁
    have h_lem := @List.map_congr_left.{0, 0}
    simp_all only [and_self, implies_true, List.map_map, Function.comp_apply, NoOpenPosition,
      List.map_inj_left, List.not_mem_nil, false_implies]
  have h_use := hle
  have h_use_1 := hmap
  have h_use_2 := heq
  have h_use_3 := backed₁ holders once
  have h_use_4 := vaultSame
  simp_all only [List.map_map, List.map_inj_left, Function.comp_apply, implies_true, owedByAll,
    ge_iff_le]
  (omega)

private theorem release_preserves_leavers {dep : Deployment} {c c₁ : Chain} {dex mkt : Pubkey}
    {holders : List Pubkey} (into : Pubkey → Pubkey)
    (dead : DeadMarket dep c dex mkt) (all : Holders c dep.progId dex mkt holders)
    (order : TokenInOrder c dex) (pay₁ : Payable c₁ dep.progId dex (vaultOf c dex))
    (hp₁ : ∀ p ∈ holders, PortfolioOf c₁ dep.progId dex p ∧ positions c₁ p = [] ∧
      (portfolioAt c₁ p).owner = (portfolioAt c p).owner)
    (other₁ : ∀ k, ¬ MarketOf c dep.progId dex k → ¬ PortfolioOf c dep.progId dex k →
      c₁.acctOrEmpty k = c.acctOrEmpty k)
    (recv : ∀ p ∈ holders, CanReceive c dex p (into p) ∧
      tokens c (into p) + tokens c (vaultOf c dex) < 2 ^ 64) :
    let leavers := holders.map fun p => (p, into p)
    (leavers.map (·.1)).Nodup ∧
      (∀ l ∈ leavers, PortfolioOf c₁ dep.progId dex l.1 ∧ NoOpenPosition c₁ l.1) ∧
      (∀ l ∈ asking c₁ leavers, CanReceive c₁ dex l.1 l.2 ∧
        tokens c₁ l.2 + paidTo c₁ (asking c₁ leavers) l.2 < 2 ^ 64) ∧
      ∀ p ∈ holders, tokens c₁ (into p) = tokens c (into p) ∧ free c₁ p = Headline.money c₁ p := by
  intro leavers
  have hpay₀ : Payable c dep.progId dex (vaultOf c dex) :=
    by
    have h_use := payable dead.1 dead.2.1 dead.2.2.1 order
    simp_all only [Nat.reducePow]
  have hdex : c₁.acctOrEmpty dex = c.acctOrEmpty dex :=
    by
    have h_use := other₁ dex
    have h_use_1 : ∀ {x_0 : Pubkey}, MarketOf c dep.progId dex x_0 → dex ≠ x_0 :=
      dex_ne_market dead.2.1
    have h_use_2 : ∀ {x_0 : Pubkey}, PortfolioOf c dep.progId dex x_0 → dex ≠ x_0 :=
      dex_ne_portfolio dead.2.1
    simp_all only [Nat.reducePow, not_false_eq_true, implies_true, ne_eq]
    (grind [])
  have hvault_eq : c₁.acctOrEmpty (vaultOf c dex) = c.acctOrEmpty (vaultOf c dex) :=
    by
    have h_use := other₁ (vaultOf c dex)
    have h_use_1 :
      ∀ (x_0 x_1 x_2 : Pubkey), MarketOf c x_0 x_1 x_2 → x_2 ≠ (dexAt c dex).vaultPda :=
      fun (x_0 x_1 x_2 : Pubkey) (x_3 : MarketOf c x_0 x_1 x_2) =>
      market_ne_token x_3 hpay₀.usable.left
    have h_use_2 :
      ∀ (x_0 x_1 x_2 : Pubkey), PortfolioOf c x_0 x_1 x_2 → x_2 ≠ (dexAt c dex).vaultPda :=
      fun (x_0 x_1 x_2 : Pubkey) (x_3 : PortfolioOf c x_0 x_1 x_2) =>
      portfolio_ne_token x_3 hpay₀.usable.left
    simp_all only [Nat.reducePow, not_false_eq_true, implies_true, ne_eq]
    apply other₁
    · apply Not.intro
      intro a
      have fwd : ¬vaultOf c dex = (dexAt c dex).vaultPda := h_use_1 dep.progId dex (vaultOf c dex) a
      apply h_use_1
      · exact a
      · rfl
    · apply Not.intro
      intro a
      have fwd : ¬vaultOf c dex = (dexAt c dex).vaultPda := h_use_2 dep.progId dex (vaultOf c dex) a
      apply h_use_2
      · exact a
      · rfl
  have hvault_tok : tokens c₁ (vaultOf c dex) = tokens c (vaultOf c dex) :=
    by
    have h_use := hvault_eq
    simp_all only [tokens, Nat.reducePow]
  have hto_eq : ∀ p ∈ holders, c₁.acctOrEmpty (into p) = c.acctOrEmpty (into p) :=
    by
    intro p
    intro _
    have h_use := other₁
    have h_use_1 := recv
    have h_lem := @market_ne_token
    have h_lem_1 := @portfolio_ne_token
    have h_lem_2 := @CanReceive.token
    rename_i a
    have fwd :
      PortfolioOf c₁ dep.progId dex p ∧
        positions c₁ p = [] ∧ (portfolioAt c₁ p).owner = (portfolioAt c p).owner :=
      hp₁ p a
    have fwd_1 :
      CanReceive c dex p (into p) ∧ tokens c (into p) + tokens c (vaultOf c dex) < 2 ^ 64 :=
      recv p a
    simp_all only [not_false_eq_true, implies_true, Nat.reducePow, and_self, ne_eq]
    (grind [market_ne_token, portfolio_ne_token, CanReceive.token])
  have hto_tok : ∀ p ∈ holders, tokens c₁ (into p) = tokens c (into p) :=
    by
    intro p
    intro _
    have h_use := hto_eq
    rename_i a
    have fwd :
      PortfolioOf c₁ dep.progId dex p ∧
        positions c₁ p = [] ∧ (portfolioAt c₁ p).owner = (portfolioAt c p).owner :=
      hp₁ p a
    have fwd_1 : c₁.acctOrEmpty (into p) = c.acctOrEmpty (into p) := hto_eq p a
    have fwd_2 :
      CanReceive c dex p (into p) ∧ tokens c (into p) + tokens c (vaultOf c dex) < 2 ^ 64 :=
      recv p a
    simp_all only [tokens, Nat.reducePow, implies_true, and_self]
  have hnodup : ((holders.map fun p => (p, into p)).map (·.1)).Nodup :=
    by
    have h_use := all.1
    have h_lem := @List.map_map.{0, 0, 0}
    simp_all only [Nat.reducePow, List.map_map, implies_true]
    (grind [List.map_map])
  have heach :
    ∀ l ∈ holders.map fun p => (p, into p),
      PortfolioOf c₁ dep.progId dex l.1 ∧ NoOpenPosition c₁ l.1 :=
    by
    intro l
    intro _
    have h_use := hp₁
    rename_i a
    simp_all only [and_self, implies_true, Nat.reducePow, List.map_map, List.mem_map,
      NoOpenPosition]
    obtain ⟨fst, snd⟩ := l
    obtain ⟨w, h⟩ := a
    obtain ⟨left, right⟩ := h
    have fwd : c₁.acctOrEmpty (into w) = c.acctOrEmpty (into w) := hto_eq w left
    have fwd_1 : tokens c₁ (into w) = tokens c (into w) := hto_tok w left
    have fwd_2 :
      CanReceive c dex w (into w) ∧
        tokens c (into w) + tokens c (vaultOf c dex) < 18446744073709551616 :=
      recv w left
    have fwd_3 :
      PortfolioOf c₁ dep.progId dex w ∧
        positions c₁ w = [] ∧ (portfolioAt c₁ w).owner = (portfolioAt c w).owner :=
      h_use w left
    simp_all only [Prod.mk.injEq, List.not_mem_nil, false_implies, implies_true, and_self]
  have hcan : ∀ l ∈ asking c₁ (holders.map fun p => (p, into p)), CanReceive c₁ dex l.1 l.2 :=
    by
    intro l
    intro _
    have h_use := recv
    have h_use_1 := hto_eq
    have h_use_2 := hdex
    have h_use_3 := hp₁
    have h_lem := @List.mem_filter.{0}
    rename_i a
    simp_all only [vaultOf, dexAt, portfolioAt, true_and, Nat.reducePow, implies_true, List.map_map,
      List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂, asking, ne_eq,
      decide_not, Bool.not_eq_eq_eq_not, Bool.not_true, decide_eq_false_iff_not, and_true,
      List.mem_filter]
    obtain ⟨fst, snd⟩ := l
    obtain ⟨left, right⟩ := a
    obtain ⟨w, h⟩ := left
    obtain ⟨left, right_1⟩ := h
    have fwd :
      (Rec.Portfolio.readBytes (c₁.acctOrEmpty w).data).owner =
        (Rec.Portfolio.readBytes (c.acctOrEmpty w).data).owner :=
      hp₁ w left
    have fwd_1 : tokens c₁ (into w) = tokens c (into w) := hto_tok w left
    have fwd_2 :
      tokens c (into w) + tokens c (Rec.Dex.readBytes (c.acctOrEmpty dex).data).vaultPda <
        18446744073709551616 :=
      recv w left
    have fwd_3 : CanReceive c dex w (into w) := h_use w left
    have fwd_4 : c₁.acctOrEmpty (into w) = c.acctOrEmpty (into w) := h_use_1 w left
    have fwd_5 : PortfolioOf c₁ dep.progId dex w ∧ positions c₁ w = [] := h_use_3 w left
    simp_all only [Prod.mk.injEq, and_self]
    have fwd :
      (Rec.Portfolio.readBytes (c₁.acctOrEmpty fst).data).owner =
        (Rec.Portfolio.readBytes (c.acctOrEmpty fst).data).owner :=
      hp₁ fst left
    have fwd_1 : tokens c₁ (into fst) = tokens c (into fst) := hto_tok fst left
    have fwd_2 :
      tokens c (into fst) + tokens c (Rec.Dex.readBytes (c.acctOrEmpty dex).data).vaultPda <
        18446744073709551616 :=
      recv fst left
    have fwd_3 : CanReceive c dex fst (into fst) := h_use fst left
    have fwd_4 : c₁.acctOrEmpty (into fst) = c.acctOrEmpty (into fst) := h_use_1 fst left
    have fwd_5 : PortfolioOf c₁ dep.progId dex fst ∧ positions c₁ fst = [] := h_use_3 fst left
    simp_all only [and_self]
    obtain ⟨left_1, right_1⟩ := right_1
    subst left_1 right_1
    have fwd :
      (Rec.Portfolio.readBytes (c₁.acctOrEmpty w).data).owner =
        (Rec.Portfolio.readBytes (c.acctOrEmpty w).data).owner :=
      hp₁ w left
    have fwd_1 : tokens c₁ (into w) = tokens c (into w) := hto_tok w left
    have fwd_2 :
      tokens c (into w) + tokens c (Rec.Dex.readBytes (c.acctOrEmpty dex).data).vaultPda <
        18446744073709551616 :=
      recv w left
    have fwd_3 : CanReceive c dex w (into w) := h_use w left
    have fwd_4 : c₁.acctOrEmpty (into w) = c.acctOrEmpty (into w) := h_use_1 w left
    have fwd_5 : PortfolioOf c₁ dep.progId dex w ∧ positions c₁ w = [] := h_use_3 w left
    simp_all only [and_self]
    (grind [CanReceive, dexAt, vaultOf, portfolioAt, asking])
  have hroom :
    ∀ l ∈ asking c₁ (holders.map fun p => (p, into p)),
      tokens c₁ l.2 + paidTo c₁ (asking c₁ (holders.map fun p => (p, into p))) l.2 < 2 ^ 64 :=
    by
    intro l
    intro _
    have h_use := hto_tok
    have h_use_1 := paidTo_le_vault into all.1 pay₁.sane pay₁.backed
    have h_use_2 := hp₁
    have h_use_3 := hvault_tok
    have h_use_4 := recv
    have h_lem := @List.mem_filter.{0}
    have h_lem_1 := @paidTo_asking
    rename_i a
    have fwd : CanReceive c₁ dex l.fst l.snd := hcan l a
    simp_all only [and_self, implies_true, Nat.reducePow, List.map_map, List.mem_map,
      forall_exists_index, and_imp, forall_apply_eq_imp_iff₂, true_and, asking, ne_eq, decide_not,
      Bool.not_eq_eq_eq_not, Bool.not_true, decide_eq_false_iff_not, forall_const, List.mem_filter,
      gt_iff_lt]
    obtain ⟨fst, snd⟩ := l
    obtain ⟨left, right⟩ := a
    obtain ⟨w, h⟩ := left
    obtain ⟨left, right_1⟩ := h
    have fwd_1 : c₁.acctOrEmpty (into w) = c.acctOrEmpty (into w) := hto_eq w left
    have fwd_2 : tokens c₁ (into w) = tokens c (into w) := h_use w left
    have fwd_3 :
      PortfolioOf c₁ dep.progId dex w ∧
        positions c₁ w = [] ∧ (portfolioAt c₁ w).owner = (portfolioAt c w).owner :=
      h_use_2 w left
    have fwd_4 :
      CanReceive c dex w (into w) ∧
        tokens c (into w) + tokens c (vaultOf c dex) < 18446744073709551616 :=
      h_use_4 w left
    simp_all only [Prod.mk.injEq, and_self]
    have fwd_1 : c₁.acctOrEmpty (into fst) = c.acctOrEmpty (into fst) := hto_eq fst left
    have fwd_2 : tokens c₁ (into fst) = tokens c (into fst) := h_use fst left
    have fwd_3 :
      PortfolioOf c₁ dep.progId dex fst ∧
        positions c₁ fst = [] ∧ (portfolioAt c₁ fst).owner = (portfolioAt c fst).owner :=
      h_use_2 fst left
    have fwd_4 :
      CanReceive c dex fst (into fst) ∧
        tokens c (into fst) + tokens c (vaultOf c dex) < 18446744073709551616 :=
      h_use_4 fst left
    simp_all only [and_self]
    obtain ⟨left_1, right_1⟩ := right_1
    subst left_1 right_1
    have fwd_1 : c₁.acctOrEmpty (into w) = c.acctOrEmpty (into w) := hto_eq w left
    have fwd_2 : tokens c₁ (into w) = tokens c (into w) := h_use w left
    have fwd_3 :
      PortfolioOf c₁ dep.progId dex w ∧
        positions c₁ w = [] ∧ (portfolioAt c₁ w).owner = (portfolioAt c w).owner :=
      h_use_2 w left
    have fwd_4 :
      CanReceive c dex w (into w) ∧
        tokens c (into w) + tokens c (vaultOf c dex) < 18446744073709551616 :=
      h_use_4 w left
    simp_all only [not_false_eq_true, and_self]
    (grind [asking, paidTo_asking])
  have hfree : ∀ p ∈ holders, free c₁ p = Headline.money c₁ p :=
    by
    intro p
    intro _
    have h_use :
      ∀ {x_0 : Pubkey},
        PortfolioOf c₁ dep.progId dex x_0 →
          NoOpenPosition c₁ x_0 →
            free c₁ x_0 = Headline.money c₁ x_0 ∧
              Headline.money c₁ x_0 = owedBy c₁ dep.progId dex x_0 :=
      free_eq_money pay₁.sane
    have h_use_1 := hp₁
    rename_i a
    have fwd :
      PortfolioOf c₁ dep.progId dex p ∧
        positions c₁ p = [] ∧ (portfolioAt c₁ p).owner = (portfolioAt c p).owner :=
      hp₁ p a
    have fwd_1 : c₁.acctOrEmpty (into p) = c.acctOrEmpty (into p) := hto_eq p a
    have fwd_2 : tokens c₁ (into p) = tokens c (into p) := hto_tok p a
    have fwd_3 :
      CanReceive c dex p (into p) ∧ tokens c (into p) + tokens c (vaultOf c dex) < 2 ^ 64 :=
      recv p a
    simp_all only [and_self, implies_true, Nat.reducePow, List.map_map, List.mem_map,
      NoOpenPosition, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂, List.not_mem_nil,
      false_implies, Prod.forall]
  have h_use := hnodup
  have h_use_1 := heach
  have h_use_2 := hcan
  have h_use_3 := hroom
  have h_use_4 := hto_tok
  have h_use_5 := hfree
  simp_all only [Nat.reducePow, implies_true, List.map_map, List.mem_map, and_self,
    forall_exists_index, and_imp, forall_apply_eq_imp_iff₂, true_and, Prod.forall, and_true,
    leavers]
  intro a b a_1
  (grind [])

private theorem dead_market_join {dep : Deployment} {c c₁ c' : Chain} {dex mkt : Pubkey}
    {holders : List Pubkey} (into : Pubkey → Pubkey)
    (all : Holders c dep.progId dex mkt holders)
    (hp₁ : ∀ p ∈ holders, PortfolioOf c₁ dep.progId dex p ∧ positions c₁ p = [] ∧
      (portfolioAt c₁ p).owner = (portfolioAt c p).owner)
    (recv : ∀ p ∈ holders, CanReceive c dex p (into p) ∧
      tokens c (into p) + tokens c (vaultOf c dex) < 2 ^ 64)
    (tokSame : ∀ p ∈ holders, tokens c₁ (into p) = tokens c (into p) ∧
      free c₁ p = Headline.money c₁ p)
    (post : LeavePost dep.progId dex (vaultOf c dex) (holders.map fun p => (p, into p)) c₁ c') :
    Leave dep.progId dex c₁ (asking c₁ (holders.map fun p => (p, into p))) c' ∧
      (∀ p ∈ holders, positions c' p = [] ∧ Headline.money c' p = 0 ∧
        free c₁ p = Headline.money c₁ p ∧
        tokens c' (into p) =
          tokens c (into p) + paidTo c₁ (holders.map fun p => (p, into p)) (into p)) := by
  have heach : ∀ p ∈ holders, (p, into p) ∈ holders.map fun q => (q, into q) :=
    by
    intro p
    intro _
    have h_lem := @List.mem_map.{0, 0}
    rename_i a
    have fwd :
      PortfolioOf c₁ dep.progId dex p ∧
        positions c₁ p = [] ∧ (portfolioAt c₁ p).owner = (portfolioAt c p).owner :=
      hp₁ p a
    have fwd_1 :
      CanReceive c dex p (into p) ∧ tokens c (into p) + tokens c (vaultOf c dex) < 2 ^ 64 :=
      recv p a
    have fwd_2 : tokens c₁ (into p) = tokens c (into p) ∧ free c₁ p = Headline.money c₁ p :=
      tokSame p a
    simp_all only [Nat.reducePow, List.mem_map, implies_true, and_self, Prod.mk.injEq]
    have fwd :
      PortfolioOf c₁ dep.progId dex p ∧
        positions c₁ p = [] ∧ (portfolioAt c₁ p).owner = (portfolioAt c p).owner :=
      hp₁ p a
    have fwd_1 :
      CanReceive c dex p (into p) ∧
        tokens c (into p) + tokens c (vaultOf c dex) < 18446744073709551616 :=
      recv p a
    have fwd_2 : tokens c₁ (into p) = tokens c (into p) ∧ free c₁ p = Headline.money c₁ p :=
      tokSame p a
    simp_all only [and_self]
    (grind [])
  have htok_ask :
    ∀ q to',
      (q, to') ∈ asking c₁ (holders.map fun r => (r, into r)) →
        tokens c' to' = tokens c to' + paidTo c₁ (holders.map fun r => (r, into r)) to' :=
    by
    intro q
    intro to'
    intro _
    have h_use := post.2.2.1
    have h_use_1 := tokSame
    have h_lem := @List.mem_filter.{0}
    have h_lem_1 := @List.mem_map.{0, 0}
    have h_lem_2 := @paidTo_asking
    rename_i a
    have fwd :
      tokens c' (q, to').snd =
        tokens c₁ (q, to').snd +
          paidTo c₁ (asking c₁ (List.map (fun (p : Pubkey) => (p, into p)) holders)) (q, to').snd :=
      h_use (q, to') a
    simp_all only [Nat.reducePow, and_self, implies_true, Prod.mk.injEq, asking, ne_eq, decide_not,
      Bool.not_eq_eq_eq_not, Bool.not_true, decide_eq_false_iff_not, and_imp, forall_exists_index,
      forall_apply_eq_imp_iff₂, List.mem_filter, List.mem_map, Nat.add_right_cancel_iff,
      not_false_eq_true, Nat.add_left_cancel_iff]
    obtain ⟨left, right⟩ := a
    obtain ⟨w, h⟩ := left
    obtain ⟨left, right_1⟩ := h
    obtain ⟨left_1, right_1⟩ := right_1
    subst left_1 right_1
    have fwd_1 : ∃ (a : Pubkey), a ∈ holders ∧ a = w ∧ into a = into w := heach w left
    have fwd_2 :
      PortfolioOf c₁ dep.progId dex w ∧
        positions c₁ w = [] ∧ (portfolioAt c₁ w).owner = (portfolioAt c w).owner :=
      hp₁ w left
    have fwd_3 :
      CanReceive c dex w (into w) ∧
        tokens c (into w) + tokens c (vaultOf c dex) < 18446744073709551616 :=
      recv w left
    have fwd_4 : tokens c₁ (into w) = tokens c (into w) ∧ free c₁ w = Headline.money c₁ w :=
      h_use_1 w left
    simp_all only [and_self]
  have hnot_in_pfl : ∀ p ∈ holders, into p ∉ (holders.map fun q => (q, into q)).map (·.1) :=
    by
    intro p
    intro _
    have h_use := all.2.1
    have h_use_1 := recv
    have h_lem := @List.map_map.{0, 0, 0}
    have h_lem_1 := @portfolio_ne_token
    have h_lem_2 := @CanReceive.token
    rename_i a
    have fwd :
      Membership.mem (γ := List (Pubkey × Pubkey))
        (List.map (fun (q : Pubkey) => (q, into q)) holders) (p, into p) :=
      heach p a
    have fwd_1 :
      PortfolioOf c₁ dep.progId dex p ∧
        positions c₁ p = [] ∧ (portfolioAt c₁ p).owner = (portfolioAt c p).owner :=
      hp₁ p a
    have fwd_2 :
      CanReceive c dex p (into p) ∧ tokens c (into p) + tokens c (vaultOf c dex) < 2 ^ 64 :=
      recv p a
    have fwd_3 : tokens c₁ (into p) = tokens c (into p) ∧ free c₁ p = Headline.money c₁ p :=
      tokSame p a
    have fwd_4 : PortfolioOf c dep.progId dex p := h_use p a
    simp_all only [Nat.reducePow, and_self, implies_true, List.mem_map, Prod.mk.injEq, List.map_map,
      ne_eq, Function.comp_apply, exists_eq_right]
    have fwd : ∃ (a : Pubkey), a ∈ holders ∧ a = p ∧ into a = into p := heach p a
    have fwd_1 :
      PortfolioOf c₁ dep.progId dex p ∧
        positions c₁ p = [] ∧ (portfolioAt c₁ p).owner = (portfolioAt c p).owner :=
      hp₁ p a
    have fwd_2 : tokens c₁ (into p) = tokens c (into p) ∧ free c₁ p = Headline.money c₁ p :=
      tokSame p a
    have fwd_3 : PortfolioOf c dep.progId dex p := h_use p a
    have fwd_4 :
      CanReceive c dex p (into p) ∧
        tokens c (into p) + tokens c (vaultOf c dex) < 18446744073709551616 :=
      h_use_1 p a
    simp_all only [and_self]
    apply Not.intro
    intro a_1
    have fwd : ∃ (a : Pubkey), a ∈ holders ∧ a = into p ∧ into a = into (into p) :=
      heach (into p) a_1
    have fwd_1 :
      PortfolioOf c₁ dep.progId dex (into p) ∧
        positions c₁ (into p) = [] ∧
          (portfolioAt c₁ (into p)).owner = (portfolioAt c (into p)).owner :=
      hp₁ (into p) a_1
    have fwd_2 :
      tokens c₁ (into (into p)) = tokens c (into (into p)) ∧
        free c₁ (into p) = Headline.money c₁ (into p) :=
      tokSame (into p) a_1
    have fwd_3 : PortfolioOf c dep.progId dex (into p) := h_use (into p) a_1
    have fwd_4 :
      CanReceive c dex (into p) (into (into p)) ∧
        tokens c (into (into p)) + tokens c (vaultOf c dex) < 18446744073709551616 :=
      h_use_1 (into p) a_1
    simp_all only [and_self]
    (grind [List.map_map, portfolio_ne_token, CanReceive.token])
  have hnot_vault : ∀ p ∈ holders, into p ≠ vaultOf c dex :=
    by
    intro p
    intro _
    have h_use := recv
    have h_lem := @CanReceive.differ
    rename_i a
    have fwd :
      Membership.mem (γ := List (Pubkey × Pubkey))
        (List.map (fun (q : Pubkey) => (q, into q)) holders) (p, into p) :=
      heach p a
    have fwd_1 :
      ¬Membership.mem (γ := List Pubkey)
          (List.map (fun (x : Pubkey × Pubkey) => x.fst)
            (List.map (fun (q : Pubkey) => (q, into q)) holders))
          (into p) :=
      hnot_in_pfl p a
    have fwd_2 :
      PortfolioOf c₁ dep.progId dex p ∧
        positions c₁ p = [] ∧ (portfolioAt c₁ p).owner = (portfolioAt c p).owner :=
      hp₁ p a
    have fwd_3 :
      CanReceive c dex p (into p) ∧ tokens c (into p) + tokens c (vaultOf c dex) < 2 ^ 64 :=
      recv p a
    have fwd_4 : tokens c₁ (into p) = tokens c (into p) ∧ free c₁ p = Headline.money c₁ p :=
      tokSame p a
    simp_all only [vaultOf, Nat.reducePow, true_and, List.mem_map, Prod.mk.injEq, List.map_map,
      Function.comp_apply, exists_eq_right, and_true, List.nodup_cons, List.mem_cons,
      List.not_mem_nil, or_false, not_or, not_false_eq_true, List.nodup_nil, and_self, ne_eq]
    have fwd : ∃ (a : Pubkey), a ∈ holders ∧ a = p ∧ into a = into p := heach p a
    have fwd_1 : ¬into p ∈ holders := hnot_in_pfl p a
    have fwd_2 :
      PortfolioOf c₁ dep.progId dex p ∧
        positions c₁ p = [] ∧ (portfolioAt c₁ p).owner = (portfolioAt c p).owner :=
      hp₁ p a
    have fwd_3 : tokens c (into p) + tokens c (dexAt c dex).vaultPda < 18446744073709551616 :=
      recv p a
    have fwd_4 : tokens c₁ (into p) = tokens c (into p) ∧ free c₁ p = Headline.money c₁ p :=
      tokSame p a
    have fwd_5 : CanReceive c dex p (into p) := h_use p a
    have fwd_6 :
      [dex, p, (portfolioAt c p).owner, into p, (dexAt c dex).quoteMint, vaultOf c dex,
          splTokenProgId].Nodup :=
      fwd_5.differ
    simp_all only [not_false_eq_true, and_self, vaultOf, List.nodup_cons, List.mem_cons,
      List.not_mem_nil, or_false, not_or, List.nodup_nil, and_true]
  have htok :
    ∀ p ∈ holders,
      tokens c' (into p) =
        tokens c (into p) + paidTo c₁ (holders.map fun q => (q, into q)) (into p) :=
    by
    intro p
    intro _
    have h_use := htok_ask
    have h_use_1 := post.2.2.2.2.2
    have h_use_2 := hnot_in_pfl
    have h_use_3 := hnot_vault
    have h_use_4 := tokSame
    have h_lem := @paidTo_not_mem
    have h_lem_1 := @paidTo_asking
    rename_i a
    have fwd :
      Membership.mem (γ := List (Pubkey × Pubkey))
        (List.map (fun (q : Pubkey) => (q, into q)) holders) (p, into p) :=
      heach p a
    have fwd_1 :
      ¬Membership.mem (γ := List Pubkey)
          (List.map (fun (x : Pubkey × Pubkey) => x.fst)
            (List.map (fun (q : Pubkey) => (q, into q)) holders))
          (into p) :=
      hnot_in_pfl p a
    have fwd_2 : into p ≠ vaultOf c dex := hnot_vault p a
    have fwd_3 :
      PortfolioOf c₁ dep.progId dex p ∧
        positions c₁ p = [] ∧ (portfolioAt c₁ p).owner = (portfolioAt c p).owner :=
      hp₁ p a
    have fwd_4 :
      CanReceive c dex p (into p) ∧ tokens c (into p) + tokens c (vaultOf c dex) < 2 ^ 64 :=
      recv p a
    have fwd_5 : tokens c₁ (into p) = tokens c (into p) ∧ free c₁ p = Headline.money c₁ p :=
      tokSame p a
    simp_all only [Nat.reducePow, and_self, implies_true, List.mem_map, Prod.mk.injEq, List.map_map,
      Function.comp_apply, exists_eq_right, ne_eq, not_false_eq_true, Prod.exists, not_exists]
    have fwd : ∃ (a : Pubkey), a ∈ holders ∧ a = p ∧ into a = into p := heach p a
    have fwd_1 : ¬into p ∈ holders := hnot_in_pfl p a
    have fwd_2 :
      PortfolioOf c₁ dep.progId dex p ∧
        positions c₁ p = [] ∧ (portfolioAt c₁ p).owner = (portfolioAt c p).owner :=
      hp₁ p a
    have fwd_3 :
      CanReceive c dex p (into p) ∧
        tokens c (into p) + tokens c (vaultOf c dex) < 18446744073709551616 :=
      recv p a
    have fwd_4 : ¬into p = vaultOf c dex := h_use_3 p a
    have fwd_5 : tokens c₁ (into p) = tokens c (into p) ∧ free c₁ p = Headline.money c₁ p :=
      h_use_4 p a
    simp_all only [not_false_eq_true, and_self]
    (grind [paidTo_not_mem, paidTo_asking, tokens])
  have h_use := post.1
  have h_use_1 := post.2.2.2.2.1
  have h_use_2 := heach
  have h_use_3 := hp₁
  have h_use_4 := tokSame
  have h_use_5 := htok
  simp_all only [and_self, implies_true, Nat.reducePow, List.map_map, List.mem_map,
    Function.comp_apply, exists_eq_right, ne_eq, Nat.add_left_cancel_iff, forall_exists_index,
    and_imp, forall_apply_eq_imp_iff₂, Prod.mk.injEq]

private theorem everybodyLeaves_of_c1_step (dep : Deployment) (c c₁ c' : Chain) (dex mkt : Pubkey)
    (holders : List Pubkey) (into : Pubkey → Pubkey) (all : Holders c dep.progId dex mkt holders)
    (recv : ∀ p ∈ holders, CanReceive c dex p (into p) ∧
      tokens c (into p) + tokens c (vaultOf c dex) < 2 ^ 64)
    (calls : Nat) (small : calls ≤ 2 + 3 * holders.length)
    (unsig : Unsigned dep.progId c calls c₁) (rel : Released c₁ dep.progId dex mkt)
    (paid : NoGainCut c mkt holders → PaidOut c c₁ mkt holders) (slot₁ : c₁.slot = c.slot)
    (hp₁ : ∀ p ∈ holders, PortfolioOf c₁ dep.progId dex p ∧ positions c₁ p = [] ∧
      (portfolioAt c₁ p).owner = (portfolioAt c p).owner)
    (tokSame : ∀ p ∈ holders, tokens c₁ (into p) = tokens c (into p) ∧
      free c₁ p = Headline.money c₁ p)
    (post : LeavePost dep.progId dex (vaultOf c dex) (holders.map fun p => (p, into p)) c₁ c') :
    let leavers := holders.map fun p => (p, into p)
    ∃ calls' c₁' c'', calls' ≤ 2 + 3 * holders.length ∧ Unsigned dep.progId c calls' c₁' ∧
      Released c₁' dep.progId dex mkt ∧ (NoGainCut c mkt holders → PaidOut c c₁' mkt holders) ∧
      Leave dep.progId dex c₁' (asking c₁' leavers) c'' ∧ c''.slot = c.slot ∧
      ∀ p ∈ holders, positions c'' p = [] ∧ Headline.money c'' p = 0 ∧
        free c₁' p = Headline.money c₁' p ∧
        tokens c'' (into p) = tokens c (into p) + paidTo c₁' leavers (into p) := by
  intro leavers
  have h_use := small
  have h_use_1 := unsig
  have h_use_2 := rel
  have h_use_3 := paid
  have h_use_4 := post.2.1
  have h_use_5 := slot₁
  have h_use_6 := dead_market_join into all hp₁ recv tokSame post
  simp_all only [Nat.reducePow, implies_true, and_true, exists_and_left, leavers]
  obtain ⟨left, right⟩ := h_use_6
  (grind [])

private theorem everybodyLeaves_of_c1 (dep : Deployment) (c c₁ : Chain) (dex mkt : Pubkey)
    (holders : List Pubkey) (into : Pubkey → Pubkey) (dead : DeadMarket dep c dex mkt)
    (all : Holders c dep.progId dex mkt holders) (order : TokenInOrder c dex)
    (recv : ∀ p ∈ holders, CanReceive c dex p (into p) ∧
      tokens c (into p) + tokens c (vaultOf c dex) < 2 ^ 64)
    (calls : Nat) (small : calls ≤ 2 + 3 * holders.length)
    (unsig : Unsigned dep.progId c calls c₁) (rel : Released c₁ dep.progId dex mkt)
    (paid : NoGainCut c mkt holders → PaidOut c c₁ mkt holders)
    (pay₁ : Payable c₁ dep.progId dex (vaultOf c dex)) (slot₁ : c₁.slot = c.slot)
    (hp₁ : ∀ p ∈ holders, PortfolioOf c₁ dep.progId dex p ∧ positions c₁ p = [] ∧
      (portfolioAt c₁ p).owner = (portfolioAt c p).owner)
    (other₁ : ∀ k, ¬ MarketOf c dep.progId dex k → ¬ PortfolioOf c dep.progId dex k →
      c₁.acctOrEmpty k = c.acctOrEmpty k) :
    let leavers := holders.map fun p => (p, into p)
    ∃ calls' c₁' c', calls' ≤ 2 + 3 * holders.length ∧ Unsigned dep.progId c calls' c₁' ∧
      Released c₁' dep.progId dex mkt ∧ (NoGainCut c mkt holders → PaidOut c c₁' mkt holders) ∧
      Leave dep.progId dex c₁' (asking c₁' leavers) c' ∧ c'.slot = c.slot ∧
      ∀ p ∈ holders, positions c' p = [] ∧ Headline.money c' p = 0 ∧
        free c₁' p = Headline.money c₁' p ∧
        tokens c' (into p) = tokens c (into p) + paidTo c₁' leavers (into p) := by
  intro leavers
  have hprep :
    let leavers := holders.map fun p => (p, into p);
    (leavers.map (·.1)).Nodup ∧
      (∀ l ∈ leavers, PortfolioOf c₁ dep.progId dex l.1 ∧ NoOpenPosition c₁ l.1) ∧
        (∀ l ∈ asking c₁ leavers,
            CanReceive c₁ dex l.1 l.2 ∧
              tokens c₁ l.2 + paidTo c₁ (asking c₁ leavers) l.2 < 2 ^ 64) ∧
          ∀ p ∈ holders, tokens c₁ (into p) = tokens c (into p) ∧ free c₁ p = Headline.money c₁ p :=
    by
    intro leavers
    have h_use := release_preserves_leavers into dead all order pay₁ hp₁ other₁ recv
    have h_lem := @everybodyLeaves_of_c1_step
    simp_all only [Nat.reducePow, List.map_map, List.mem_map, forall_exists_index, and_imp,
      forall_apply_eq_imp_iff₂, true_and, Prod.forall, exists_and_left, and_self, implies_true,
      and_true, leavers]
    intro a b a_1
    obtain ⟨left, right⟩ := h_use
    obtain ⟨left_1, right⟩ := right
    obtain ⟨left_2, right⟩ := right
    (grind [])
  set_option tactic.hygienic false in
    cases h_case_7 :
      leave_from_payable (holders.map fun p => (p, into p)) pay₁ hprep.1 hprep.2.1 hprep.2.2.1
  have h_lem := @everybodyLeaves_of_c1_step
  simp_all only [Nat.reducePow, exists_and_left, and_self, implies_true, leavers]
  simp_all only [List.map_map, List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂,
    true_and, Nat.reducePow, Prod.forall, and_self, implies_true]
  obtain ⟨left, right⟩ := hprep
  obtain ⟨left_1, right⟩ := right
  obtain ⟨left_2, right⟩ := right
  have fwd :
    have leavers : List (Pubkey × Pubkey) := List.map (fun (p : Pubkey) => (p, into p)) holders;
    ∃ (calls' : Nat),
      ∃ (c₁' : Chain),
        ∃ (c'' : Chain),
          calls' ≤ 2 + 3 * holders.length ∧
            Unsigned dep.progId c calls' c₁' ∧
              Released c₁' dep.progId dex mkt ∧
                (NoGainCut c mkt holders → PaidOut c c₁' mkt holders) ∧
                  Leave dep.progId dex c₁' (asking c₁' leavers) c'' ∧
                    c''.slot = c.slot ∧
                      ∀ (p : Pubkey),
                        p ∈ holders →
                          positions c'' p = [] ∧
                            Headline.money c'' p = 0 ∧
                              free c₁' p = Headline.money c₁' p ∧
                                tokens c'' (into p) =
                                  tokens c (into p) + paidTo c₁' leavers (into p) :=
    everybodyLeaves_of_c1_step dep c c₁ w dex mkt holders into all recv calls small unsig rel paid
      slot₁ hp₁ right h
  simp_all only [exists_and_left, and_self, implies_true]

private theorem everybodyLeaves_of (dep : Deployment) (c : Chain) (dex mkt : Pubkey)
    (holders : List Pubkey) (into : Pubkey → Pubkey) (dead : DeadMarket dep c dex mkt)
    (all : Holders c dep.progId dex mkt holders)
    (here : ∀ p ∈ holders, ∀ l ∈ positions c p, l.market = mkt) (order : TokenInOrder c dex)
    (recv : ∀ p ∈ holders, CanReceive c dex p (into p) ∧
      tokens c (into p) + tokens c (vaultOf c dex) < 2 ^ 64) :
    let leavers := holders.map fun p => (p, into p)
    ∃ calls c₁ c', calls ≤ 2 + 3 * holders.length ∧ Unsigned dep.progId c calls c₁ ∧
      Released c₁ dep.progId dex mkt ∧ (NoGainCut c mkt holders → PaidOut c c₁ mkt holders) ∧
      Leave dep.progId dex c₁ (asking c₁ leavers) c' ∧ c'.slot = c.slot ∧
      ∀ p ∈ holders, positions c' p = [] ∧ Headline.money c' p = 0 ∧
        free c₁ p = Headline.money c₁ p ∧
        tokens c' (into p) = tokens c (into p) + paidTo c₁ leavers (into p) := by
  intro leavers
  set_option tactic.hygienic false in cases h_case_21 : release_leaves_the_rest dead all here order
  have h_lem := @everybodyLeaves_of_c1
  simp_all only [Nat.reducePow, exists_and_left, and_self, implies_true, leavers]
  simp_all only [exists_and_left, and_self, implies_true]
  obtain ⟨left, right⟩ := h
  obtain ⟨w_1, h⟩ := right
  obtain ⟨left_1, right⟩ := h
  obtain ⟨left_2, right⟩ := right
  obtain ⟨left_3, right⟩ := right
  obtain ⟨left_4, right⟩ := right
  obtain ⟨left_5, right⟩ := right
  obtain ⟨left_6, right⟩ := right
  have fwd :
    have leavers : List (Pubkey × Pubkey) := List.map (fun (p : Pubkey) => (p, into p)) holders;
    ∃ (calls' : Nat),
      ∃ (c₁' : Chain),
        ∃ (c' : Chain),
          calls' ≤ 2 + 3 * holders.length ∧
            Unsigned dep.progId c calls' c₁' ∧
              Released c₁' dep.progId dex mkt ∧
                (NoGainCut c mkt holders → PaidOut c c₁' mkt holders) ∧
                  Leave dep.progId dex c₁' (asking c₁' leavers) c' ∧
                    c'.slot = c.slot ∧
                      ∀ (p : Pubkey),
                        p ∈ holders →
                          positions c' p = [] ∧
                            Headline.money c' p = 0 ∧
                              free c₁' p = Headline.money c₁' p ∧
                                tokens c' (into p) =
                                  tokens c (into p) + paidTo c₁' leavers (into p) :=
    everybodyLeaves_of_c1 dep c w_1 dex mkt holders into dead all order recv w left left_1 left_2
      left_3 left_4 left_5 left_6 right
  simp_all only [exists_and_left, and_self, implies_true]

theorem everybodyLeavesADeadMarket : EverybodyLeavesADeadMarket := by
  intro dep
  intro c
  intro dex
  intro mkt
  intro holders
  intro into
  intro _
  intro _
  intro _
  intro _
  intro _
  intro leavers
  have h_lem := @everybodyLeaves_of
  rename_i a a_1 a_2 a_3 a_4
  have fwd :
    have leavers : List (Pubkey × Pubkey) := List.map (fun (p : Pubkey) => (p, into p)) holders;
    ∃ (calls : Nat),
      ∃ (c₁ : Chain),
        ∃ (c' : Chain),
          calls ≤ 2 + 3 * holders.length ∧
            Unsigned dep.progId c calls c₁ ∧
              Released c₁ dep.progId dex mkt ∧
                (NoGainCut c mkt holders → PaidOut c c₁ mkt holders) ∧
                  Leave dep.progId dex c₁ (asking c₁ leavers) c' ∧
                    c'.slot = c.slot ∧
                      ∀ (p : Pubkey),
                        p ∈ holders →
                          positions c' p = [] ∧
                            Headline.money c' p = 0 ∧
                              free c₁ p = Headline.money c₁ p ∧
                                tokens c' (into p) =
                                  tokens c (into p) + paidTo c₁ leavers (into p) :=
    everybodyLeaves_of dep c dex mkt holders into a a_1 a_2 a_3 a_4
  simp_all only [Nat.reducePow, exists_and_left, leavers]

end Percolator.Core.Proofs.EverybodyOut
