import LeanSVM.Verify.PromiseHandler
import Percolator.Core.Audit.ClearPosition

/-! Old sentence of Op 13 (`PromiseCoreCranksFwd.op13_clearDeadLeg_constructive`), restated over the new call, from the
new promises alone. New premises: `Sane`, `VaultCovers`.

Old theorems of PromiseCoreCranksFwd. A name without a file is in this one, `X.y` is in `X.lean`.
- op10_refreshLeg_constructive: Refresh.op10_refresh (it succeeds), and in wip-wsteps (what it does)
  OldRefreshClearClaim.refreshed, OldRefreshClearClaim.refresh_frame
- op13_clearDeadLeg_constructive: op13_clearDeadLeg
- op17_claimResolved_constructive: End.op17_claimResolved
- closeLong: op13_clearDeadLeg (the case SIDE_LONG)
- closeShort: op13_clearDeadLeg (the other case)
- lockRebal_zero: helper: used only by op13_close_and_sync, syncFlatZero
- wLive_wire: helper: used only by refresh_witness, clear_witness
- wDone_wire: helper: used only by claim_witness
- wLive_fit: helper: used only by refresh_witness, clear_witness
- refresh_witness: Witnesses.refresh
- clear_witness: Witnesses.clear
- claim_witness: Witnesses.claim
-/
set_option autoImplicit false

namespace OldFromNewClear
open LeanSVM LeanSVM.Verify Percolator Percolator.Core
open Percolator.Core.Audit Percolator.Core.Audit.Positions Percolator.Core.Audit.ClearPosition

theorem eq_of_nodup_map {α β : Type} (f : α → β) : ∀ {xs : List α}, (xs.map f).Nodup →
    ∀ {a b}, a ∈ xs → b ∈ xs → f a = f b → a = b
  | [], _, _, _, ha, _, _ => absurd ha (List.not_mem_nil)
  | x :: rest, nd, a, b, ha, hb, eq => by
      rw [List.map_cons, List.nodup_cons] at nd
      rcases List.mem_cons.mp ha with ha | ha <;> rcases List.mem_cons.mp hb with hb | hb
      · rw [ha, hb]
      · exact absurd (List.mem_map.mpr ⟨b, hb, by rw [← eq, ha]⟩) nd.1
      · exact absurd (List.mem_map.mpr ⟨a, ha, by rw [eq, hb]⟩) nd.1
      · exact eq_of_nodup_map f nd.2 ha hb eq

/-- A portfolio holds each market at most once. -/
theorem once (c : Chain) (pid dex p : Pubkey) (x l : Rec.Leg) (sane : Sane c pid dex)
    (portfolio : PortfolioOf c pid dex p) (mx : x ∈ positions c p) (ml : l ∈ positions c p)
    (market : x.market = l.market) : x = l := by
  obtain ⟨-, -, nodup, legs⟩ := sane.2.1 p portfolio
  refine eq_of_nodup_map (fun y : Rec.Leg => y.marketId) nodup mx ml ?_
  show x.marketId = l.marketId
  rw [(legs x mx).2.1, (legs l ml).2.1, market]

/-- The old `dead` (no contracts on my side) and `raw` give the new "worth no contract". -/
theorem dead_contracts (l : Rec.Leg) (m : Rec.Market) (dead : sideContracts l m = 0) (pos : 0 < l.rawBasis)
    (raw : l.rawBasis ≤ sideUnits l m) : contracts l m = 0 := by
  have h0 : 0 < l.rawBasis.toNat := UInt64.lt_iff_toNat_lt.mp pos
  have h1 : l.rawBasis.toNat ≤ (sideUnits l m).toNat := UInt64.le_iff_toNat_le.mp raw
  unfold contracts
  rw [dead, if_neg]
  · simp
  · intro h
    have := UInt64.le_iff_toNat_le.mp h
    simp only [UInt64.toNat_zero] at this
    omega

theorem op13_clearDeadLeg (works : ItWorks) (closes : ClosesOnePosition) (r : Call) (l : Rec.Leg) (vault : Pubkey)
    (two : r.metas.length = 2) (ix : r.ix = ⟨#[IxOp.clearDeadLeg]⟩)
    (sane : Sane r.c r.pid r.dex) (backed : VaultCovers r.c r.pid r.dex vault)
    (market : MarketOf r.c r.pid r.dex r.mkt.key) (portfolio : PortfolioOf r.c r.pid r.dex r.pfl.key)
    (writable : r.mkt.writable ∧ r.pfl.writable) (mine : l ∈ positions r.c r.pfl.key ∧ l.market = r.mkt.key)
    (status : r.m.status = STATUS_ACTIVE ∨ r.m.status = STATUS_WINDDOWN) (opn : l.side ≠ SIDE_FLAT ∧ 0 < l.rawBasis)
    (settled : l.posPnl = 0 ∧ l.entryK = index r.m l.side)
    (dead : sideContracts l r.m = 0) (raw : l.rawBasis ≤ sideUnits l r.m) :
    r.ok ∧ r.h'.capital.toNat = r.h.capital.toNat + l.lockedMm.toNat ∧
      (∀ x, x ∈ positions r.after r.pfl.key ↔ x ∈ positions r.c r.pfl.key ∧ x.marketId ≠ l.marketId) ∧
      -- all money, the price, the rules and the status of the market stay
      r.m' = { r.m with oiLong := r.m'.oiLong, oiShort := r.m'.oiShort, rawBasisLong := r.m'.rawBasisLong,
                        rawBasisShort := r.m'.rawBasisShort, activeLegs := r.m'.activeLegs } ∧
      r.m'.activeLegs.toNat + 1 = r.m.activeLegs.toNat ∧ r.m'.oiLong = r.m.oiLong ∧ r.m'.oiShort = r.m.oiShort ∧
      (if l.side = SIDE_LONG then r.m'.rawBasisLong.toNat + l.rawBasis.toNat = r.m.rawBasisLong.toNat ∧
          r.m'.rawBasisShort = r.m.rawBasisShort
        else r.m'.rawBasisShort.toNat + l.rawBasis.toNat = r.m.rawBasisShort.toNat ∧
          r.m'.rawBasisLong = r.m.rawBasisLong) := by
  have none := dead_contracts l r.m dead opn.2 raw
  have ok : r.ok := works r l vault two writable.1 writable.2 sane backed portfolio
    ⟨by rw [ix]; rfl, market, mine.1, mine.2, opn.1, settled.2, status.symm.imp id fun a => ⟨a, none⟩⟩
  refine ⟨ok, ?_⟩
  obtain ⟨⟨x, only, free, others⟩, -⟩ := closes r ⟨ok, sane⟩
  obtain ⟨-, -, xMine, xMarket, -⟩ := only
  -- the sentence names one position of this market; there is only one, mine
  obtain rfl : x = l := once r.c r.pid r.dex r.pfl.key x l sane portfolio xMine mine.1 (xMarket.trans mine.2.symm)
  obtain ⟨capital, -, places⟩ := free
  refine ⟨capital, ?_, others.1, ?_⟩
  · intro y
    refine ⟨fun hy => ?_, fun hy => (places y).mpr (.inl hy)⟩
    rcases (places y).mp hy with h | ⟨-, gain⟩
    · exact h
    · rw [settled.1] at gain
      exact absurd gain (by decide)
  · obtain ⟨-, legs, sides⟩ := others
    have nothing : (if r.m.status = STATUS_WINDDOWN then contracts x r.m else 0) = 0 := by
      rw [none]; exact ite_self 0
    rw [nothing] at sides
    refine ⟨legs, ?_⟩
    by_cases long : x.side = SIDE_LONG
    · rw [if_pos long] at sides ⊢
      obtain ⟨oi, rawL, oiS, rawS⟩ := sides
      exact ⟨UInt64.toNat.inj oi, oiS, rawL, rawS⟩
    · rw [if_neg long] at sides ⊢
      obtain ⟨oi, rawS, oiL, rawL⟩ := sides
      exact ⟨oiL, UInt64.toNat.inj oi, rawS, rawL⟩

end OldFromNewClear

#print axioms OldFromNewClear.eq_of_nodup_map
#print axioms OldFromNewClear.once
#print axioms OldFromNewClear.dead_contracts
#print axioms OldFromNewClear.op13_clearDeadLeg
