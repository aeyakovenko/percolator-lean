import LeanSVM.Verify.PromiseHandler
import Percolator.Core.Audit.ClearPosition

/-! Old sentence of Op 13 (`PromiseCoreCranksFwd.op13_clearDeadLeg_constructive`), restated over the new call, from the
new promises alone. Read on `core-landing` 6c7e96c2. New premises: `Sane`, `VaultCovers`, no signer. -/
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

/-- Who signs matters only for an account of the call. So `ItWorks`, stated for no signers, also covers every call
in which neither the market nor the portfolio account signs (a fee payer is not an account of the call). The program
reads no signer flag, so `ItWorks` can be stated for every `sg`; then this is not needed. -/
theorem specs_signers (c : Chain) (all : List TxAccMeta) (s1 s2 : List Pubkey) : ∀ (seen : List Pubkey)
    (ms : List TxAccMeta), (∀ m ∈ ms, s1.contains m.key = s2.contains m.key) →
    txAccSpecsAux c all s1 seen ms = txAccSpecsAux c all s2 seen ms
  | _, [], _ => rfl
  | seen, m :: rest, same => by
      unfold txAccSpecsAux
      rw [same m (List.mem_cons_self),
        specs_signers c all s1 s2 (m.key :: seen) rest fun x h => same x (List.mem_cons_of_mem _ h)]

theorem serialize_signers (c : Chain) (ms : List TxAccMeta) (sg : List Pubkey) (ix : ByteArray) (pid : Pubkey)
    (silent : ∀ m ∈ ms, m.key ∉ sg) : serializeTx c ms sg ix pid = serializeTx c ms [] ix pid := by
  have h : txAccSpecsAux c ms sg [] ms = txAccSpecsAux c ms [] [] ms :=
    specs_signers c ms sg [] [] ms fun m hm => by
      cases e : sg.contains m.key
      · rfl
      · exact absurd (List.contains_iff_mem.mp e) (silent m hm)
  unfold serializeTx serializeMem txAccSpecs; rw [h]

theorem op13_anySigners (c : Chain) (pid : Pubkey) (ms : List TxAccMeta) (sg : List Pubkey) (ix : ByteArray)
    (silent : ∀ m ∈ ms, m.key ∉ sg) : clearOk c pid ms sg ix = clearOk c pid ms [] ix := by
  unfold clearOk; rw [serialize_signers c ms sg ix pid silent]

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

theorem op13_clearDeadLeg (works : ItWorks) (closes : ClosesOnePosition)
    (c : Chain) (pid dex : Pubkey) (mkt pfl : TxAccMeta) (l : Rec.Leg) (vault : Pubkey)
    (bounds : AgaveTxBounds c [mkt, pfl] [] ⟨#[IxOp.clearDeadLeg]⟩) (live : Live c [mkt, pfl])
    (sane : Sane c pid dex) (backed : VaultCovers c pid dex vault)
    (market : MarketOf c pid dex mkt.key) (portfolio : PortfolioOf c pid dex pfl.key)
    (writable : mkt.isWritable = true ∧ pfl.isWritable = true)
    (mine : l ∈ positions c pfl.key ∧ l.market = mkt.key)
    (status : (marketAt c mkt.key).status = STATUS_ACTIVE ∨ (marketAt c mkt.key).status = STATUS_WINDDOWN)
    (opn : l.side ≠ SIDE_FLAT ∧ 0 < l.rawBasis)
    (settled : l.posPnl = 0 ∧ l.entryK = index (marketAt c mkt.key) l.side)
    (dead : sideContracts l (marketAt c mkt.key) = 0) (raw : l.rawBasis ≤ sideUnits l (marketAt c mkt.key)) :
    let m := marketAt c mkt.key
    clearOk c pid [mkt, pfl] [] ⟨#[IxOp.clearDeadLeg]⟩ = true ∧
    ∃ r : Clear, r.c = c ∧ r.pid = pid ∧ r.mkt = mkt ∧ r.pfl = pfl ∧
      r.h'.capital.toNat = r.h.capital.toNat + l.lockedMm.toNat ∧
      (∀ x ∈ positions r.after pfl.key, x ∈ positions c pfl.key ∧ x.marketId ≠ l.marketId) ∧
      r.m'.activeLegs.toNat + 1 = m.activeLegs.toNat ∧ r.m'.oiLong = m.oiLong ∧ r.m'.oiShort = m.oiShort ∧
      (if l.side = SIDE_LONG then
          r.m'.rawBasisLong.toNat + l.rawBasis.toNat = m.rawBasisLong.toNat ∧ r.m'.rawBasisShort = m.rawBasisShort
        else
          r.m'.rawBasisShort.toNat + l.rawBasis.toNat = m.rawBasisShort.toNat ∧ r.m'.rawBasisLong = m.rawBasisLong) := by
  have none := dead_contracts l (marketAt c mkt.key) dead opn.2 raw
  have allowed : (marketAt c mkt.key).status = STATUS_WINDDOWN ∨
      ((marketAt c mkt.key).status = STATUS_ACTIVE ∧ contracts l (marketAt c mkt.key) = 0) :=
    status.symm.imp id fun a => ⟨a, none⟩
  have ok : clearOk c pid [mkt, pfl] [] ⟨#[IxOp.clearDeadLeg]⟩ = true :=
    works c pid dex mkt pfl l vault bounds live sane backed market portfolio writable.1 writable.2 mine.1 mine.2
      opn.1 settled.2 allowed
  refine ⟨ok, ?_⟩
  have zero : byteArrayRead ⟨#[IxOp.clearDeadLeg]⟩ 0 = IxOp.clearDeadLeg := by decide
  obtain ⟨r, rc, rpid, rdex, rmkt, rpfl⟩ : ∃ r : Clear,
      r.c = c ∧ r.pid = pid ∧ r.dex = dex ∧ r.mkt = mkt ∧ r.pfl = pfl :=
    ⟨{ c, pid, dex, sg := [], ix := ⟨#[IxOp.clearDeadLeg]⟩, mkt, pfl, bounds, isClear := zero, ok, sane,
       ours := portfolio }, rfl, rfl, rfl, rfl, rfl⟩
  subst rc rpid rdex rmkt rpfl
  obtain ⟨⟨x, only, free, others⟩, -⟩ := closes r
  obtain ⟨-, -, xMine, xMarket, -⟩ := only
  -- the sentence names one position of this market; there is only one, mine
  have same : x = l := once r.c r.pid r.dex r.pfl.key x l r.sane portfolio xMine mine.1 (xMarket.trans mine.2.symm)
  subst same
  obtain ⟨capital, -, places⟩ := free
  refine ⟨r, rfl, rfl, rfl, rfl, capital, ?_, ?_⟩
  · intro y hy
    rcases (places y).mp hy with h | ⟨-, gain⟩
    · exact h
    · rw [settled.1] at gain
      exact absurd gain (by decide)
  · obtain ⟨-, legs, sides⟩ := others
    have nothing : (if r.m.status = STATUS_WINDDOWN then contracts x r.m else 0) = 0 := by
      show (if _ then contracts x (marketAt r.c r.mkt.key) else 0) = 0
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
