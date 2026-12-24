import Percolator.Core.Proofs.TakeoverExamplePiecesRun

/-!
# Takeover example: two pieces, one after the other

The loser is long 10 contracts with a lock of 40 where 50 are needed. A taker with money takes 1 contract, and then 1
more from the chain that the first call left. The kernel computes both calls at once, in `checked`.
-/
set_option autoImplicit false

namespace Percolator.Core.Proofs.TakeoverExample.Pieces
open LeanSVM LeanSVM.Verify Percolator Percolator.Core Percolator.Core.Audit Percolator.Core.Audit.Positions
open Percolator.Core.Audit.TakeoverText
open LeanSVM.Verify.OfferCall Percolator.Core.Proofs.KernelPut Percolator.Core.Proofs.KernelRecords


theorem of_any {α : Type} {x : Option α} {f : α → Bool} (h : x.any f = true) : ∃ o, x = some o ∧ f o = true := by
  cases x with
  | none => cases h
  | some o => exact ⟨o, rfl, h⟩

def first : TakeoverText.Call := callOf chain asked passed fits

/-! What is read before the first call. -/

theorem sizes : first.hit.qty = 1000000 ∧ first.hit.qty < first.hit.needed ∧ first.hit.qty ≠ first.hit.held ∧
    first.hit.held = 10000000 := by
  decide +kernel

theorem terms : first.hit.m.markPrice = 100000000 ∧ first.hit.m.liqFeeBps = 100 ∧
    first.hit.x.lockedMm = 40000000 ∧ first.hit.x.rawBasis = 10000000 ∧
    first.hit.m.rawBasisLong ≤ first.hit.m.oiLong ∧ first.hit.m.rawBasisShort ≤ first.hit.m.oiShort := by
  decide +kernel

/-- The sentences give that a first piece of 1 contract pays a fee, from what is read before the call. -/
theorem pays (r : TakeoverText.Call) (happened : r.Happened) (one : r.hit.qty = 1000000)
    (some_ : r.hit.qty ≠ r.hit.held) (ten : r.hit.held = 10000000) (mark : r.hit.m.markPrice = 100000000)
    (fee : r.hit.m.liqFeeBps = 100) (lock : r.hit.x.lockedMm = 40000000) (raw : r.hit.x.rawBasis = 10000000)
    (rawL : r.hit.m.rawBasisLong ≤ r.hit.m.oiLong) (rawS : r.hit.m.rawBasisShort ≤ r.hit.m.oiShort) :
    r.hit.x'.side ≠ SIDE_FLAT ∧ cash r.taker.before < cash r.taker.after ∧
      cash r.loser.after < cash r.loser.before := by
  have left : r.hit.x'.side ≠ SIDE_FLAT := fun flat =>
    some_ ((Percolator.Core.Proofs.TakeoverCalls.takesWhatIsNeeded r happened).2.2.2.mp flat)
  have count : contracts r.hit.x' r.hit.m' = r.hit.x'.rawBasis.toNat := by
    unfold contracts
    exact ite_eq_left (uncut happened rawL rawS r.hit.x')
  have gone : 999999 ≤ r.hit.gone := by
    have most := (Percolator.Core.Proofs.TakeoverCalls.takesWhatIsNeeded r happened).2.2.1
    rw [count, one, ten] at most
    unfold Hit.gone
    rw [raw]
    simp only [UInt64.reduceToNat]
    omega
  have paid := Percolator.Core.Proofs.TakeoverCalls.theFee r happened
  have positive : 0 < min (r.hit.qty * r.hit.m.markPrice.toNat / 10 ^ 6 * r.hit.m.liqFeeBps.toNat / 10 ^ 4)
      (r.hit.x.lockedMm.toNat * r.hit.gone / r.hit.x.rawBasis.toNat) := by
    rw [one, mark, fee, lock, raw]
    simp only [UInt64.reduceToNat]
    omega
  refine ⟨left, ?_, ?_⟩
  · have := paid.2
    omega
  · have := paid.1
    omega

/-- A second takeover never gives the loser money. -/
theorem cheaper (r s : TakeoverText.Call) (happened : s.Happened) (next : s.c = r.after)
    (same : s.loser.key = r.loser.key) (paid : cash r.loser.after < cash r.loser.before) :
    cash s.loser.after < cash r.loser.before := by
  have second := (Percolator.Core.Proofs.TakeoverCalls.theFee s happened).1
  have link : cash s.loser.before = cash r.loser.after := by
    change cash (portfolioAt s.c s.loser.key) = cash (portfolioAt r.after r.loser.key)
    rw [next, same]
  exact Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le.intro second) (Nat.le_of_eq link)) paid

/-- What is asked depends only on the accounts and the data of the call. -/
theorem asked_of (r : TakeoverText.Call) : r.asked =
    ((((r.metas.drop 4).map (·.key)).zipIdx.map fun (k, i) => (k, byteArrayReadU64 r.ix (1 + 8 * i))).filter
      (·.2 ≠ 0)) := by
  have keys : r.markets.map (·.key) = (r.metas.drop 4).map (·.key) := by
    change ((r.metas.drop 4).map _).map _ = _
    rw [List.map_map]
    rfl
  unfold TakeoverText.Call.asked
  rw [← keys, List.zipIdx_map, List.map_map]
  rfl

/-- So do the DEX, the loser and the market of the call. -/
theorem names (s r : TakeoverText.Call) (metas_ : s.metas = r.metas) (ix : s.ix = r.ix) :
    s.dex.key = r.dex.key ∧ s.loser.key = r.loser.key ∧ s.hit.market = r.hit.market := by
  have key : ∀ (t : TakeoverText.Call) (i : Nat) (h : i < t.metas.length), (t.metas[i]'h).key =
      ((t.metas.map (·.key))[i]'(by simpa using h)) := fun t i h => (List.getElem_map ..).symm
  have asked : s.asked = r.asked := by rw [asked_of, asked_of, metas_, ix]
  refine ⟨?_, ?_, ?_⟩
  · change (s.metas[0]'(Nat.lt_of_lt_of_le (by decide) s.enough)).key =
      (r.metas[0]'(Nat.lt_of_lt_of_le (by decide) r.enough)).key
    simp only [metas_]
  · change (s.metas[1]'(Nat.lt_of_lt_of_le (by decide) s.enough)).key =
      (r.metas[1]'(Nat.lt_of_lt_of_le (by decide) r.enough)).key
    simp only [metas_]
  · change (s.asked.map (·.1)).headD Pubkey.zero = (r.asked.map (·.1)).headD Pubkey.zero
    rw [asked]

/-- The same for any chain, so that nothing is evaluated here. -/
theorem general (c : Chain) (sane : Sane c (key 1) (key 10)) (a : UInt64) (mk : List Pubkey)
    (fits : AgaveTxBounds c (metas mk) signers (data a mk)) (o p : List (Pubkey × ByteArray))
    (is : written c a mk = some o) (held : heldBy c o)
    (bounds : AgaveTxBounds (patched c o) (metas mk) signers (data a mk))
    (is2 : written (patched c o) a mk = some p) (held2 : heldBy (patched c o) p) :
    ∃ s : TakeoverText.Call, (callOf c a mk fits).Happened ∧ s.Happened ∧ s.c = (callOf c a mk fits).after ∧
      s.pid = key 1 ∧ s.metas = metas mk ∧ s.ix = data a mk := by
  obtain ⟨ok, after, slot⟩ := shown fits is held
  have happened : (callOf c a mk fits).Happened := ⟨ok, sane⟩
  have sane2 := (Percolator.Core.Proofs.TakeoverCalls.onlyTheseAccounts _ happened).2.2.2.2.2.2.1
  -- the second call starts from the chain that the first one left
  have same : written (callOf c a mk fits).after a mk = some p := (written_same after slot _ _).trans is2
  have held2' : heldBy (callOf c a mk fits).after p := fun k mem => by
    rw [after]
    exact held2 k mem
  have fits2 : AgaveTxBounds (callOf c a mk fits).after (metas mk) signers (data a mk) := fits_same after bounds
  have ok2 := (shown fits2 same held2').1
  exact ⟨callOf (callOf c a mk fits).after a mk fits2, happened, ⟨ok2, sane2⟩, rfl, rfl, rfl, rfl⟩

/-- A piece; and two pieces, which cost a fee. -/
theorem examples :
    (∃ r : TakeoverText.Call, r.Happened ∧ r.hit.qty < r.hit.needed ∧ r.hit.x'.side ≠ SIDE_FLAT ∧
      cash r.taker.before < cash r.taker.after) ∧
    ∃ r s : TakeoverText.Call, r.Happened ∧ s.Happened ∧ s.c = r.after ∧ s.pid = r.pid ∧ s.dex.key = r.dex.key ∧
      s.hit.market = r.hit.market ∧ s.loser.key = r.loser.key ∧ cash s.loser.after < cash r.loser.before := by
  obtain ⟨o, is, checks⟩ := of_any checked
  simp only [good, Bool.and_eq_true] at checks
  obtain ⟨held, second⟩ := checks
  obtain ⟨p, is2, held2⟩ := of_any second
  have held2 : heldBy (patched chain o) p := of_decide_eq_true held2
  obtain ⟨held, bounds⟩ := of_decide_eq_true held
  obtain ⟨s, happened, happened2, next, pid, ms, ix⟩ :=
    general chain sane asked passed fits o p is held bounds is2 held2
  obtain ⟨one, less, some_, ten⟩ := sizes
  obtain ⟨mark, fee, lock, raw, rawL, rawS⟩ := terms
  obtain ⟨left, more, paid⟩ := pays first happened one some_ ten mark fee lock raw rawL rawS
  obtain ⟨dex, loser, market⟩ := names s first ms ix
  exact ⟨⟨first, happened, less, left, more⟩, first, s, happened, happened2, next, pid, dex, market, loser,
    cheaper first s happened2 next loser paid⟩

end Percolator.Core.Proofs.TakeoverExample.Pieces

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Core.Proofs.TakeoverExample.Pieces."
