import Percolator.Core.Audit.Cranks
import Percolator.Core.Audit.Positions

/-! Scratch, not part of the build: the old sentences of Ops 4, 5 and 14, restated for the new calls, follow from the
new text (`Works`, `Effect`, `Examples`). Each proof uses only the new text, never a handler.

Intended differences to the old sentences:
* All: exact account counts and data lengths (Op 4: two accounts, 18 bytes; Op 5: three, 1; Op 14: one, 1), where the
  old ones let more accounts follow. The accounts are distinct.
* Op 4 and 14: `RefinesEv` (that the handler is the model) has no counterpart: the handler is the declaration itself.
* Op 5: the portfolio account signs too. The dex has the size of the new record (88 bytes, was 136). The old claim
  "every other byte is zero" is now "header and places read as empty", which is the whole account.

Old theorems of PromiseCoreWindDownFwd and RefineWindDown. A name without a file is in this one, `X.y` is in `X.lean`.
- op14_startWindDown_constructive: windDownPermissionless
- startWindDown_witness: Witnesses.windDown
- op16_resolveMarket_constructive: End.op16_resolveMarket
- op19_closeAccount_constructive: Owner.op19_closeAccount
- witPfl_flat: helper: used only by closeAccount_witness
- closeAccount_witness: Witnesses.close
- fieldIn: gone: internal, approved; nobody uses it; address arithmetic of the old memory proofs, nothing about the program
- witMkt_drained: helper: used only by resolveMarket_witness
- resolveMarket_witness: Witnesses.resolve
- dispatch_route_slots: helper: used only by the old dispatch proofs
- dispatch_route: helper: used only by the old dispatch proofs
- windDown_verified_slots: helper: used only by windDown_verified, windDown_refines_slots
- windDown_verified: helper: used only by op14_startWindDown_constructive
- windDown_refines_slots: helper: used only by windDown_refines, startWindDown_opOutcome
- windDown_refines: helper: used only by startWindDown_handler_refines_dispatch
-/
set_option autoImplicit false

namespace Percolator.Core.OldFromNew
open LeanSVM LeanSVM.Verify Percolator Percolator.Core Percolator.Core.Audit Percolator.Core.Audit.Cranks

/-- Copied from the old page: the most funding that one price update may charge. -/
def oracleFundingCap (price cfg elapsed : UInt64) : Nat :=
  price.toNat * (((cfg >>> 32) &&& 0xFFFF).toNat * 100 * min elapsed.toNat (SLOTS_PER_8H.toNat * 10)) /
    (POS_SCALE.toNat * SLOTS_PER_8H.toNat)

/-- The size limits of Solana depend on the accounts' data only: not on who signs, nor on the slot. -/
theorem offsets_signers (c c' : Chain) (same : ∀ k, c'.acctOrEmpty k = c.acctOrEmpty k) (all : List TxAccMeta)
    (sg sg' : List Pubkey) :
    ∀ (ms : List TxAccMeta) (seen : List Pubkey) (k : Nat),
      accOffsetNat (txAccSpecsAux c' all sg' seen ms) k = accOffsetNat (txAccSpecsAux c all sg seen ms) k := by
  intro ms
  induction ms with
  | nil => intro _ _; rfl
  | cons m rest ih =>
    intro seen k
    cases k with
    | zero => simp only [txAccSpecsAux, accOffsetNat]
    | succ k =>
      simp only [txAccSpecsAux, accOffsetNat, ih, same]
      congr 2
      split <;> rfl

theorem fits_of {c c' : Chain} (same : ∀ k, c'.acctOrEmpty k = c.acctOrEmpty k) {ms : List TxAccMeta}
    {sg : List Pubkey} {ix : ByteArray} (h : AgaveTxBounds c ms sg ix) (sg' : List Pubkey) :
    AgaveTxBounds c' ms sg' ix := by
  refine ⟨h.1, fun m listed => (same _).symm ▸ h.2.1 m listed, ?_⟩
  have : totalAccsBytes (txAccSpecs c' ms sg') = totalAccsBytes (txAccSpecs c ms sg) := by
    unfold totalAccsBytes
    rw [txAccSpecs_length, txAccSpecs_length]
    exact offsets_signers c c' same ms sg sg' ms [] _
  rw [this]
  exact h.2.2

/-! ### The old definitions, over the new records (the same text) -/

def fresh (m : Rec.Market) (slot : UInt64) : Prop := slot.toNat ≤ m.lastOracleSlot.toNat + m.maxStaleness.toNat

def budgetOld (m0 : Rec.Market) (slot : UInt64) (ix : ByteArray) : Prop :=
  let price := byteArrayReadU64 ix 1
  let oldPrice := m0.markPrice
  let distance := if price ≥ oldPrice then price - oldPrice else oldPrice - price
  let limit := if slot == m0.lastOracleSlot + 1 && m0.maxMoveBps > 1 then m0.maxMoveBps >>> 1 else m0.maxMoveBps
  let sign := byteArrayRead ix 9
  let fund := byteArrayReadU64 ix 10
  let isEmpty := m0.oiLong = 0 ∧ m0.oiShort = 0 ∧ m0.rawBasisLong = 0 ∧ m0.rawBasisShort = 0
  (isEmpty ∧ sign = 0 ∧ fund = 0) ∨
  (¬ isEmpty ∧ distance.toNat + fund.toNat ≤ oldPrice.toNat * limit.toNat / BPS_DEN.toNat ∧
    ((m0.fundingCfg = 0 ∧ sign = 0 ∧ fund = 0) ∨
     (m0.fundingCfg ≠ 0 ∧ sign ≤ 1 ∧
      fund.toNat ≤ oracleFundingCap oldPrice m0.fundingCfg (slot - m0.lastOracleSlot))))

/-! ### Op 14: `StartWindDownPermissionless`, `RejectsFresh` and their two examples -/

theorem windDownPermissionless (works : WindDown.Works) (effect : WindDown.Effect) (d : WindDown)
    (one : d.metas.length = 1) (size : d.ix.size = 1) (writable : d.mkt.writable)
    (market : MarketAt d.mkt.old d.pid) (active : d.mkt.before.status = STATUS_ACTIVE)
    (stale : ¬ fresh d.mkt.before d.c.slot) :
    d.ok ∧ d.mkt.after = { d.mkt.before with status := STATUS_WINDDOWN } ∧ d.OnlyChanges [d.mkt.key] := by
  have ok : d.ok := (works d).mpr ⟨one, size, writable, market, active, Nat.lt_of_not_le stale⟩
  exact ⟨ok, (effect d ok).1, (effect d ok).2.2.2⟩

theorem windDownRejectsFresh (works : WindDown.Works) (d : WindDown)
    (h : d.mkt.before.status ≠ STATUS_ACTIVE ∨
      fresh d.mkt.before d.c.slot) :
    ¬ d.ok ∧ d.after = d.c := by
  have no : ¬ d.ok := fun ok => by
    obtain ⟨-, -, -, -, active, stale⟩ := (works d).mp ok
    exact h.elim (fun n => n active) (fun fresh => Nat.not_le_of_lt stale fresh)
  exact ⟨no, d.refused no⟩

theorem windDownNV (effect : WindDown.Effect) (example_ : WindDown.Example) (works : WindDown.Works) :
    ∃ d : WindDown, d.ok ∧ d.mkt.before.status = STATUS_ACTIVE ∧ d.mkt.after.status = STATUS_WINDDOWN := by
  obtain ⟨d, ok⟩ := example_
  exact ⟨d, ok, ((works d).mp ok).2.2.2.2.1, congrArg Rec.Market.status (effect d ok).1⟩

/-- A call that is refused because the price is fresh, and would pass later. -/
theorem windDownRejectsFreshNV (works : WindDown.Works) (example_ : WindDown.Example) :
    ∃ d e : WindDown, d.ok ∧ e.mkt.before = d.mkt.before ∧ e.mkt.before.status = STATUS_ACTIVE ∧
      fresh e.mkt.before e.c.slot ∧ ¬ e.ok ∧ e.after = e.c := by
  obtain ⟨d, ok⟩ := example_
  let later : Chain := { d.c with slot := d.mkt.before.lastOracleSlot }
  have accounts : ∀ k, later.acctOrEmpty k = d.c.acctOrEmpty k := fun _ => rfl
  let e : WindDown := { d with c := later, fits := fits_of accounts d.fits d.sg }
  have same : e.mkt.before = d.mkt.before := by
    change Rec.Market.readBytes (later.acctOrEmpty d.mkt.key).data =
      Rec.Market.readBytes (d.c.acctOrEmpty d.mkt.key).data
    rw [accounts]
  have slot : e.c.slot = d.mkt.before.lastOracleSlot := rfl
  have isFresh : fresh e.mkt.before e.c.slot := by
    unfold fresh
    show e.c.slot.toNat ≤ e.mkt.before.lastOracleSlot.toNat + e.mkt.before.maxStaleness.toNat
    rw [slot, same]
    omega
  have no := windDownRejectsFresh works e (.inr isFresh)
  have active : e.mkt.before.status = STATUS_ACTIVE := by
    rw [same]
    exact ((works d).mp ok).2.2.2.2.1
  exact Exists.intro d (Exists.intro e (And.intro ok (And.intro same (And.intro active (And.intro isFresh no)))))

/-! ### Op 5: the seven sentences of `InitPortfolio` and the example -/

/-- 1 and 3: never over a portfolio in use; the owner signed. -/
theorem neverOverwritesOwnerSigned (works : NewPfl.Works) (d : NewPfl) (ok : d.ok) :
    byteArrayReadU32 d.pfl.old.data 0 = 0 ∧ d.owner.signed := by
  obtain ⟨-, -, -, -, -, signed, -, -, -, -, unused⟩ := (works d).mp ok
  exact ⟨unused, signed⟩

/-- 2: an empty portfolio of this dex and this owner, header and places. -/
theorem exactlyAnEmptyPortfolio (effect : NewPfl.Effect) (d : NewPfl) (ok : d.ok) :
    PortfolioOf d.after d.pid d.dex.key d.pfl.key ∧
    portfolioAt d.after d.pfl.key = { Rec.Portfolio.readBytes ByteArray.empty with
      dex := d.dex.key, owner := d.owner.key } := by
  obtain ⟨header, -, ⟨live, owned, size, marker⟩, only, -⟩ := effect d ok
  have data : d.after.acctOrEmpty d.pfl.key = d.pfl.new := rfl
  have h : portfolioAt d.after d.pfl.key = { Rec.Portfolio.readBytes ByteArray.empty with
      dex := d.dex.key, owner := d.owner.key } := header
  refine ⟨⟨?_, ?_, ?_, ?_⟩, h⟩
  · rw [data]
    exact owned
  · rw [data]
    exact size
  · rw [data]
    exact marker
  · rw [h]

/-- 4: the dex is a real dex of this program. -/
theorem genuineDex (works : NewPfl.Works) (d : NewPfl) (ok : d.ok) : DexOf d.c d.pid d.dex.key := by
  obtain ⟨-, -, -, -, -, -, ⟨live, owned, size, marker⟩, -⟩ := (works d).mp ok
  exact ⟨owned, size, marker⟩

/-- 5 and 6: nothing else changes, and a refused call changes nothing. -/
theorem nothingElseChanges (effect : NewPfl.Effect) (d : NewPfl) :
    (d.ok → d.OnlyChanges [d.pfl.key] ∧ d.pfl.OnlyDataChanges) ∧ (¬ d.ok → d.after = d.c) :=
  ⟨fun ok => ⟨(effect d ok).2.2.2.2, (effect d ok).2.2.2.1⟩, d.refused⟩

/-- 7: it always works. New conditions against the old sentence: exactly three distinct accounts, one byte of data,
and the portfolio account signs. -/
theorem initWorks (works : NewPfl.Works) (d : NewPfl) (three : d.metas.length = 3) (distinct : d.Distinct)
    (size : d.ix.size = 1) (writable : d.pfl.writable) (accountSigns : d.pfl.signed)
    (dex : IsRecord d.dex.old d.pid Rec.Dex.size Rec.Dex.marker) (funded : d.pfl.old.lamports ≠ 0)
    (owned : d.pfl.old.owner = d.pid) (fits : d.pfl.old.data.size = Rec.Portfolio.accountSize.toNat)
    (unused : byteArrayReadU32 d.pfl.old.data 0 = 0) (ownerSigns : d.owner.signed) : d.ok :=
  (works d).mpr ⟨three, distinct, size, writable, accountSigns, ownerSigns, dex, funded, owned, fits, unused⟩

/-- The example: a call that succeeds, and the same call without the owner's signature, which is refused. -/
theorem initNV (works : NewPfl.Works) (example_ : NewPfl.Example) :
    ∃ d e : NewPfl, d.ok ∧ e.c = d.c ∧ e.pid = d.pid ∧ e.metas = d.metas ∧ e.ix = d.ix ∧ e.sg = [] ∧ ¬ e.ok := by
  obtain ⟨d, ok⟩ := example_
  let e : NewPfl := { d with sg := [], fits := fits_of (fun _ => rfl) d.fits [] }
  refine ⟨d, e, ok, rfl, rfl, rfl, rfl, rfl, fun yes => ?_⟩
  have signed := ((works e).mp yes).2.2.2.2.2.1
  exact absurd signed (List.not_mem_nil)

/-! ### Op 4: `UpdateOracleAuthAndBudget`, `RejectsUnauthorizedOrSameSlot` and their two examples -/

/-- The old budget sentence, from the new condition on the price and the funding. -/
theorem budget_old (d : Price) (later : d.mkt.before.lastOracleSlot < d.c.slot)
    (h : if d.empty then d.side = 0 ∧ d.funding = 0
      else Fits d.budget ∧ d.diff ≤ d.budget ∧
        (if d.mkt.before.fundingCfg = 0 then d.side = 0 ∧ d.funding = 0
         else d.side.toNat ≤ 1 ∧ Fits d.fundingCap ∧ d.funding ≤ min d.fundingCap (d.budget - d.diff))) :
    budgetOld d.mkt.before d.c.slot d.ix := by
  have zero (f : d.funding = 0) : byteArrayReadU64 d.ix 10 = 0 := UInt64.toNat_inj.mp f
  have lt := UInt64.lt_iff_toNat_lt.mp later
  have slotsNat : (d.c.slot - d.mkt.before.lastOracleSlot).toNat = d.dt :=
    UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (Nat.le_of_lt lt))
  have max := d.c.slot.toNat_lt
  have next : (d.c.slot == d.mkt.before.lastOracleSlot + 1) = decide (d.dt = 1) := by
    have n : (d.mkt.before.lastOracleSlot + 1).toNat = d.mkt.before.lastOracleSlot.toNat + 1 := by
      rw [UInt64.toNat_add, show (1 : UInt64).toNat = 1 from rfl]
      exact Nat.mod_eq_of_lt (by omega)
    rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_eq, ← UInt64.toNat_inj, n]
    unfold Price.dt
    omega
  unfold budgetOld
  dsimp only
  change (d.empty ∧ d.side = 0 ∧ byteArrayReadU64 d.ix 10 = 0) ∨ (¬ d.empty ∧ _ ∧
    ((d.mkt.before.fundingCfg = 0 ∧ d.side = 0 ∧ byteArrayReadU64 d.ix 10 = 0) ∨
      (d.mkt.before.fundingCfg ≠ 0 ∧ d.side ≤ 1 ∧ _)))
  by_cases e : d.empty
  · rw [ite_eq_left e] at h
    exact .inl ⟨e, h.1, zero h.2⟩
  rw [ite_eq_right e] at h
  obtain ⟨-, within, funds⟩ := h
  have distance : (if d.new ≥ d.mkt.before.markPrice then d.new - d.mkt.before.markPrice
      else d.mkt.before.markPrice - d.new).toNat = d.diff := by
    unfold Price.diff
    split
    · next c =>
      rw [UInt64.toNat_sub_of_le _ _ c]
      have := UInt64.le_iff_toNat_le.mp c
      omega
    · next c =>
      have lt := UInt64.lt_iff_toNat_lt.mp (UInt64.not_le.mp c)
      rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (Nat.le_of_lt lt))]
      omega
  have budget : d.mkt.before.markPrice.toNat *
      (if (d.c.slot == d.mkt.before.lastOracleSlot + 1 && d.mkt.before.maxMoveBps > 1) = true
        then d.mkt.before.maxMoveBps >>> 1 else d.mkt.before.maxMoveBps).toNat / BPS_DEN.toNat = d.budget := by
    have half : (d.mkt.before.maxMoveBps >>> 1).toNat = d.mkt.before.maxMoveBps.toNat / 2 := by
      rw [UInt64.toNat_shiftRight, show (1 : UInt64).toNat % 64 = 1 from rfl, Nat.shiftRight_eq_div_pow]
    have one : (d.mkt.before.maxMoveBps > 1) ↔ 1 < d.mkt.before.maxMoveBps := Iff.rfl
    unfold Price.budget
    dsimp only
    rw [next, show BPS_DEN.toNat = 10000 from rfl]
    congr 2
    by_cases c : d.dt = 1 ∧ 1 < d.mkt.before.maxMoveBps
    · rw [ite_eq_left c, ite_eq_left (by simp [c.1, c.2]), half]
    · rw [ite_eq_right c, ite_eq_right (by simpa using c)]
  refine .inr ⟨e, ?_, ?_⟩
  · refine Nat.le_trans (Nat.le_of_eq (congrArg (· + (byteArrayReadU64 d.ix 10).toNat) distance))
      (Nat.le_trans ?_ (Nat.le_of_eq budget.symm))
    change d.diff + d.funding ≤ d.budget
    split at funds
    · rw [funds.2]
      exact within
    · have := Nat.le_trans funds.2.2 (Nat.min_le_right _ _)
      omega
  · split at funds
    · next c => exact .inl ⟨c, funds.1, zero funds.2⟩
    · next c =>
      refine .inr ⟨c, UInt8.le_iff_toNat_le.mpr funds.1, ?_⟩
      have cap : oracleFundingCap d.mkt.before.markPrice d.mkt.before.fundingCfg
          (d.c.slot - d.mkt.before.lastOracleSlot) = d.fundingCap := by
        unfold oracleFundingCap Price.fundingCap
        rw [slotsNat]
      refine Nat.le_trans ?_ (Nat.le_of_eq cap.symm)
      exact Nat.le_trans funds.2.2 (Nat.min_le_left _ _)

theorem updateOracleAuthAndBudget (works : Price.Works) (effect : Price.Effect) (d : Price) (ok : d.ok) :
    let b0 := d.mkt.before
    let b1 := d.mkt.after
    b0.oracleAuth = d.oracle.key ∧ d.oracle.signed ∧ b0.status = STATUS_ACTIVE ∧ b0.lastOracleSlot < d.c.slot ∧
    0 < d.new ∧ d.new ≤ MAX_PRICE ∧
    budgetOld b0 d.c.slot d.ix ∧
    b1.markPrice = d.new ∧ b1.lastOracleSlot = d.c.slot ∧
    ((b0.oiLong = 0 ∧ b0.oiShort = 0 ∧ b0.rawBasisLong = 0 ∧ b0.rawBasisShort = 0) → b1.premiumEwma = PREM_ZERO) ∧
    b1 = { b0 with markPrice := b1.markPrice, lastOracleSlot := b1.lastOracleSlot, premiumEwma := b1.premiumEwma,
                   kLong := b1.kLong, kShort := b1.kShort } ∧
    d.OnlyChanges [d.mkt.key] := by
  obtain ⟨-, -, -, -, signed, -, status, auth, slot, pos, max, budget, -⟩ := (works d).mp ok
  obtain ⟨after, -, -, only⟩ := effect d ok
  dsimp only
  rw [after]
  refine ⟨auth, signed, status, slot, pos, max, ?_, rfl, rfl, fun empty => ?_, rfl, only⟩
  · exact budget_old d slot budget
  · change d.premium = PREM_ZERO
    unfold Price.premium
    have e : d.empty := empty
    simp only [ite_eq_left e]

theorem updateOracleRejects (works : Price.Works) (d : Price)
    (h : ¬ d.oracle.signed ∨ d.mkt.before.oracleAuth ≠ d.oracle.key ∨ d.c.slot ≤ d.mkt.before.lastOracleSlot ∨
      d.mkt.before.status ≠ STATUS_ACTIVE) : ¬ d.ok ∧ d.after = d.c := by
  have no : ¬ d.ok := fun ok => by
    obtain ⟨-, -, -, -, signed, -, status, auth, slot, -⟩ := (works d).mp ok
    rcases h with h | h | h | h
    · exact h signed
    · exact h auth
    · exact UInt64.not_lt.mpr h slot
    · exact h status
  exact ⟨no, d.refused no⟩

/-- A first price: nobody holds anything, the price changes, and the premium is neutral after. -/
theorem updateOracleNV (works : Price.Works) (effect : Price.Effect) (examples : Price.Examples) :
    ∃ d : Price, d.ok ∧ d.mkt.before.oiLong = 0 ∧ d.mkt.before.oiShort = 0 ∧ d.mkt.before.markPrice ≠ d.new ∧
      d.mkt.after.markPrice = d.new ∧ d.mkt.after.lastOracleSlot = d.c.slot ∧
      d.mkt.after.premiumEwma = PREM_ZERO := by
  obtain ⟨⟨d, ok, first⟩, -⟩ := examples
  obtain ⟨-, -, -, -, -, -, -, -, -, pos, -, budget, -⟩ := (works d).mp ok
  have differs : d.mkt.before.markPrice ≠ d.new := fun e => by
    rw [first] at e
    rw [← e] at pos
    exact absurd pos (by decide)
  have empty : d.empty := by
    refine Classical.byContradiction fun no => ?_
    rw [ite_eq_right no] at budget
    obtain ⟨-, within, -⟩ := budget
    have zero : d.budget = 0 := by
      unfold Price.budget
      dsimp only
      rw [first]
      simp
    have : d.diff = d.new.toNat := by
      unfold Price.diff
      rw [first]
      simp
    have := UInt64.lt_iff_toNat_lt.mp pos
    have : (0 : UInt64).toNat = 0 := rfl
    omega
  have after := (effect d ok).1
  refine ⟨d, ok, empty.1, empty.2.1, differs, ?_, ?_, ?_⟩
  · rw [after]
  · rw [after]
  · rw [after]
    change d.premium = PREM_ZERO
    unfold Price.premium
    simp only [ite_eq_left empty]

theorem updateOracleRejectsNV (works : Price.Works) (examples : Price.Examples) :
    ∃ d e : Price, d.ok ∧ e.c = d.c ∧ e.metas = d.metas ∧ e.ix = d.ix ∧ e.sg = [] ∧
      e.mkt.before = d.mkt.before ∧ ¬ e.ok ∧ e.after = e.c := by
  obtain ⟨⟨d, ok, -⟩, -⟩ := examples
  let e : Price := { d with sg := [], fits := fits_of (fun _ => rfl) d.fits [] }
  have no := updateOracleRejects works e (.inl List.not_mem_nil)
  exact ⟨d, e, ok, rfl, rfl, rfl, rfl, rfl, no⟩

/-! ### The two sentences of the old proofs in `Verify` that read the oracle update -/

/-- `core_op4_oracle_auth_and_clamp`: who signs, the slot, the price and its bounds, the clamp of the move, and that
nothing else of the market changes. -/
theorem oracleAuthAndClamp (works : Price.Works) (effect : Price.Effect) (d : Price) (ok : d.ok) :
    let pre := d.mkt.before
    let post := d.mkt.after
    let eff := if d.c.slot == pre.lastOracleSlot + 1 ∧ pre.maxMoveBps > 1 then pre.maxMoveBps >>> 1 else pre.maxMoveBps
    d.oracle.signed ∧ pre.oracleAuth = d.oracle.key ∧ post.lastOracleSlot = d.c.slot ∧ pre.lastOracleSlot < d.c.slot ∧
    post.markPrice = d.new ∧ 0 < d.new ∧ d.new ≤ MAX_PRICE ∧ eff ≤ pre.maxMoveBps ∧
    ((pre.oiLong = 0 ∧ pre.oiShort = 0 ∧ pre.rawBasisLong = 0 ∧ pre.rawBasisShort = 0) ∨
      (if d.new ≥ pre.markPrice then d.new - pre.markPrice else pre.markPrice - d.new).toNat ≤
        pre.markPrice.toNat * eff.toNat / BPS_DEN.toNat) ∧
    post.realizedPool = pre.realizedPool ∧ post.insurance = pre.insurance ∧ post.totalPosPnl = pre.totalPosPnl ∧
    post.buffer = pre.buffer ∧ post.rewardAccrued = pre.rewardAccrued ∧ post.insFronted = pre.insFronted ∧
    post.oracleAuth = pre.oracleAuth ∧ post.dex = pre.dex ∧ post.insuranceAuth = pre.insuranceAuth ∧
    post.bufferAuth = pre.bufferAuth ∧ post.rewardRecipient = pre.rewardRecipient := by
  have old := updateOracleAuthAndBudget works effect d ok
  dsimp only at old ⊢
  obtain ⟨auth, signed, -, slot, pos, max, budget, price, at_, -, only, -⟩ := old
  refine ⟨signed, auth, at_, slot, price, pos, max, ?_, ?_, ?_⟩
  · split
    · refine UInt64.le_iff_toNat_le.mpr ?_
      rw [UInt64.toNat_shiftRight, show (1 : UInt64).toNat % 64 = 1 from rfl, Nat.shiftRight_eq_div_pow]
      omega
    · exact UInt64.le_refl _
  · rcases budget with ⟨empty, -⟩ | ⟨-, within, -⟩
    · exact .inl empty
    · refine .inr ?_
      have eq : (if d.c.slot == d.mkt.before.lastOracleSlot + 1 ∧ d.mkt.before.maxMoveBps > 1
          then d.mkt.before.maxMoveBps >>> 1 else d.mkt.before.maxMoveBps) =
          (if d.c.slot == d.mkt.before.lastOracleSlot + 1 && d.mkt.before.maxMoveBps > 1
          then d.mkt.before.maxMoveBps >>> 1 else d.mkt.before.maxMoveBps) := by
        simp only [Bool.and_eq_true, decide_eq_true_eq]
      rw [eq]
      exact Nat.le_trans (Nat.le_add_right _ _) within
  · rw [only]
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- `core_dispatch_funding_cap`: the authority signed, the market was active and older than this slot, and price and
funding are inside the old market's budget. -/
theorem fundingCap (works : Price.Works) (effect : Price.Effect) (d : Price) (ok : d.ok) :
    let old := d.mkt.before
    MarketAt d.mkt.old d.pid ∧ d.oracle.signed ∧ old.oracleAuth = d.oracle.key ∧ old.status = STATUS_ACTIVE ∧
      old.lastOracleSlot < d.c.slot ∧ 0 < d.new ∧ d.new ≤ MAX_PRICE ∧ budgetOld old d.c.slot d.ix := by
  have market : MarketAt d.mkt.old d.pid := ((works d).mp ok).2.2.2.2.2.1
  have all := updateOracleAuthAndBudget works effect d ok
  dsimp only at all ⊢
  obtain ⟨auth, signed, status, slot, pos, max, budget, -⟩ := all
  exact ⟨market, signed, auth, status, slot, pos, max, budget⟩

end Percolator.Core.OldFromNew

#print axioms Percolator.Core.OldFromNew.offsets_signers
#print axioms Percolator.Core.OldFromNew.fits_of
#print axioms Percolator.Core.OldFromNew.windDownPermissionless
#print axioms Percolator.Core.OldFromNew.windDownRejectsFresh
#print axioms Percolator.Core.OldFromNew.windDownNV
#print axioms Percolator.Core.OldFromNew.windDownRejectsFreshNV
#print axioms Percolator.Core.OldFromNew.neverOverwritesOwnerSigned
#print axioms Percolator.Core.OldFromNew.exactlyAnEmptyPortfolio
#print axioms Percolator.Core.OldFromNew.genuineDex
#print axioms Percolator.Core.OldFromNew.nothingElseChanges
#print axioms Percolator.Core.OldFromNew.initWorks
#print axioms Percolator.Core.OldFromNew.initNV
#print axioms Percolator.Core.OldFromNew.budget_old
#print axioms Percolator.Core.OldFromNew.updateOracleAuthAndBudget
#print axioms Percolator.Core.OldFromNew.updateOracleRejects
#print axioms Percolator.Core.OldFromNew.updateOracleNV
#print axioms Percolator.Core.OldFromNew.updateOracleRejectsNV
#print axioms Percolator.Core.OldFromNew.oracleAuthAndClamp
#print axioms Percolator.Core.OldFromNew.fundingCap
