import Percolator.Core.Impl.Position
import Percolator.Core.Proofs.Words
open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query Percolator Percolator.Core.Impl LeanSVM.Verify.DslArith
open LeanSVM.Verify.VerifiedHandler
namespace Percolator.Core.Proofs

theorem divUp_eq {a d : Nat} (h : 0 < d) : Audit.divUp a d = (a + d - 1) / d := by
  unfold Audit.divUp
  split
  · rename_i none
    have : a = 0 := by omega
    rw [this, Nat.div_eq_of_lt (by omega)]
  · rfl

theorem mulDivCeil_iff {a b d q : UInt64} (hd : 0 < d.toNat) :
    (mulDivCeil a b d).eval = .ok q ↔ q.toNat = Audit.divUp (a.toNat * b.toNat) d.toNat := by
  rw [divUp_eq hd, mulDivCeil_eval_ok_iff]
  refine ⟨fun h => h.2.2.2, fun h => ⟨hd, h ▸ q.toNat_lt, ?_, h⟩⟩
  rw [← h, UInt64.ofNat_toNat]

theorem divUp_le {a b d : Nat} (small : b ≤ d) : Audit.divUp (a * b) d ≤ a := by
  unfold Audit.divUp
  split
  · exact Nat.zero_le _
  · rename_i h
    have pos : 0 < d := by omega
    have := Nat.mul_le_mul_left a small
    exact Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul pos).mpr (by
      rw [Nat.succ_mul]
      omega))

/-- The units that are left. -/
theorem unitsLeft_iff (l : Rec.Leg) (m : Rec.Market) (u : UInt64) :
    (unitsLeft l.rawBasis (Audit.sideContracts l m) (Audit.sideUnits l m)).eval = .ok u ↔
      u.toNat = Audit.contractsUp l m := by
  unfold unitsLeft Audit.contractsUp
  dsimp only
  simp only [beq_iff_eq, ge_iff_le, UInt64.le_iff_toNat_le]
  by_cases h0 : Audit.sideUnits l m = 0
  · simp only [h0, ite_true, UInt64.toNat_zero]
    exact ⟨fun h => by
      cases h
      rfl, fun h => congrArg _ (UInt64.toNat_inj.mp h).symm⟩
  have h0' : (Audit.sideUnits l m).toNat ≠ 0 := fun h => h0 (UInt64.toNat_inj.mp h)
  simp only [h0, h0', ite_false]
  split
  · exact ⟨fun h => by
      cases h
      rfl, fun h => congrArg _ (UInt64.toNat_inj.mp h).symm⟩
  · exact mulDivCeil_iff (Nat.pos_of_ne_zero h0')

theorem unitsLeft_ne_error (l : Rec.Leg) (m : Rec.Market) (e : UInt64) :
    (unitsLeft l.rawBasis (Audit.sideContracts l m) (Audit.sideUnits l m)).eval ≠ .error e := by
  unfold unitsLeft
  simp only [beq_iff_eq, ge_iff_le, UInt64.le_iff_toNat_le]
  split
  · exact nofun
  split
  · exact nofun
  · rename_i h0 big
    intro h
    rcases ((mulDivCeil_eval_err_iff ..).mp h).1 with zero | large
    · exact h0 zero
    · have pos : 0 < (Audit.sideUnits l m).toNat := Nat.pos_of_ne_zero fun h => h0 (UInt64.toNat_inj.mp h)
      have le := divUp_le (a := l.rawBasis.toNat) (Nat.le_of_not_le big)
      rw [divUp_eq pos] at le
      have := l.rawBasis.toNat_lt
      omega

private theorem atLeast (s least : UInt64) :
    (if s < least then least else s).toNat = max s.toNat least.toNat := by
  split
  · next less =>
    have := UInt64.lt_iff_toNat_lt.mp less
    omega
  · next more =>
    have := Nat.le_of_not_lt fun less => more (UInt64.lt_iff_toNat_lt.mpr less)
    omega

/-- The program's margin is the margin of the promises, as long as the value of the position fits in 64 bits. -/
theorem marginOf_iff (l : Rec.Leg) (m : Rec.Market) (bps u q : UInt64) (hu : u.toNat = Audit.contractsUp l m) :
    (marginOf l.rawBasis u (Audit.sideContracts l m) (Audit.sideUnits l m) m.markPrice bps m.minMm).eval = .ok q ↔
      Audit.divUp (u.toNat * m.markPrice.toNat) POS_SCALE.toNat < 2 ^ 64 ∧
        q.toNat = Audit.marginNeeded l m bps := by
  have hp : 0 < POS_SCALE.toNat := by decide
  have hb : 0 < BPS_DEN.toNat := by decide
  unfold marginOf Audit.marginNeeded
  dsimp only
  simp only [← hu, beq_iff_eq]
  by_cases h0 : u = 0
  · subst h0
    have none : Audit.divUp 0 POS_SCALE.toNat = 0 := by decide
    have none' : Audit.divUp (0 * bps.toNat) BPS_DEN.toNat = 0 := by simp [Audit.divUp]
    have none'' : Audit.divUp 0 2000000 = 0 := by decide
    simp only [ite_true, UInt64.toNat_zero, Nat.zero_mul, none, none'', gt_iff_lt, UInt64.lt_iff_toNat_lt]
    change Except.ok _ = Except.ok q ↔ _
    rw [Except.ok.injEq, ← UInt64.toNat_inj, eq_comm]
    simp only [Nat.zero_mul] at none'
    rw [none']
    by_cases hr : l.rawBasis = 0
    · simp [hr]
    · have : 0 < l.rawBasis.toNat := Nat.pos_of_ne_zero fun h => hr (UInt64.toNat_inj.mp h)
      simp [hr, this]
  have h0' : u.toNat ≠ 0 := fun h => h0 (UInt64.toNat_inj.mp h)
  have held : l.rawBasis ≠ 0 := fun none => h0' (by
    rw [hu]
    unfold Audit.contractsUp Audit.divUp
    simp [none])
  simp only [h0, held, ite_false]
  have extra : (if (Audit.sideUnits l m == 0 || decide (Audit.sideContracts l m ≥ Audit.sideUnits l m)) = true
      then (0 : UInt64) else (u - 1) / 2000000 + 1).toNat =
      if Audit.sideUnits l m ≤ Audit.sideContracts l m then 0 else Audit.divUp u.toNat 2000000 := by
    simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq, ge_iff_le, UInt64.le_iff_toNat_le]
    by_cases cut : (Audit.sideUnits l m).toNat ≤ (Audit.sideContracts l m).toNat
    · simp [cut]
    · have some : Audit.sideUnits l m ≠ 0 := fun none => cut (by simp [none])
      simp only [some, cut, or_self, ite_false]
      have one : (u - 1).toNat = u.toNat - 1 := UInt64.toNat_sub_of_le _ _ (by
        rw [UInt64.le_iff_toNat_le]
        change 1 ≤ _
        omega)
      have := u.toNat_lt
      rw [UInt64.toNat_add, UInt64.toNat_div, one, divUp_eq (by decide)]
      refine (Nat.mod_eq_of_lt ?_).trans ?_
      · change (u.toNat - 1) / 2000000 + 1 < 2 ^ 64
        omega
      · change (u.toNat - 1) / 2000000 + 1 = _
        omega
  generalize (if (Audit.sideUnits l m == 0 || decide (Audit.sideContracts l m ≥ Audit.sideUnits l m)) = true
      then (0 : UInt64) else (u - 1) / 2000000 + 1) = more at extra ⊢
  rw [← extra]
  change (mulDivCeil _ _ _).eval >>= _ = _ ↔ _
  rw [succeeds_bind]
  constructor
  · rintro ⟨v, hv, h⟩
    have hv := (mulDivCeil_iff hp).mp hv
    obtain ⟨w, hw, h⟩ := succeeds_bind.mp h
    have hw := (mulDivCeil_iff hb).mp hw
    obtain ⟨t, ht, h⟩ := succeeds_bind.mp h
    obtain ⟨fits, rfl⟩ := succeeds_test.mp ht
    refine ⟨hv ▸ v.toNat_lt, ?_⟩
    cases Except.ok.inj h
    rw [← hv, ← hw, atLeast, UInt64.toNat_add, Nat.mod_eq_of_lt fits]
  · rintro ⟨hv, h⟩
    refine ⟨_, (mulDivCeil_iff hp).mpr (UInt64.toNat_ofNat_of_lt' hv), ?_⟩
    have hv' : (UInt64.ofNat (Audit.divUp (u.toNat * m.markPrice.toNat) POS_SCALE.toNat)).toNat =
      Audit.divUp (u.toNat * m.markPrice.toNat) POS_SCALE.toNat := UInt64.toNat_ofNat_of_lt' hv
    generalize UInt64.ofNat (Audit.divUp (u.toNat * m.markPrice.toNat) POS_SCALE.toNat) = v at hv' ⊢
    rw [← hv'] at h
    have small : Audit.divUp (v.toNat * bps.toNat) BPS_DEN.toNat + more.toNat < 2 ^ 64 := by
      have := q.toNat_lt
      omega
    have hw : (UInt64.ofNat (Audit.divUp (v.toNat * bps.toNat) BPS_DEN.toNat)).toNat =
      Audit.divUp (v.toNat * bps.toNat) BPS_DEN.toNat := UInt64.toNat_ofNat_of_lt' (by
        change _ < 2 ^ 64
        omega)
    refine succeeds_bind.mpr ⟨_, (mulDivCeil_iff hb).mpr hw, ?_⟩
    generalize UInt64.ofNat (Audit.divUp (v.toNat * bps.toNat) BPS_DEN.toNat) = w at hw ⊢
    rw [← hw] at h small
    refine succeeds_bind.mpr ⟨_, succeeds_test.mpr ⟨small, rfl⟩, ?_⟩
    refine congrArg Except.ok (UInt64.toNat_inj.mp ?_)
    rw [atLeast, UInt64.toNat_add, Nat.mod_eq_of_lt small]
    exact h.symm

/-- What the program checks for an open position `l` in the market `m`. -/
structure PositionIsReady (now : UInt64) (l : Rec.Leg) (m : Rec.Market) : Prop where
  settled : l.entryK = (if l.side = SIDE_LONG then m.kLong else m.kShort) ∧
    l.cachedMm.toNat = Audit.marginNeeded l m m.mmBps ∧ l.cachedIm.toNat = Audit.marginNeeded l m m.imBps
  locked : l.cachedMm ≤ l.lockedMm
  young : m.status = STATUS_ACTIVE →
    m.markPrice ≠ 0 ∧ now.toNat ≤ m.lastOracleSlot.toNat + m.maxStaleness.toNat
  fits : Audit.divUp (Audit.contractsUp l m * m.markPrice.toNat) POS_SCALE.toNat < 2 ^ 64

/-- A position that holds units. -/
def isOpen (l : Rec.Leg) : Bool := l.active != 0 && l.side != SIDE_FLAT

/-- Byte `off` of place `j`. -/
private theorem placeOff {j : Nat} (hj : j < 8) {start off : UInt64}
    (hs : start = Rec.Portfolio.placeOff (UInt64.ofNat j)) (ho : off.toNat < 96) :
    (start + off).toNat = 136 + j * 96 + off.toNat := by
  have h : start.toNat = 136 + j * 96 := by
    subst hs
    have hj8 : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 := by omega
    rcases hj8 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide
  rw [UInt64.toNat_add, h]
  exact Nat.mod_eq_of_lt (by omega)

/-- The words of place `j` are the words of the position there. -/
private theorem legWord (d : ByteArray) {j : Nat} (hj : j < 8) {start : UInt64}
    (hs : start = Rec.Portfolio.placeOff (UInt64.ofNat j)) (off : UInt64)
    (ho : off.toNat + 8 ≤ Rec.Leg.size.toNat)
    (f : Rec.Leg → UInt64) (hf : ∀ b : ByteArray, f (Rec.Leg.readBytes b) = byteArrayReadU64 b off.toNat) :
    byteArrayReadU64 d (start + off).toNat = f (Audit.positionIn d j) := by
  rw [placeOff hj hs (Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (by decide)) ho)]
  exact (Words.slice_u64 ho).symm.trans (hf _).symm

private theorem legByte (d : ByteArray) {j : Nat} (hj : j < 8) {start : UInt64}
    (hs : start = Rec.Portfolio.placeOff (UInt64.ofNat j)) (off : UInt64) (ho : off.toNat < Rec.Leg.size.toNat)
    (f : Rec.Leg → UInt8) (hf : ∀ b : ByteArray, f (Rec.Leg.readBytes b) = byteArrayRead b off.toNat) :
    byteArrayRead d (start + off).toNat = f (Audit.positionIn d j) := by
  rw [placeOff hj hs ho]
  exact (byteArrayRead_sliceBytes _ _ _ _ ho).symm.trans (hf _).symm

private theorem legKey (d : ByteArray) {j : Nat} (hj : j < 8) {start : UInt64}
    (hs : start = Rec.Portfolio.placeOff (UInt64.ofNat j)) :
    byteArrayReadPubkey d (start + Rec.Leg.marketOff).toNat = (Audit.positionIn d j).market := by
  rw [placeOff hj hs (by decide)]
  exact (Words.slice_key (i := Rec.Leg.marketOff.toNat) (by decide)).symm

theorem positionReady_iff {ι : Type} {l : Nat} {x : Inputs (Option ι)} {pfl : ι} {now start : UInt64} {j : Nat}
    (hj : j < 8) (hs : start = Rec.Portfolio.placeOff (UInt64.ofNat j)) :
    (positionReady (l := l) pfl now start).eval x = .ok () ↔
      PositionIsReady now (Audit.positionIn (x.acct (some pfl)).data j) (Rec.Market.readBytes (x.acct none).data) := by
  have e0 := legByte (x.acct (some pfl)).data hj hs Rec.Leg.sideOff (by decide) Rec.Leg.side fun _ => rfl
  have e1 := legWord (x.acct (some pfl)).data hj hs Rec.Leg.entryKOff (by decide) Rec.Leg.entryK fun _ => rfl
  have e2 := legWord (x.acct (some pfl)).data hj hs Rec.Leg.rawBasisOff (by decide) Rec.Leg.rawBasis fun _ => rfl
  have e3 := legWord (x.acct (some pfl)).data hj hs Rec.Leg.cachedMmOff (by decide) Rec.Leg.cachedMm fun _ => rfl
  have e4 := legWord (x.acct (some pfl)).data hj hs Rec.Leg.cachedImOff (by decide) Rec.Leg.cachedIm fun _ => rfl
  have e5 := legWord (x.acct (some pfl)).data hj hs Rec.Leg.lockedMmOff (by decide) Rec.Leg.lockedMm fun _ => rfl
  simp only [positionReady, query_bind, Query.byte, Query.word, Query.check, Scalar.query, e0, e1, e2, e3, e4, e5,
    Except.ok.injEq, exists_eq_left', exists_unit]
  generalize Audit.positionIn (x.acct (some pfl)).data j = L
  generalize (x.acct none).data = D
  have side (a b : UInt64) : byteArrayReadU64 D (if (L.side == SIDE_LONG) = true then a else b).toNat =
      if L.side == SIDE_LONG then byteArrayReadU64 D a.toNat else byteArrayReadU64 D b.toNat := by
    split
    · rfl
    · rfl
  have oi : (if L.side == SIDE_LONG then byteArrayReadU64 D Rec.Market.oiLongOff.toNat
      else byteArrayReadU64 D Rec.Market.oiShortOff.toNat) = Audit.sideContracts L (Rec.Market.readBytes D) := rfl
  have raw : (if L.side == SIDE_LONG then byteArrayReadU64 D Rec.Market.rawBasisLongOff.toNat
      else byteArrayReadU64 D Rec.Market.rawBasisShortOff.toNat) = Audit.sideUnits L (Rec.Market.readBytes D) := rfl
  have index : (if L.side == SIDE_LONG then byteArrayReadU64 D Rec.Market.kLongOff.toNat
      else byteArrayReadU64 D Rec.Market.kShortOff.toNat) =
      if L.side = SIDE_LONG then (Rec.Market.readBytes D).kLong else (Rec.Market.readBytes D).kShort := by
    simp only [beq_iff_eq]
    rfl
  have m1 : byteArrayReadU64 D Rec.Market.markPriceOff.toNat = (Rec.Market.readBytes D).markPrice := rfl
  have m2 : byteArrayReadU64 D Rec.Market.minMmOff.toNat = (Rec.Market.readBytes D).minMm := rfl
  have m3 : byteArrayReadU64 D Rec.Market.mmBpsOff.toNat = (Rec.Market.readBytes D).mmBps := rfl
  have m4 : byteArrayReadU64 D Rec.Market.imBpsOff.toNat = (Rec.Market.readBytes D).imBps := rfl
  have m5 : byteArrayReadU64 D Rec.Market.lastOracleSlotOff.toNat = (Rec.Market.readBytes D).lastOracleSlot := rfl
  have m6 : byteArrayReadU64 D Rec.Market.maxStalenessOff.toNat = (Rec.Market.readBytes D).maxStaleness := rfl
  have m7 : byteArrayRead D Rec.Market.statusOff.toNat = (Rec.Market.readBytes D).status := rfl
  simp only [side, oi, raw, index, m1, m2, m3, m4, m5, m6, m7, succeeds_test, and_true]
  generalize Rec.Market.readBytes D = M
  have age : (M.status != STATUS_ACTIVE || Portfolio.young M.markPrice now M.lastOracleSlot M.maxStaleness) = true ↔
      (M.status = STATUS_ACTIVE →
        M.markPrice ≠ 0 ∧ now.toNat ≤ M.lastOracleSlot.toNat + M.maxStaleness.toNat) := by
    have gap : (Settle.excess now M.lastOracleSlot).toNat = now.toNat - M.lastOracleSlot.toNat := by
      unfold Settle.excess
      split
      · next h => exact UInt64.toNat_sub_of_le _ _ h
      · next h =>
        rw [UInt64.le_iff_toNat_le] at h
        change 0 = _
        omega
    unfold Portfolio.young
    rw [Bool.or_eq_true, Bool.and_eq_true, bne_iff_ne, bne_iff_ne, decide_eq_true_eq, UInt64.le_iff_toNat_le, gap,
      Decidable.imp_iff_not_or]
    refine or_congr_right (and_congr_right fun _ => ?_)
    omega
  rw [age]
  simp only [beq_iff_eq, ge_iff_le, decide_eq_true_eq, unitsLeft_iff]
  constructor
  · rintro ⟨entry, young, u, hu, mm, hmm, im, him, rfl, rfl, lock⟩
    obtain ⟨fits, mmEq⟩ := (marginOf_iff L M _ u _ hu).mp hmm
    exact ⟨⟨entry, mmEq, ((marginOf_iff L M _ u _ hu).mp him).2⟩, lock, young, hu ▸ fits⟩
  · rintro ⟨⟨entry, mmEq, imEq⟩, lock, young, fits⟩
    obtain ⟨u, hu⟩ : ∃ u : UInt64, u.toNat = Audit.contractsUp L M := by
      cases h : (unitsLeft L.rawBasis (Audit.sideContracts L M) (Audit.sideUnits L M)).eval with
      | ok u => exact ⟨u, (unitsLeft_iff L M u).mp h⟩
      | error e => exact absurd h (unitsLeft_ne_error L M e)
    rw [← hu] at fits
    exact ⟨entry, young, u, hu, _, (marginOf_iff L M _ u _ hu).mpr ⟨fits, mmEq⟩, _,
      (marginOf_iff L M _ u _ hu).mpr ⟨fits, imEq⟩, rfl, rfl, lock⟩

/-- An open position `l` is ready: its market is among the accounts after the declared ones, and fits. -/
def HasReadyMarket (now : UInt64) (pid : Pubkey) (rest : List TrailEntry) (l : Rec.Leg) : Prop :=
  ∃ e, findEval l.market PErr.stalePortfolioLeg PErr.aliasedAccounts rest = .ok e ∧ e.acct.owner = pid ∧
    e.acct.lamports ≠ 0 ∧ UInt64.ofNat e.acct.data.size = Rec.Market.size ∧
    byteArrayReadU32 e.acct.data 0 = Rec.Market.marker ∧ PositionIsReady now l (Rec.Market.readBytes e.acct.data)

theorem placeReady_iff {x : Inputs Unit} {now start : UInt64} {j : Nat}
    (hj : j < 8) (hs : start = Rec.Portfolio.placeOff (UInt64.ofNat j)) :
    (placeReady (l := 0) () now start).eval x = .ok () ↔
      (isOpen (Audit.positionIn (x.acct ()).data j) = true →
        HasReadyMarket now x.pid x.rest (Audit.positionIn (x.acct ()).data j)) := by
  have a := legByte (x.acct ()).data hj hs Rec.Leg.activeOff (by decide) Rec.Leg.active fun _ => rfl
  have s := legByte (x.acct ()).data hj hs Rec.Leg.sideOff (by decide) Rec.Leg.side fun _ => rfl
  have k := legKey (x.acct ()).data hj hs
  simp only [placeReady, query_bind, Query.byte, a, s, Except.ok.injEq, exists_eq_left', Query.branch]
  change (if isOpen _ = true then _ else _) = _ ↔ _
  split
  · rename_i open_
    simp only [open_, forall_const]
    simp only [findTrailing, withTrailing, Key.get, k]
    refine succeeds_bind.trans (exists_congr fun e => and_congr_right fun _ => ?_)
    rw [query_bind, exists_unit, AccountSpec.check_eval_ok_iff, positionReady_iff hj hs]
    constructor
    · rintro ⟨sat, ready⟩
      exact ⟨sat.owner, sat.lamports rfl, sat.exactSize _ rfl, sat.tag 0 Rec.Market.marker rfl, ready⟩
    · rintro ⟨own, lam, size, tag, ready⟩
      refine ⟨⟨nofun, nofun, own, fun _ => ?_, nofun, ?_, fun _ => lam, ?_⟩, ready⟩
      · change _ ≤ UInt64.ofNat e.acct.data.size
        rw [size]
        exact UInt64.le_refl _
      · rintro _ _ ⟨⟩
        exact tag
      · rintro _ ⟨⟩
        exact size
  · rename_i closed
    exact ⟨fun _ isOpen => absurd isOpen closed, fun _ => rfl⟩

private theorem onePlace_eval (now start : UInt64) (x : Inputs Unit) :
    (onePlace now start).eval x = (placeReady (l := 0) () now start).eval x := rfl

/-- Every open position of the portfolio is ready. -/
theorem positionsReady_iff {ι : Type} {l : Nat} {x : Inputs ι} {pfl : ι} {now : UInt64} :
    (positionsReady (l := l) pfl now).eval x = .ok () ↔
      ∀ j < MAX_LEGS.toNat, isOpen (Audit.positionIn (x.acct pfl).data j) = true →
        HasReadyMarket now x.pid x.rest (Audit.positionIn (x.acct pfl).data j) := by
  have p {j : Nat} (hj : j < 8) {start : UInt64} (hs : start = Rec.Portfolio.placeOff (UInt64.ofNat j)) :=
    placeReady_iff (x := Impl.onlyInputs x pfl) (now := now) hj hs
  change (placesSpec now).eval (Impl.onlyInputs x pfl) = _ ↔ _
  simp only [placesSpec, query_bind, exists_unit, onePlace_eval]
  rw [p (j := 0) (start := Rec.Portfolio.placeOff 0) (by decide) rfl,
    p (j := 1) (start := Rec.Portfolio.placeOff 1) (by decide) rfl,
    p (j := 2) (start := Rec.Portfolio.placeOff 2) (by decide) rfl,
    p (j := 3) (start := Rec.Portfolio.placeOff 3) (by decide) rfl,
    p (j := 4) (start := Rec.Portfolio.placeOff 4) (by decide) rfl,
    p (j := 5) (start := Rec.Portfolio.placeOff 5) (by decide) rfl,
    p (j := 6) (start := Rec.Portfolio.placeOff 6) (by decide) rfl,
    p (j := 7) (start := Rec.Portfolio.placeOff 7) (by decide) rfl]
  constructor
  · rintro ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩ j hj
    have hj8 : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 := by
      change j < 8 at hj
      omega
    rcases hj8 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact h0
    · exact h1
    · exact h2
    · exact h3
    · exact h4
    · exact h5
    · exact h6
    · exact h7
  · intro h
    exact ⟨h 0 (by decide), h 1 (by decide), h 2 (by decide), h 3 (by decide), h 4 (by decide), h 5 (by decide),
      h 6 (by decide), h 7 (by decide)⟩
private theorem bound_bind {ι α β : Type} {l : Nat} {q : Query ι l α} {f : α → Query ι l β} {x : Inputs ι}
    (first : q.bounded x) (rest : ∀ a, (f a).bounded x) : (q >>= f).bounded x := ⟨first, fun a _ => rest a⟩

private theorem positionReady_bounded {ι : Type} {l : Nat} {x : Inputs (Option ι)} {pfl : ι} {now start : UInt64}
    (leg : ∀ (off : UInt64) (n : Nat), off.toNat + n ≤ 96 → 0 < n → Fits x (some pfl) (start + off) n)
    (mkt : ∀ (off : UInt64) (n : Nat), off.toNat + n ≤ Rec.Market.size.toNat → Fits x none off n) :
    (positionReady (l := l) pfl now start).bounded x := by
  unfold positionReady
  repeat' first
    | exact trivial
    | exact leg _ _ (by decide) (by decide)
    | exact mkt _ _ (by decide)
    | refine bound_bind ?_ fun _ => ?_
    | (change Fits x none (if _ then _ else _) 8
       split)

private theorem placesSpec_bounded {x : Inputs Unit} {now : UInt64}
    (each : ∀ j < 8, (onePlace now (Rec.Portfolio.placeOff (UInt64.ofNat j))).bounded x) :
    (placesSpec now).bounded x := by
  unfold placesSpec
  exact bound_bind (each 0 (by decide)) fun _ => bound_bind (each 1 (by decide)) fun _ =>
    bound_bind (each 2 (by decide)) fun _ => bound_bind (each 3 (by decide)) fun _ =>
    bound_bind (each 4 (by decide)) fun _ => bound_bind (each 5 (by decide)) fun _ =>
    bound_bind (each 6 (by decide)) fun _ => each 7 (by decide)

private theorem placeReady_bounded {x : Inputs Unit} {now start : UInt64} {j : Nat} (hj : j < 8)
    (hs : start = Rec.Portfolio.placeOff (UInt64.ofNat j))
    (size : UInt64.ofNat (x.acct ()).data.size = Rec.Portfolio.accountSize) :
    (placeReady (l := 0) () now start).bounded x := by
  have fit (off : UInt64) (n : Nat) (h : off.toNat + n ≤ 96) (pos : 0 < n) :
      AccountRegion.fits (UInt64.ofNat (x.acct ()).data.size).toNat (start + off).toNat n := by
    rw [size]
    change (start + off).toNat + n ≤ _
    rw [placeOff hj hs (by omega)]
    exact Nat.le_trans (by omega : _ ≤ 904) (by decide)
  refine bound_bind (fit _ _ (by decide) (by decide)) fun _ => bound_bind (fit _ _ (by decide) (by decide)) fun _ => ?_
  simp only [Query.branch]
  split
  · refine ⟨fit _ _ (by decide) (by decide), fun e _ =>
      ⟨AccountSpec.check_bounded none (Rec.Market.account {}) (by decide) _, fun _ ok => ?_⟩⟩
    have sat := (AccountSpec.check_eval_ok_iff none (Rec.Market.account {}) _).mp ok
    refine positionReady_bounded fit fun off n h => ?_
    change AccountRegion.fits (UInt64.ofNat e.acct.data.size).toNat off.toNat n
    rw [show UInt64.ofNat e.acct.data.size = Rec.Market.size from sat.exactSize _ rfl]
    exact h
  · trivial

private theorem onePlace_bounded (now start : UInt64) (x : Inputs Unit) :
    (onePlace now start).bounded x = (placeReady (l := 0) () now start).bounded x := rfl

private theorem positionsReady_bounded_eq {ι : Type} {l : Nat} (x : Inputs ι) (pfl : ι) (now : UInt64) :
    (positionsReady (l := l) pfl now).bounded x = (placesSpec now).bounded (Impl.onlyInputs x pfl) := rfl

/-- All reads of the check stay inside the portfolio and the market. -/
theorem positionsReady_bounded {ι : Type} {l : Nat} {x : Inputs ι} {pfl : ι} {now : UInt64}
    (size : UInt64.ofNat (x.acct pfl).data.size = Rec.Portfolio.accountSize) :
    (positionsReady (l := l) pfl now).bounded x := by
  rw [positionsReady_bounded_eq]
  refine placesSpec_bounded fun j hj => ?_
  rw [onePlace_bounded]
  exact placeReady_bounded hj rfl size

end Percolator.Core.Proofs
