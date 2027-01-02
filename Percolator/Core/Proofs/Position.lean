import Percolator.Core.Impl.WithdrawCollateral
import Percolator.Core.Impl.Position
import Percolator.Core.Proofs.Words
import Percolator.Core.Proofs.Settle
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

/-- A position that holds something was written at a factor above 0, at least as large as its side's now. -/
def Sound (l : Rec.Leg) (m : Rec.Market) : Prop :=
  l.qty = 0 ∨ 0 < l.factor.toNat ∧ (Audit.sideFactor l m).toNat ≤ l.factor.toNat

/-- The program counts the contracts of the promises, rounded up. -/
theorem contractsUp_eval {l : Rec.Leg} {m : Rec.Market} (sound : Sound l m) :
    ∃ u : UInt64, (contractsUp l.qty l.factor (Audit.sideFactor l m)).eval = .ok u ∧
      u.toNat = Audit.contractsUp l m := by
  have parts : 0 < PARTS.toNat := by decide
  have one : (1 : UInt64).toNat = 1 := rfl
  have same : Audit.PARTS = PARTS.toNat := rfl
  unfold contractsUp Audit.contractsUp
  rw [same]
  by_cases none : l.qty = 0
  · refine ⟨0, by simp [none, Scalar.eval_ok_pure], ?_⟩
    simp [none, Audit.divUp]
  obtain ⟨pos, less⟩ := sound.resolve_left none
  have size (a d : Nat) (h : 0 < d) : Audit.divUp a d = ceilDiv a d := rfl
  have fits : ceilDiv (l.qty.toNat * (Audit.sideFactor l m).toNat) l.factor.toNat ≤ l.qty.toNat := by
    have := divUp_le (a := l.qty.toNat) less
    exact this
  have below := l.qty.toNat_lt
  obtain ⟨v, vIs, vNat⟩ : ∃ v : UInt64, (Scalar.ite (Audit.sideFactor l m = l.factor) (pure l.qty)
      (mulDivCeil l.qty (Audit.sideFactor l m) l.factor)).eval = .ok v ∧
      v.toNat = ceilDiv (l.qty.toNat * (Audit.sideFactor l m).toNat) l.factor.toNat := by
    rw [Scalar.eval_ite]
    by_cases eq : Audit.sideFactor l m = l.factor
    · refine ⟨l.qty, by rw [ite_eq_left (decide_eq_true eq)]; rfl, ?_⟩
      rw [eq, Settle.ceilDiv_eq, Nat.add_sub_assoc pos, Nat.mul_comm, Nat.mul_add_div pos,
        Nat.div_eq_of_lt (show l.factor.toNat - 1 < l.factor.toNat by omega), Nat.add_zero]
    · refine ⟨UInt64.ofNat (ceilDiv (l.qty.toNat * (Audit.sideFactor l m).toNat) l.factor.toNat), ?_,
        UInt64.toNat_ofNat_of_lt' (Nat.lt_of_le_of_lt fits below)⟩
      rw [ite_eq_right (by rw [decide_eq_true_eq]; exact eq)]
      exact (mulDivCeil_iff pos).mpr (UInt64.toNat_ofNat_of_lt' (Nat.lt_of_le_of_lt fits below))
  have whole : ceilDiv (v.toNat * 1) PARTS.toNat =
      ceilDiv (l.qty.toNat * (Audit.sideFactor l m).toNat) (l.factor.toNat * PARTS.toNat) := by
    rw [Nat.mul_one, vNat, Settle.ceilDiv_ceilDiv _ _ _ pos parts]
  have small : ceilDiv (v.toNat * 1) PARTS.toNat < 2 ^ 64 := by
    have : ceilDiv (v.toNat * 1) PARTS.toNat ≤ v.toNat :=
      divUp_le (a := v.toNat) (b := 1) (d := PARTS.toNat) parts
    exact Nat.lt_of_le_of_lt this v.toNat_lt
  refine ⟨UInt64.ofNat (ceilDiv (v.toNat * 1) PARTS.toNat), ?_,
    (UInt64.toNat_ofNat_of_lt' small).trans whole⟩
  simp only [beq_iff_eq, none, ite_false]
  rw [Scalar.eval_ok_bind]
  exact ⟨v, vIs, (mulDivCeil_iff parts).mpr (by rw [one]; exact UInt64.toNat_ofNat_of_lt' small)⟩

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
    (marginOf l.qty u m.markPrice bps m.minMm).eval = .ok q ↔
      (l.qty ≠ 0 → Audit.divUp (u.toNat * m.markPrice.toNat) POS_SCALE.toNat < 2 ^ 64) ∧
        q.toNat = Audit.marginNeeded l m bps := by
  have hp : 0 < POS_SCALE.toNat := by decide
  have hb : 0 < BPS_DEN.toNat := by decide
  unfold marginOf Audit.marginNeeded
  dsimp only
  simp only [← hu, beq_iff_eq]
  by_cases h0 : l.qty = 0
  · simp only [h0, ite_true, ne_eq, not_true_eq_false, false_implies, true_and]
    change Except.ok _ = Except.ok q ↔ _
    rw [Except.ok.injEq, ← UInt64.toNat_inj, eq_comm]
    rfl
  simp only [h0, ite_false, ne_eq, not_false_eq_true, forall_const]
  change (mulDivCeil _ _ _).eval >>= _ = _ ↔ _
  rw [succeeds_bind]
  constructor
  · rintro ⟨v, hv, h⟩
    have hv := (mulDivCeil_iff hp).mp hv
    obtain ⟨w, hw, h⟩ := succeeds_bind.mp h
    have hw := (mulDivCeil_iff hb).mp hw
    refine ⟨hv ▸ v.toNat_lt, ?_⟩
    cases Except.ok.inj h
    rw [← hv, ← hw, atLeast]
  · rintro ⟨hv, h⟩
    refine ⟨_, (mulDivCeil_iff hp).mpr (UInt64.toNat_ofNat_of_lt' hv), ?_⟩
    have hv' : (UInt64.ofNat (Audit.divUp (u.toNat * m.markPrice.toNat) POS_SCALE.toNat)).toNat =
      Audit.divUp (u.toNat * m.markPrice.toNat) POS_SCALE.toNat := UInt64.toNat_ofNat_of_lt' hv
    generalize UInt64.ofNat (Audit.divUp (u.toNat * m.markPrice.toNat) POS_SCALE.toNat) = v at hv' ⊢
    rw [← hv'] at h
    have small : Audit.divUp (v.toNat * bps.toNat) BPS_DEN.toNat < 2 ^ 64 := by
      have := q.toNat_lt
      omega
    have hw : (UInt64.ofNat (Audit.divUp (v.toNat * bps.toNat) BPS_DEN.toNat)).toNat =
      Audit.divUp (v.toNat * bps.toNat) BPS_DEN.toNat := UInt64.toNat_ofNat_of_lt' small
    refine succeeds_bind.mpr ⟨_, (mulDivCeil_iff hb).mpr hw, ?_⟩
    generalize UInt64.ofNat (Audit.divUp (v.toNat * bps.toNat) BPS_DEN.toNat) = w at hw ⊢
    refine congrArg Except.ok (UInt64.toNat_inj.mp ?_)
    rw [atLeast, hw]
    exact h.symm

/-- What the program checks for an open position `l` in the market `m`. -/
structure PositionIsReady (now : UInt64) (l : Rec.Leg) (m : Rec.Market) : Prop where
  settled : l.entryK = (if l.side = SIDE_LONG then m.kLong else m.kShort) ∧
    l.cachedMm.toNat = Audit.marginNeeded l m m.mmBps ∧ l.cachedIm.toNat = Audit.marginNeeded l m m.imBps
  locked : l.cachedMm ≤ l.lockedMm
  young : m.status = STATUS_ACTIVE →
    m.markPrice ≠ 0 ∧ now.toNat ≤ m.lastOracleSlot.toNat + m.maxStaleness.toNat
  fits : Audit.divUp (Audit.contractsUp l m * m.markPrice.toNat) POS_SCALE.toNat < 2 ^ 64

/-- A position that holds something. -/
def isOpen (l : Rec.Leg) : Bool := l.active != 0 && l.side != SIDE_FLAT

/-- Byte `off` of place `j`. -/
private theorem placeOff {j : Nat} (hj : j < 8) {start off : UInt64}
    (hs : start = Rec.Portfolio.placeOff (UInt64.ofNat j)) (ho : off.toNat < 104) :
    (start + off).toNat = 136 + j * 104 + off.toNat := by
  have h : start.toNat = 136 + j * 104 := by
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
    (hj : j < 8) (hs : start = Rec.Portfolio.placeOff (UInt64.ofNat j))
    (sound : Sound (Audit.positionIn (x.acct (some pfl)).data j) (Rec.Market.readBytes (x.acct none).data)) :
    (positionReady (l := l) pfl now start).eval x = .ok () ↔
      PositionIsReady now (Audit.positionIn (x.acct (some pfl)).data j) (Rec.Market.readBytes (x.acct none).data) := by
  have e0 := legByte (x.acct (some pfl)).data hj hs Rec.Leg.sideOff (by decide) Rec.Leg.side fun _ => rfl
  have e1 := legWord (x.acct (some pfl)).data hj hs Rec.Leg.entryKOff (by decide) Rec.Leg.entryK fun _ => rfl
  have e2 := legWord (x.acct (some pfl)).data hj hs Rec.Leg.qtyOff (by decide) Rec.Leg.qty fun _ => rfl
  have e3 := legWord (x.acct (some pfl)).data hj hs Rec.Leg.cachedMmOff (by decide) Rec.Leg.cachedMm fun _ => rfl
  have e4 := legWord (x.acct (some pfl)).data hj hs Rec.Leg.cachedImOff (by decide) Rec.Leg.cachedIm fun _ => rfl
  have e5 := legWord (x.acct (some pfl)).data hj hs Rec.Leg.lockedMmOff (by decide) Rec.Leg.lockedMm fun _ => rfl
  have e6 := legWord (x.acct (some pfl)).data hj hs Rec.Leg.factorOff (by decide) Rec.Leg.factor fun _ => rfl
  simp only [positionReady, query_bind, Query.byte, Query.word, Query.check, Scalar.query, e0, e1, e2, e3, e4, e5, e6,
    Except.ok.injEq, exists_eq_left', exists_unit]
  revert sound
  generalize Audit.positionIn (x.acct (some pfl)).data j = L
  generalize (x.acct none).data = D
  intro sound
  have side (a b : UInt64) : byteArrayReadU64 D (if (L.side == SIDE_LONG) = true then a else b).toNat =
      if L.side == SIDE_LONG then byteArrayReadU64 D a.toNat else byteArrayReadU64 D b.toNat := by
    split
    · rfl
    · rfl
  have factors : (if L.side == SIDE_LONG then byteArrayReadU64 D Rec.Market.factorLongOff.toNat
      else byteArrayReadU64 D Rec.Market.factorShortOff.toNat) = Audit.sideFactor L (Rec.Market.readBytes D) := rfl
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
  simp only [side, factors, index, m1, m2, m3, m4, m5, m6, m7, succeeds_test, and_true]
  revert sound
  generalize Rec.Market.readBytes D = M
  intro sound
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
  obtain ⟨v, counted, vNat⟩ := contractsUp_eval sound
  rw [age]
  simp only [beq_iff_eq, ge_iff_le, decide_eq_true_eq, counted, Except.ok.injEq]
  constructor
  · rintro ⟨entry, young, u, hu, mm, hmm, im, him, rfl, rfl, lock⟩
    have hv : u.toNat = Audit.contractsUp L M := by
      cases hu
      exact vNat
    obtain ⟨fits, mmEq⟩ := (marginOf_iff L M _ u _ hv).mp hmm
    refine ⟨⟨entry, mmEq, ((marginOf_iff L M _ u _ hv).mp him).2⟩, lock, young, ?_⟩
    rcases Decidable.em (L.qty = 0) with none | held
    · rw [show Audit.contractsUp L M = 0 by simp [Audit.contractsUp, Audit.divUp, none], Nat.zero_mul]
      exact (by decide : Audit.divUp 0 POS_SCALE.toNat < 2 ^ 64)
    · rw [← hv]
      exact fits held
  · rintro ⟨⟨entry, mmEq, imEq⟩, lock, young, fits⟩
    rw [← vNat] at fits
    exact ⟨entry, young, v, rfl, _, (marginOf_iff L M _ v _ vNat).mpr ⟨fun _ => fits, mmEq⟩, _,
      (marginOf_iff L M _ v _ vNat).mpr ⟨fun _ => fits, imEq⟩, rfl, rfl, lock⟩

/-- An open position `l` is ready: its market is among the accounts after the declared ones, and fits. -/
def HasReadyMarket (now : UInt64) (pid : Pubkey) (rest : List TrailEntry) (l : Rec.Leg) : Prop :=
  ∃ e, findEval l.market PErr.stalePortfolioLeg PErr.aliasedAccounts rest = .ok e ∧ e.acct.owner = pid ∧
    e.acct.lamports ≠ 0 ∧ UInt64.ofNat e.acct.data.size = Rec.Market.size ∧
    byteArrayReadU32 e.acct.data 0 = Rec.Market.marker ∧ PositionIsReady now l (Rec.Market.readBytes e.acct.data)

/-- What `Sane` gives for an open position and the market that the caller passed for it. -/
def SoundPlace (rest : List TrailEntry) (l : Rec.Leg) : Prop := isOpen l = true →
  ∀ e, findEval l.market PErr.stalePortfolioLeg PErr.aliasedAccounts rest = .ok e →
    Sound l (Rec.Market.readBytes e.acct.data)

theorem placeReady_iff {x : Inputs Unit} {now start : UInt64} {j : Nat}
    (hj : j < 8) (hs : start = Rec.Portfolio.placeOff (UInt64.ofNat j))
    (sound : SoundPlace x.rest (Audit.positionIn (x.acct ()).data j)) :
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
    refine succeeds_bind.trans (exists_congr fun e => and_congr_right fun found => ?_)
    rw [query_bind, exists_unit, AccountSpec.check_eval_ok_iff,
      positionReady_iff hj hs (by exact sound open_ e found)]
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

/-- Every open position of the portfolio is ready. -/
theorem positionsReady_iff {ι : Type} {l : Nat} {x : Inputs ι} {pfl : ι} {now : UInt64}
    (sound : ∀ j < MAX_LEGS.toNat, SoundPlace x.rest (Audit.positionIn (x.acct pfl).data j)) :
    (Impl.Withdraw.positionsReady (l := l) pfl now).eval x = .ok () ↔
      ∀ j < MAX_LEGS.toNat, isOpen (Audit.positionIn (x.acct pfl).data j) = true →
        HasReadyMarket now x.pid x.rest (Audit.positionIn (x.acct pfl).data j) := by
  have p {j : Nat} (hj : j < 8) {start : UInt64} (hs : start = Rec.Portfolio.placeOff (UInt64.ofNat j)) :=
    placeReady_iff (x := Query.onlyInputs x pfl) (now := now) hj hs (sound j hj)
  change (placesSpec now).eval (Query.onlyInputs x pfl) = _ ↔ _
  simp only [placesSpec, query_bind, exists_unit]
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
    (leg : ∀ (off : UInt64) (n : Nat), off.toNat + n ≤ 104 → 0 < n → Fits x (some pfl) (start + off) n)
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
    (each : ∀ j < 8, (placeReady (l := 0) () now (Rec.Portfolio.placeOff (UInt64.ofNat j))).bounded x) :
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
  have fit (off : UInt64) (n : Nat) (h : off.toNat + n ≤ 104) (pos : 0 < n) :
      AccountRegion.fits (UInt64.ofNat (x.acct ()).data.size).toNat (start + off).toNat n := by
    rw [size]
    change (start + off).toNat + n ≤ _
    rw [placeOff hj hs (by omega)]
    exact Nat.le_trans (by omega : _ ≤ 968) (by decide)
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

private theorem positionsReady_bounded_eq {ι : Type} {l : Nat} (x : Inputs ι) (pfl : ι) (now : UInt64) :
    (Impl.Withdraw.positionsReady (l := l) pfl now).bounded x = (placesSpec now).bounded (Query.onlyInputs x pfl) := rfl

/-- All reads of the check stay inside the portfolio and the market. -/
theorem positionsReady_bounded {ι : Type} {l : Nat} {x : Inputs ι} {pfl : ι} {now : UInt64}
    (size : UInt64.ofNat (x.acct pfl).data.size = Rec.Portfolio.accountSize) :
    (Impl.Withdraw.positionsReady (l := l) pfl now).bounded x := by
  rw [positionsReady_bounded_eq]
  refine placesSpec_bounded fun j hj => ?_
  exact placeReady_bounded hj rfl size

end Percolator.Core.Proofs
