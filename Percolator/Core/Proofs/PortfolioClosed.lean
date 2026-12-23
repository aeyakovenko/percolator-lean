import Percolator.Core.Proofs.PortfolioMarkets

/-! # What the markets hold after broke positions were closed -/
set_option autoImplicit false
namespace Percolator.Core.Proofs.PortfolioMarkets
open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.PassedWalk LeanSVM.Verify.VerifiedHandler
open LeanSVM.Verify.HandlerContract LeanSVM.Verify.DslSubWordAndSize LeanSVM.Verify.ConstructiveChainAuto
open Percolator Percolator.Core.Audit Percolator.Core.Impl.Settle Percolator.Core.Impl.Portfolio
open Percolator.Core.Proofs.Words Percolator.Core.Proofs.PortfolioAttempt Percolator.Core.Proofs.PortfolioBooked
open Percolator.Core.Proofs.ClearPosition (clear_of apart_of)
open Percolator.Core.Impl.PortfolioWalk (Written poolWords sideWords closeBroken)

/-! ### The first word of a market: only its status byte is replaced -/

theorem setByte_bytes (w : UInt64) (b : UInt8) : u64ToLeBytes (setByte w 4 b) =
    [w.toUInt8, (w >>> 8).toUInt8, (w >>> 16).toUInt8, (w >>> 24).toUInt8, b, (w >>> 40).toUInt8,
      (w >>> 48).toUInt8, (w >>> 56).toUInt8] := by
  have mask : (0xFFFFFFFFFFFFFFFF : UInt64) - ((0xFF : UInt64) <<< (8 * 4)) = 0xFFFFFF00FFFFFFFF := by decide
  have shift : (8 * 4 : UInt64) = 32 := by decide
  unfold setByte u64ToLeBytes
  rw [mask, shift]
  simp only [List.cons.injEq, and_true]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
  · refine UInt8.toBitVec_inj.mp (BitVec.eq_of_getLsbD_eq fun i hi => ?_)
    rcases i with _ | _ | _ | _ | _ | _ | _ | _ | i
    all_goals first | (exfalso; omega) | simp

theorem read_bytes (d : ByteArray) : u64ToLeBytes (byteArrayReadU64 d 0) =
    [byteArrayRead d 0, byteArrayRead d 1, byteArrayRead d 2, byteArrayRead d 3, byteArrayRead d 4, byteArrayRead d 5,
      byteArrayRead d 6, byteArrayRead d 7] := by
  unfold byteArrayReadU64 byteArrayReadU32 u64ToLeBytes
  simp only [List.cons.injEq, and_true]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
  · refine UInt8.toBitVec_inj.mp (BitVec.eq_of_getLsbD_eq fun i hi => ?_)
    rcases i with _ | _ | _ | _ | _ | _ | _ | _ | i
    all_goals first | (exfalso; omega) | simp [-UInt32.toUInt64_shiftLeft]

theorem setByte_read (d : ByteArray) (b : UInt8) : u64ToLeBytes (setByte (byteArrayReadU64 d 0) 4 b) =
    [byteArrayRead d 0, byteArrayRead d 1, byteArrayRead d 2, byteArrayRead d 3, b, byteArrayRead d 5,
      byteArrayRead d 6, byteArrayRead d 7] := by
  rw [setByte_bytes]
  have bytes := read_bytes d
  unfold u64ToLeBytes at bytes
  simp only [List.cons.injEq, and_true] at bytes
  obtain ⟨h0, h1, h2, h3, -, h5, h6, h7⟩ := bytes
  rw [h0, h1, h2, h3, h5, h6, h7]

/-- Writing the status that is there already changes nothing. -/
theorem setByte_same (d : ByteArray) : setByte (byteArrayReadU64 d 0) 4 (byteArrayRead d 4) = byteArrayReadU64 d 0 :=
  u64ToLeBytes_injective ((setByte_read d _).trans (read_bytes d).symm)

theorem word0_byte {d : ByteArray} (size : 8 ≤ d.size) {pre post : Contract.Words} {v : UInt64} (later : Clear post 0 8)
    {i : Nat} (lt : i < 8) : byteArrayRead (put d (pre ++ (0, v) :: post)) i = ((u64ToLeBytes v)[i]?).getD 0 := by
  have split : put d (pre ++ (0, v) :: post) = put (patch (put d pre) 0 (u64ToLeBytes v)) post := by
    unfold put
    rw [List.foldl_append, List.foldl_cons]
    rfl
  have inside : i < (put d pre).size := by
    rw [put_size]
    omega
  rw [split, byte_other (later.sub (Nat.zero_le _) (by omega)), patch_byte inside, ite_eq_left (Nat.zero_le _),
    Nat.sub_zero]
  have : i < (u64ToLeBytes v).length := lt
  rw [List.getElem?_eq_getElem this]
  rfl

theorem u32_same {d e : ByteArray} (h0 : byteArrayRead d 0 = byteArrayRead e 0)
    (h1 : byteArrayRead d 1 = byteArrayRead e 1) (h2 : byteArrayRead d 2 = byteArrayRead e 2)
    (h3 : byteArrayRead d 3 = byteArrayRead e 3) : byteArrayReadU32 d 0 = byteArrayReadU32 e 0 := by
  unfold byteArrayReadU32
  rw [h0, h1, h2, h3]

theorem u16_same {d e : ByteArray} (h6 : byteArrayRead d 6 = byteArrayRead e 6)
    (h7 : byteArrayRead d 7 = byteArrayRead e 7) : byteArrayReadU16 d 6 = byteArrayReadU16 e 6 := by
  unfold byteArrayReadU16
  rw [h6, h7]

/-! ### All words -/

/-- Where the words of the two calls stand, in the order in which they are written. -/
abbrev longPlaces : List Nat := [176, 184, 192, 360, 440, 448, 0, 400, 456, 288, 208, 224, 240, 216, 248]
abbrev shortPlaces : List Nat := [176, 184, 192, 360, 440, 448, 0, 400, 456, 288, 216, 232, 248, 208, 240]

/-- The market after the call, if the position was long. -/
theorem market_long {d : ByteArray} (size : d.size = 464) {w : Written} (side : (w.side == SIDE_LONG) = true)
    {st : UInt8}
    (word : w.word0 = setByte (byteArrayReadU64 d 0) 4 st) :
    Market.readBytes (put d (poolWords w (sideWords w)).words) =
      { withPool (Market.readBytes d) ⟨w.cash, w.insurance, w.owed, w.lent, w.lentEver, w.repaidEver⟩ with
        status := st, buffer := w.buffer, cumBadDebtPaid := w.bufferPaidEver, activeLegs := w.openPositions,
        oiLong := w.ownContracts, rawBasisLong := w.ownUnits, adlLong := w.ownCut, oiShort := w.otherContracts,
        adlShort := w.otherCut } := by
  obtain ⟨words, split⟩ : ∃ l, l = (poolWords w (sideWords w)).words := ⟨_, rfl⟩
  have ws : words = [(176, w.cash), (184, w.insurance), (192, w.owed), (360, w.lent),
      (440, w.lentEver), (448, w.repaidEver)] ++ (0, w.word0) :: [(400, w.buffer), (456, w.bufferPaidEver),
      (288, w.openPositions), (208, w.ownContracts), (224, w.ownUnits), (240, w.ownCut),
      (216, w.otherContracts), (248, w.otherCut)] := by
    rw [split]
    unfold sideWords
    rw [side]
    rfl
  rw [← split]
  have low (i : Nat) (lt : i < 8) : byteArrayRead (put d words) i = ((u64ToLeBytes w.word0)[i]?).getD 0 := by
    rw [ws]
    exact word0_byte (by omega) (clear_of (offs := [400, 456, 288, 208, 224, 240, 216, 248]) rfl (by decide)) lt
  rw [word, setByte_read] at low
  have offs : words.map (·.1.toNat) =
      longPlaces := by
    rw [ws]
    rfl
  have tag := u32_same (low 0 (by decide)) (low 1 (by decide)) (low 2 (by decide)) (low 3 (by decide))
  have status := low 4 (by decide)
  have front := u16_same (low 6 (by decide)) (low 7 (by decide))
  have c (o m : Nat) (h : ∀ a ∈ longPlaces, o + m ≤ a ∨ a + 8 ≤ o) :=
    clear_of offs h
  have u (o : Nat) (h : ∀ a ∈ longPlaces, o + 8 ≤ a ∨ a + 8 ≤ o) :=
    u64_other (c o 8 h) d
  have k (o : Nat) (h : ∀ a ∈ longPlaces, o + 32 ≤ a ∨ a + 8 ≤ o) :=
    key_other (c o 32 h) d
  have v (o : Nat) (h : (∀ a ∈ longPlaces,
      a = o ∨ o + 8 ≤ a ∨ a + 8 ≤ o) ∧ o + 8 ≤ 464) := u64_put (apart_of offs h.1) (size ▸ h.2)
  subst ws
  svm_struct_congr
    [tag, status, front, u 8 (by decide), k 16 (by decide), k 48 (by decide), u 80 (by decide), u 88 (by decide),
     u 96 (by decide), u 104 (by decide), u 112 (by decide), u 128 (by decide), u 136 (by decide), u 144 (by decide),
     u 152 (by decide), u 160 (by decide), u 168 (by decide), v 176 (by decide), v 184 (by decide),
     v 192 (by decide), u 200 (by decide), v 208 (by decide), v 216 (by decide), v 224 (by decide),
     u 232 (by decide), v 240 (by decide), v 248 (by decide), u 256 (by decide), u 264 (by decide),
     u 272 (by decide), u 280 (by decide), v 288 (by decide), u 296 (by decide), u 304 (by decide),
     k 312 (by decide), u 344 (by decide), u 352 (by decide), v 360 (by decide), k 368 (by decide),
     v 400 (by decide), k 408 (by decide), v 440 (by decide), v 448 (by decide), v 456 (by decide)]

/-- The market after the call, if the position was short or flat. -/
theorem market_short {d : ByteArray} (size : d.size = 464) {w : Written} (side : (w.side == SIDE_LONG) = false)
    {st : UInt8}
    (word : w.word0 = setByte (byteArrayReadU64 d 0) 4 st) :
    Market.readBytes (put d (poolWords w (sideWords w)).words) =
      { withPool (Market.readBytes d) ⟨w.cash, w.insurance, w.owed, w.lent, w.lentEver, w.repaidEver⟩ with
        status := st, buffer := w.buffer, cumBadDebtPaid := w.bufferPaidEver, activeLegs := w.openPositions,
        oiShort := w.ownContracts, rawBasisShort := w.ownUnits, adlShort := w.ownCut, oiLong := w.otherContracts,
        adlLong := w.otherCut } := by
  obtain ⟨words, split⟩ : ∃ l, l = (poolWords w (sideWords w)).words := ⟨_, rfl⟩
  have ws : words = [(176, w.cash), (184, w.insurance), (192, w.owed), (360, w.lent),
      (440, w.lentEver), (448, w.repaidEver)] ++ (0, w.word0) :: [(400, w.buffer), (456, w.bufferPaidEver),
      (288, w.openPositions), (216, w.ownContracts), (232, w.ownUnits), (248, w.ownCut),
      (208, w.otherContracts), (240, w.otherCut)] := by
    rw [split]
    unfold sideWords
    rw [side]
    rfl
  rw [← split]
  have low (i : Nat) (lt : i < 8) : byteArrayRead (put d words) i = ((u64ToLeBytes w.word0)[i]?).getD 0 := by
    rw [ws]
    exact word0_byte (by omega) (clear_of (offs := [400, 456, 288, 216, 232, 248, 208, 240]) rfl (by decide)) lt
  rw [word, setByte_read] at low
  have offs : words.map (·.1.toNat) =
      shortPlaces := by
    rw [ws]
    rfl
  have tag := u32_same (low 0 (by decide)) (low 1 (by decide)) (low 2 (by decide)) (low 3 (by decide))
  have status := low 4 (by decide)
  have front := u16_same (low 6 (by decide)) (low 7 (by decide))
  have c (o m : Nat) (h : ∀ a ∈ shortPlaces, o + m ≤ a ∨ a + 8 ≤ o) :=
    clear_of offs h
  have u (o : Nat) (h : ∀ a ∈ shortPlaces, o + 8 ≤ a ∨ a + 8 ≤ o) :=
    u64_other (c o 8 h) d
  have k (o : Nat) (h : ∀ a ∈ shortPlaces, o + 32 ≤ a ∨ a + 8 ≤ o) :=
    key_other (c o 32 h) d
  have v (o : Nat) (h : (∀ a ∈ shortPlaces,
      a = o ∨ o + 8 ≤ a ∨ a + 8 ≤ o) ∧ o + 8 ≤ 464) := u64_put (apart_of offs h.1) (size ▸ h.2)
  subst ws
  svm_struct_congr
    [tag, status, front, u 8 (by decide), k 16 (by decide), k 48 (by decide), u 80 (by decide), u 88 (by decide),
     u 96 (by decide), u 104 (by decide), u 112 (by decide), u 128 (by decide), u 136 (by decide), u 144 (by decide),
     u 152 (by decide), u 160 (by decide), u 168 (by decide), v 176 (by decide), v 184 (by decide),
     v 192 (by decide), u 200 (by decide), v 208 (by decide), v 216 (by decide), u 224 (by decide),
     v 232 (by decide), v 240 (by decide), v 248 (by decide), u 256 (by decide), u 264 (by decide),
     u 272 (by decide), u 280 (by decide), v 288 (by decide), u 296 (by decide), u 304 (by decide),
     k 312 (by decide), u 344 (by decide), u 352 (by decide), v 360 (by decide), k 368 (by decide),
     v 400 (by decide), k 408 (by decide), v 440 (by decide), v 448 (by decide), v 456 (by decide)]

/-! ### The call -/

/-- The market `m` with the numbers of the position `q`, which is long or not; `status` and the two cuts are given. -/
def withSides (long : Bool) (m : Market) (q : Position) (status : UInt8) (own other : UInt64) : Market :=
  let m := { withPool m q.pool with
    status, buffer := q.rest.buffer, cumBadDebtPaid := q.rest.bufferPaidEver, activeLegs := q.rest.openPositions }
  if long then { m with oiLong := q.side.contracts, rawBasisLong := q.side.units, adlLong := own,
                        oiShort := q.rest.contracts, adlShort := other }
  else { m with oiShort := q.side.contracts, rawBasisShort := q.side.units, adlShort := own,
                oiLong := q.rest.contracts, adlLong := other }

/-- What the closing call leaves of the market `m`. `q0` is its position after its debt was paid as far as possible, and
    `q` the same position after it was closed, if it was broke. -/
def Left (long : Bool) (m : Market) (q0 q : Position) (m' : Market) : Prop :=
  if q0.debt = 0 then
    m' = withSides long m q m.status (if long then m.adlLong else m.adlShort) (if long then m.adlShort else m.adlLong)
  else ∃ own other, (cutIndex q.side.contracts q.side.units).eval = .ok own ∧
    (cutIndex q.rest.contracts q.rest.units).eval = .ok other ∧
    m' = withSides long m q (if q.terms.active then STATUS_ACTIVE else STATUS_WINDDOWN) own other

variable {entry : Ptr → SolanaM Unit} {op : UInt8}

/-- **What mode 0 computes and what the markets then hold.** The call reads one position for each passed market
    (`mine`). `closeAll` succeeds for them, and each market holds the numbers that it gives. `u` are the positions
    after all debts were paid as far as possible, before any was closed. -/
theorem close_markets (wf : closeBroken.WellFormed) (d : Attempt entry op 2)
    (ran : RanCalling (closeBroken.entry getClockSlot) d.c d.metas d.sg d.ix d.pid d.committed d.calls) (ok : d.ok) :
    ∃ free w s u r, (closeAll (portfolioRec d.c (d.key 1)).capital (mine d)).eval = .ok (free, r) ∧
      (settleAll ⟨(portfolioRec d.c (d.key 1)).capital, 0⟩ (mine d)).eval = .ok (w, s) ∧
      (∃ left, (payAll w.free s).eval = .ok (left, u)) ∧
      u.length = (d.passed Market.readBytes).length ∧ r.length = (d.passed Market.readBytes).length ∧
      ∀ (p : Nat) (lt : p < (d.passed Market.readBytes).length) (lu : p < u.length) (lr : p < r.length),
        let k := (d.passed Market.readBytes)[p].key
        (Portfolio.closeIfBroke u[p]).eval = .ok r[p] ∧
          Left ((placeAt (tableOf d) (recordOf (tableOf d) k)).side == SIDE_LONG) (marketRec d.c k) u[p] r[p]
            (marketRec d.after k) := by
  obtain ⟨s1, state, settled, free, spare, u, r, first, -, decided, before, second, -, lengths, length, each⟩ :=
    booked payOrClose_turn (fun h => by
      simp only [Scalar.eval_ok_bind, Scalar.eval_ok_pure] at h
      obtain ⟨_, -, rfl⟩ := h
      rfl) wf d ran ok
  simp only [Scalar.eval_ok_bind, Scalar.eval_ok_pure] at decided
  obtain ⟨_, broke, is⟩ := decided
  rw [← is] at before second
  have none : excess s1.a s1.b = 0 := Portfolio.eq_zero (by
    have := UInt64.lt_iff_toNat_lt.mp (Portfolio.require_ok broke)
    rw [Settle.excess_toNat]
    omega)
  refine ⟨spare, _, settled, u, r, Portfolio.closeWalk_iff.mp ?_, first, ?_, lengths, length, fun p lt lu lr => ?_⟩
  · simp only [Portfolio.closeWalk, Scalar.eval_ok_bind, Scalar.eval_ok_pure]
    exact ⟨_, first, _, broke, _, second, rfl⟩
  · obtain ⟨t, paid, -, same⟩ := (Portfolio.walk_iff first).mp before
    dsimp only at same
    rw [none, Portfolio.fillLocks_zero, Portfolio.each_pure] at same
    obtain rfl : t = u := Except.ok.inj same
    exact ⟨_, paid⟩
  · obtain ⟨v, ⟨-, last, _, _, written⟩, -, new⟩ := each p lt lu lr
    obtain ⟨facts, -⟩ := facts wf d ran
    have member := List.getElem_mem lt
    have size := (facts.market _ member).1.2.1
    refine ⟨last, ?_⟩
    generalize u[p] = q0 at *
    generalize (d.passed Market.readBytes)[p] = a at *
    obtain ⟨m, -, -, isAt⟩ := mem_passed member
    have data := congrArg (fun a : ChainAcct => Market.readBytes a.data) new
    have old : marketRec d.c a.key = Market.readBytes a.old.data := by rw [isAt]; rfl
    have now : marketRec d.after a.key = Market.readBytes a.new.data := by rw [isAt]; rfl
    have fits : a.old.data.size = 464 := by rw [isAt] at size ⊢; exact size
    rw [now, old]
    dsimp only at data
    rw [data, afterWrites_eq]
    obtain ⟨own, units, side⟩ := written.side
    obtain ⟨others, buffer, paidEver, legs⟩ := written.rest
    have word := written.status
    have cuts := written.cuts
    have pool := written.pool
    change v.word0 = if _ then setByte (byteArrayReadU64 a.old.data 0) 4 _ else byteArrayReadU64 a.old.data 0 at word
    unfold Left
    by_cases paid : q0.debt = 0
    · rw [ite_eq_left paid]
      simp only [paid, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte] at word cuts
      rw [← setByte_same] at word
      cases long : (placeAt (tableOf d) (recordOf (tableOf d) a.key)).side == SIDE_LONG
      · have o : v.ownCut = byteArrayReadU64 a.old.data 248 := cuts.1.trans (by
          change byteArrayReadU64 _ (240 + if (!_) = true then 8 else 0) = _
          rw [long]
          rfl)
        have o' : v.otherCut = byteArrayReadU64 a.old.data 240 := cuts.2.trans (by
          change byteArrayReadU64 _ (240 + if (!!_) = true then 8 else 0) = _
          rw [long]
          rfl)
        rw [market_short fits (by rw [side]; exact long) word]
        simp only [withSides, pool, own, units, others, buffer, paidEver, legs, o, o', Bool.false_eq_true, ↓reduceIte]
        rfl
      · have o : v.ownCut = byteArrayReadU64 a.old.data 240 := cuts.1.trans (by
          change byteArrayReadU64 _ (240 + if (!_) = true then 8 else 0) = _
          rw [long]
          rfl)
        have o' : v.otherCut = byteArrayReadU64 a.old.data 248 := cuts.2.trans (by
          change byteArrayReadU64 _ (240 + if (!!_) = true then 8 else 0) = _
          rw [long]
          rfl)
        rw [market_long fits (by rw [side]; exact long) word]
        simp only [withSides, pool, own, units, others, buffer, paidEver, legs, o, o', ↓reduceIte]
        rfl
    · rw [ite_eq_right paid]
      simp only [paid, ne_eq, not_false_eq_true, decide_true, ↓reduceIte] at word cuts
      refine ⟨_, _, cuts.1, cuts.2, ?_⟩
      cases long : (placeAt (tableOf d) (recordOf (tableOf d) a.key)).side == SIDE_LONG
      · rw [market_short fits (by rw [side]; exact long) word]
        simp only [withSides, pool, own, units, others, buffer, paidEver, legs, Bool.false_eq_true, ↓reduceIte]
      · rw [market_long fits (by rw [side]; exact long) word]
        simp only [withSides, pool, own, units, others, buffer, paidEver, legs, ↓reduceIte]

end Percolator.Core.Proofs.PortfolioMarkets
