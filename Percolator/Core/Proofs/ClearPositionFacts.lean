import LeanSVM.Verify.DslCreateRecordChain
import Percolator.Core.Audit.ClearPosition
import Percolator.Core.Proofs.ClearPositionRecords

/-! # ClearDeadLeg: what a call that succeeded did, in the words of `Audit/ClearPosition.lean` -/
namespace Percolator.Core.Proofs.ClearPosition
open LeanSVM LeanSVM.Verify LeanSVM.Verify.HandlerContract
open Percolator Percolator.Core Percolator.Core.Impl Percolator.Core.Impl.ClearPosition Percolator.Core.Proofs.Words
open Percolator.Core.Audit Percolator.Core.Audit.Positions
open Percolator.Core.Audit.ClearPosition

/-- The chain after a call that succeeded: a writable account is what the run left, any other is as before. -/
theorem ran_of_ok {c : Chain} {pid : Pubkey} {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray}
    (h : clearOk c pid ms sg ix = true) : ∃ c1, Ran handle c ms sg ix pid c1 ∧
      (∀ k, metaIsWritable ms k = true → (runClear c pid ms sg ix).accts k = (reapZeroLamportAccounts c1).accts k) ∧
      (∀ k, metaIsWritable ms k = false → (runClear c pid ms sg ix).accts k = c.accts k) ∧
      (runClear c pid ms sg ix).slot = c.slot := by
  unfold clearOk Contract.succeeded at h
  unfold runClear executeChainTxn
  cases e : handle ACC_MEM_LO (serializeTx c ms sg ix pid) with
  | err _ _ => simp [e] at h
  | ok u post =>
    simp only [e]
    refine ⟨commitIx c ms sg post, ⟨_, post, rfl, rfl, rfl, e, rfl⟩, fun k w => ?_, fun k w => ?_, rfl⟩
    · obtain ⟨j, hj, key, nodup, now⟩ := commitTx_writable_slot c ms sg post w
      obtain ⟨j', hj', key', nodup', now'⟩ := LeanSVM.Verify.DslCreateRecord.commitIx_writable_slot c ms sg post w
      obtain rfl : j = j' := Classical.byContradiction fun ne =>
        txAccSpecs_nonDup_key_ne c ms sg hj hj' ne nodup nodup' (key.trans key'.symm)
      refine now.trans ?_
      simp only [reapZeroLamportAccounts, now']
    · exact commitTx_not_writable_eq c ms sg post w

/-- The second byte of a word. -/
theorem second_byte (d : ByteArray) (o : Nat) :
    (byteArrayReadU64 d o >>> 8) &&& 0xFF = (byteArrayRead d (o + 1)).toUInt64 := by
  unfold byteArrayReadU64 byteArrayReadU32
  generalize byteArrayRead d o = b0
  generalize byteArrayRead d (o + 1) = b1
  generalize byteArrayRead d (o + 2) = b2
  generalize byteArrayRead d (o + 3) = b3
  generalize ((((byteArrayRead d (o + 4)).toUInt32 ||| (byteArrayRead d (o + 4 + 1)).toUInt32 <<< 8 |||
    (byteArrayRead d (o + 4 + 2)).toUInt32 <<< 16 ||| (byteArrayRead d (o + 4 + 3)).toUInt32 <<< 24).toUInt64)) = high
  apply UInt64.toBitVec_inj.mp
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  by_cases h : i < 8
  · have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals simp only [UInt64.toBitVec_and, UInt64.toBitVec_shiftRight, UInt64.toBitVec_or, UInt64.toBitVec_shiftLeft,
      UInt32.toBitVec_toUInt64, UInt32.toBitVec_or, UInt32.toBitVec_shiftLeft, UInt8.toBitVec_toUInt32,
      UInt8.toBitVec_toUInt64, BitVec.getLsbD_and, BitVec.getLsbD_setWidth]
    all_goals simp
  · have m : ((0xFF : UInt64).toBitVec).getLsbD i = false := by
      have all : ∀ j, j < 64 → ¬ j < 8 → ((0xFF : UInt64).toBitVec).getLsbD j = false := by decide
      exact all i hi h
    rw [UInt64.toBitVec_and, BitVec.getLsbD_and, m, Bool.and_false, UInt8.toBitVec_toUInt64, BitVec.getLsbD_setWidth,
      BitVec.getLsbD_of_ge _ _ (by omega), Bool.and_false]

/-- The position's own numbers and those of its surroundings, as the text names them. -/
def mineOf (l : Rec.Leg) (m : Rec.Market) (w : UInt64) : Mine :=
  ⟨w, l.rawBasis, l.lockedMm, l.cachedMm, l.cachedIm, m.status == STATUS_WINDDOWN⟩
def numbersOf (l : Rec.Leg) (m : Rec.Market) (h : Rec.Portfolio) : Numbers :=
  ⟨sideContracts l m, sideUnits l m, m.activeLegs, h.capital, h.totalLockedMm, h.totalMm, h.totalIm⟩
def sideOf (l : Rec.Leg) : UInt64 := if l.side = SIDE_LONG then 0 else 8

/-- No word touches the marker of the market. -/
theorem market_low (l : Rec.Leg) (n : Numbers) (index : UInt64) : Clear (marketWords (sideOf l) n index) 0 4 := by
  unfold sideOf
  split
  · exact clear_of (offs := [288, 240, 224, 208]) rfl (by decide)
  · exact clear_of (offs := [288, 248, 232, 216]) rfl (by decide)

/-- What a call that succeeded did, position `i` being the closed one. -/
structure Facts (r : Clear) (i : Nat) (l : Rec.Leg) (n' : Numbers) (index : UInt64) : Prop where
  small : i < 8
  here : positionIn (r.c.acctOrEmpty r.pfl.key).data i = l
  first : ∀ j < i, (positionIn (r.c.acctOrEmpty r.pfl.key).data j).active = 0 ∨
    (positionIn (r.c.acctOrEmpty r.pfl.key).data j).marketId ≠ r.m.marketId
  used : l.active ≠ 0
  number : l.marketId = r.m.marketId
  market : l.market = r.mkt.key
  open_ : l.side ≠ SIDE_FLAT
  settled : l.entryK = Positions.index r.m l.side
  status : r.m.status = STATUS_ACTIVE ∨ r.m.status = STATUS_WINDDOWN
  data : r.ix.size = 1
  apart : r.mkt.key ≠ r.pfl.key
  marketOwner : (r.c.acctOrEmpty r.mkt.key).owner = r.pid
  marketMarker : byteArrayReadU32 (r.c.acctOrEmpty r.mkt.key).data 0 = Rec.Market.marker
  marketSize : (r.c.acctOrEmpty r.mkt.key).data.size = 464
  portfolioSize : (r.c.acctOrEmpty r.pfl.key).data.size = 976
  closed : Closed (mineOf l r.m (byteArrayReadU64 (r.c.acctOrEmpty r.pfl.key).data (144 + i * 104)))
    (numbersOf l r.m r.h) n' index
  marketAfter : r.after.acctOrEmpty r.mkt.key = { r.c.acctOrEmpty r.mkt.key with
    data := put (r.c.acctOrEmpty r.mkt.key).data (marketWords (sideOf l) n' index) }
  portfolioAfter : ∃ p : Place, p.leg.toNat = 144 + i * 104 ∧ p.empty = (l.posPnl == 0) ∧
    r.after.acctOrEmpty r.pfl.key = { r.c.acctOrEmpty r.pfl.key with
      data := put (r.c.acctOrEmpty r.pfl.key).data
        (portfolioWords p (byteArrayReadU64 (r.c.acctOrEmpty r.pfl.key).data (144 + i * 104)) n') }
  others : ∀ k ∉ [r.mkt.key, r.pfl.key], r.after.accts k = r.c.accts k
  slot : r.after.slot = r.c.slot

theorem shift_eq {w : UInt64} {b : UInt8} (h : (w >>> 8) &&& 0xFF = b.toUInt64) :
    shift w = if b = SIDE_LONG then 0 else 8 := by
  unfold shift
  rw [h]
  simp only [UInt8.toUInt64_inj]

theorem acctOrEmpty_of {c : Chain} {k : Pubkey} {a : ChainAcct} (h : c.accts k = some a) : c.acctOrEmpty k = a := by
  simp only [Chain.acctOrEmpty, h]

/-- A number of the position's side, read at the place that the handler computes. -/
theorem side_word {d : ByteArray} {o : UInt64} {s : UInt8} (long short : UInt64)
    (e0 : byteArrayReadU64 d (o + 0).toNat = long) (e8 : byteArrayReadU64 d (o + 8).toNat = short) :
    byteArrayReadU64 d (o + if s = SIDE_LONG then 0 else 8).toNat = if s = SIDE_LONG then long else short := by
  split
  · exact e0
  · exact e8

/-- The numbers that the handler read, in the words of the text. -/
theorem read_value {x : Query.Inputs (Fin 2)} {i : UInt64} {v : Place × Mine × Numbers} (r : Read x i v) :
    let m := Rec.Market.readBytes (x.acct 0).data
    let l := positionIn (x.acct 1).data i.toNat
    let w := byteArrayReadU64 (x.acct 1).data (144 + i.toNat * 104)
    v.1 = ⟨Rec.Portfolio.size + i * Rec.Leg.size, sideOf l, l.posPnl == 0⟩ ∧ v.2.1 = mineOf l m w ∧
      v.2.2 = numbersOf l m (Rec.Portfolio.readBytes (x.acct 1).data) := by
  have hi := below r.first
  have off (o : UInt64) (h : o.toNat ≤ 104) := legOff (i := i) hi h
  have off0 : (Rec.Portfolio.size + i * Rec.Leg.size).toNat = 144 + i.toNat * 104 := by
    have := off 0 (by decide)
    rwa [UInt64.add_zero, show (0 : UInt64).toNat = 0 from rfl, Nat.add_zero] at this
  have rv := r.value
  have w0 : v.2.1.word0 = byteArrayReadU64 (x.acct 1).data (144 + i.toNat * 104) := by rw [rv, off0]
  rw [w0, shift_eq (second_byte _ _), off0] at rv
  simp only [off Rec.Leg.posPnlOff (by decide), off Rec.Leg.rawBasisOff (by decide), off Rec.Leg.lockedMmOff
    (by decide),
    off Rec.Leg.cachedMmOff (by decide), off Rec.Leg.cachedImOff (by decide)] at rv
  dsimp only
  rw [positionIn_eq, rv]
  refine ⟨rfl, rfl, ?_⟩
  unfold numbersOf sideContracts sideUnits
  simp only [beq_iff_eq]
  generalize (x.acct 0).data = d
  svm_struct_congr
    [side_word (o := Rec.Market.oiLongOff) (Rec.Market.readBytes d).oiLong (Rec.Market.readBytes d).oiShort rfl rfl,
      side_word (o := Rec.Market.rawBasisLongOff) (Rec.Market.readBytes d).rawBasisLong (Rec.Market.readBytes
        d).rawBasisShort rfl
        rfl, rfl, rfl, rfl, rfl, rfl]

/-- The first place found: no earlier one is in use with the same number. -/
theorem before_first {d : ByteArray} {mid i : UInt64} (h : [0, 1, 2, 3, 4, 5, 6, 7].find? (hit d mid) = some i) :
    hit d mid i = true ∧ ∀ j < i.toNat, hit d mid (UInt64.ofNat j) = false := by
  obtain ⟨yes, k, hk, at_, no⟩ := List.find?_eq_some_iff_getElem.mp h
  have all : ∀ j, (hj : j < 8) → [(0 : UInt64), 1, 2, 3, 4, 5, 6, 7][j] = UInt64.ofNat j := by decide
  have hk : k < 8 := hk
  have ik : i.toNat = k := by
    rw [← at_, all k hk, UInt64.toNat_ofNat_of_lt' (Nat.lt_trans hk (by decide))]
  refine ⟨yes, fun j hj => ?_⟩
  have := no j (by omega)
  rw [all j (by omega)] at this
  simpa using this

theorem hit_eq {d : ByteArray} {mid i : UInt64} (hi : i.toNat < 8) :
    hit d mid i = true ↔ (positionIn d i.toNat).active ≠ 0 ∧ (positionIn d i.toNat).marketId = mid := by
  unfold hit
  rw [legOff hi (by decide), legOff hi (by decide), positionIn_eq, Bool.and_eq_true, bne_iff_ne, beq_iff_eq]
  rfl

theorem facts (r : Clear) : ∃ i l n' index, Facts r i l n' index := by
  obtain ⟨c1, ran, writable, others, slot⟩ := ran_of_ok r.ok
  obtain ⟨mkt, pfl, x, i, v, new, ms, k0, k1, saw, sat0, sat1, read, compute, apart, wrote⟩ := did r.bounds ran
  obtain ⟨rfl, rfl⟩ : r.mkt = mkt ∧ r.pfl = pfl := by simpa using ms
  obtain ⟨a, geta, isa, owna, lama⟩ := saw.account sat0 rfl
  obtain ⟨b, getb, isb, ownb, lamb⟩ := saw.account sat1 rfl
  rw [k0] at geta
  rw [k1] at getb
  have ea := acctOrEmpty_of geta
  have eb := acctOrEmpty_of getb
  have hi := below read.first
  have off (o : UInt64) (h : o.toNat ≤ 104) := legOff (i := i) hi h
  have off0 : (Rec.Portfolio.size + i * Rec.Leg.size).toNat = 144 + i.toNat * 104 := by
    have := off 0 (by decide)
    rwa [UInt64.add_zero, show (0 : UInt64).toNat = 0 from rfl, Nat.add_zero] at this
  have wa : metaIsWritable [r.mkt, r.pfl] r.mkt.key = true := by
    have := saw.writable 0
    rw [k0] at this
    exact this ▸ sat0.writable rfl
  have wb : metaIsWritable [r.mkt, r.pfl] r.pfl.key = true := by
    have := saw.writable 1
    rw [k1] at this
    exact this ▸ sat1.writable rfl
  have size {n : Nat} {s : UInt64} (h : n < 2 ^ 64) (e : UInt64.ofNat n = s) : n = s.toNat := by
    rw [← e, UInt64.toNat_ofNat_of_lt' h]
  have ba := r.bounds.2.1 r.mkt List.mem_cons_self
  have bb := r.bounds.2.1 r.pfl (List.mem_cons_of_mem _ List.mem_cons_self)
  have bix := r.bounds.2.2
  have r0 := read.size0
  have r1 := read.size1
  have rx := read.ix
  have rs := read.status
  have rf := read.first
  have rm := read.market
  have ro := read.open_
  have re := read.settled
  have rv := read.value
  rw [isa] at r0 rs rf re rv
  rw [isb] at r1 rf rm re rv
  rw [saw.data] at rx
  rw [ea] at ba
  rw [eb] at bb
  have sa : a.data.size = 464 := size (by omega) r0
  have sb : b.data.size = 976 := size (by omega) r1
  have w0 : v.2.1.word0 = byteArrayReadU64 b.data (144 + i.toNat * 104) := by
    rw [rv, off0]
  rw [w0] at ro re rv
  have side := second_byte b.data (144 + i.toNat * 104)
  have hs := shift_eq side
  rw [side] at ro
  rw [hs, off _ (by decide)] at re
  rw [hs, off0] at rv
  simp only [off Rec.Leg.posPnlOff (by decide), off Rec.Leg.rawBasisOff (by decide), off Rec.Leg.lockedMmOff
    (by decide),
    off Rec.Leg.cachedMmOff (by decide), off Rec.Leg.cachedImOff (by decide)] at rv
  rw [off _ (by decide), k0] at rm
  obtain ⟨yes, no⟩ := before_first rf
  obtain ⟨active, number⟩ := (hit_eq hi).mp yes
  have here := positionIn_eq b.data i.toNat
  have slotEq : c1.slot = r.c.slot := wrote.slot
  refine ⟨i.toNat, positionIn b.data i.toNat, new.1, new.2, ?_⟩
  have m : marketAt r.c r.mkt.key = Rec.Market.readBytes a.data := by rw [marketAt, ea]
  have h : portfolioAt r.c r.pfl.key = Rec.Portfolio.readBytes b.data := by rw [portfolioAt, eb]
  constructor
  case small => exact hi
  case here => rw [eb]
  case first =>
    intro j hj
    rw [eb]
    have nj := no j hj
    have ej : (UInt64.ofNat j).toNat = j := UInt64.toNat_ofNat_of_lt' (Nat.lt_trans (Nat.lt_trans hj hi) (by decide))
    have := mt (hit_eq (d := b.data) (mid := (marketAt r.c r.mkt.key).marketId) (by rw [ej]; omega)).mpr
      (by rw [m]; exact Bool.eq_false_iff.mp nj)
    rw [ej] at this
    by_cases z : (positionIn b.data j).active = 0
    · exact .inl z
    · exact .inr fun e => this ⟨z, e⟩
  case used => exact active
  case number =>
    change _ = (marketAt r.c r.mkt.key).marketId
    rw [m]
    exact number
  case market =>
    rw [here]
    exact rm
  case open_ =>
    rw [here]
    exact fun e => ro (congrArg UInt8.toUInt64 e)
  case settled =>
    rw [here]
    refine re.trans ((side_word _ _ rfl rfl).trans ?_)
    change _ = Positions.index (marketAt r.c r.mkt.key) _
    rw [m]
    rfl
  case status =>
    change (marketAt r.c r.mkt.key).status = _ ∨ (marketAt r.c r.mkt.key).status = _
    rw [m]
    exact rs
  case data => exact size (by omega) rx
  case apart => exact apart
  case marketOwner => rw [ea, owna]
  case marketMarker =>
    have tag : byteArrayReadU32 _ (0 : UInt64).toNat = Rec.Market.marker := sat0.tag _ _ rfl
    rw [ea]
    rwa [isa] at tag
  case marketSize => rw [ea, sa]
  case portfolioSize => rw [eb, sb]
  case closed =>
    have c := closeOne_ok (p := v.1) (x := v.2.1) (n := v.2.2) (n' := new.1) (index := new.2) compute
    obtain ⟨-, ex, en⟩ := read_value read
    rw [isa, isb] at ex en
    rw [← m] at ex en
    rw [← h] at en
    rw [ex, en] at c
    rw [eb]
    exact c
  case marketAfter =>
    have now := wrote.written _ List.mem_cons_self a geta
    have now := (writable _ wa).trans (reapZeroLamportAccounts_accts_some.mpr ⟨now, lama⟩)
    have es : v.1.side = sideOf (positionIn b.data i.toNat) := by
      rw [rv, here]
      rfl
    rw [ea, show r.after.acctOrEmpty r.mkt.key = _ from acctOrEmpty_of now, afterWrites_eq, es]
  case portfolioAfter =>
    have now := wrote.written _ (List.mem_cons_of_mem _ List.mem_cons_self) b getb
    have now := (writable _ wb).trans (reapZeroLamportAccounts_accts_some.mpr ⟨now, lamb⟩)
    refine ⟨v.1, ?_, ?_, ?_⟩
    · rw [rv]
      exact off0
    · rw [rv, here]
      rfl
    · rw [eb, show r.after.acctOrEmpty r.pfl.key = _ from acctOrEmpty_of now, afterWrites_eq, w0]
  case others =>
    intro k out
    refine others k ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at out
    simp [metaIsWritable, Ne.symm out.1, Ne.symm out.2]
  case slot => exact slot

end Percolator.Core.Proofs.ClearPosition
