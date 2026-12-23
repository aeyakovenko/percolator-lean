import LeanSVM.Verify.DslCreateRecordChain
import Percolator.Core.Audit.ClearPosition
import Percolator.Core.Proofs.ClearPosition
import Percolator.Core.Proofs.Words

/-! # ClearDeadLeg: what a call that succeeded did, in the words of `Audit/ClearPosition.lean` -/
namespace Percolator.Core.Proofs.ClearPosition
open LeanSVM LeanSVM.Verify LeanSVM.Verify.HandlerContract
open Percolator Percolator.Core Percolator.Core.Impl Percolator.Core.Impl.ClearPosition Percolator.Core.Proofs.Words
open Percolator.Core.Audit Percolator.Core.Audit.Positions
open Percolator.Core.Audit.ClearPosition
open Percolator.Core.Impl.Claim (placeAt)

/-- The chain after a call that succeeded: a writable account is what the run left, any other is as before. -/
theorem ran_of_ok {c : Chain} {pid : Pubkey} {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray}
    (h : clearOk c pid ms sg ix = true) : ∃ c1 calls, RanCalling clearEntry c ms sg ix pid c1 calls ∧
      (∀ k, metaIsWritable ms k = true → (runClear c pid ms sg ix).accts k = (reapZeroLamportAccounts c1).accts k) ∧
      (∀ k, metaIsWritable ms k = false → (runClear c pid ms sg ix).accts k = c.accts k) ∧
      (runClear c pid ms sg ix).slot = c.slot := by
  unfold clearOk Contract.succeeded at h
  unfold runClear executeChainTxn
  cases e : clearEntry ACC_MEM_LO (serializeTx c ms sg ix pid) with
  | err _ _ => simp [e] at h
  | ok u post =>
    simp only [e]
    refine ⟨commitIx c ms sg post, post.cpiCalls, ⟨_, post, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      defaultCpiHandler_satisfies_cpiPolicyNested _, unlinked_nil, e, rfl, rfl⟩, fun k w => ?_, fun k w => ?_, rfl⟩
    · obtain ⟨j, hj, key, nodup, now⟩ := commitTx_writable_slot c ms sg post w
      obtain ⟨j', hj', key', nodup', now'⟩ := LeanSVM.Verify.DslCreateRecord.commitIx_writable_slot c ms sg post w
      obtain rfl : j = j' := Classical.byContradiction fun ne =>
        txAccSpecs_nonDup_key_ne c ms sg hj hj' ne nodup nodup' (key.trans key'.symm)
      refine now.trans ?_
      simp only [reapZeroLamportAccounts, now']
    · exact commitTx_not_writable_eq c ms sg post w

/-- The position's own numbers and those of its surroundings, as the text names them. -/
def mineOf (l : Leg) (m : Market) (w : UInt64) : Mine :=
  ⟨w, l.rawBasis, l.lockedMm, l.cachedMm, l.cachedIm, m.status == STATUS_WINDDOWN⟩
def numbersOf (l : Leg) (m : Market) (h : PortfolioHeader) : Numbers :=
  ⟨legOi l m, legRaw l m, m.activeLegs, h.capital, h.totalLockedMm, h.totalMm, h.totalIm⟩

/-- Clearing byte 1 of the first word of a position leaves its other bytes, and makes the side flat. -/
theorem flat_word (d : ByteArray) (o : UInt64) (small : o.toNat < 144 + 8 * 104) :
    let w := byteArrayReadU64 d o.toNat &&& ~~~((0xFF : UInt64) <<< 8)
    w.toUInt8 = byteArrayRead d o.toNat ∧ (w >>> 8).toUInt8 = 0 ∧ (w >>> 16).toUInt8 = byteArrayRead d (o + 2).toNat ∧
    (w >>> 24).toUInt8 = byteArrayRead d (o + 3).toNat ∧ (w >>> 32).toUInt32 = byteArrayReadU32 d (o + 4).toNat := by
  have nat (k : UInt64) (h : k.toNat < 8) : (o + k).toNat = o.toNat + k.toNat := by
    rw [UInt64.toNat_add]
    exact Nat.mod_eq_of_lt (by omega)
  dsimp only
  rw [nat 2 (by decide), nat 3 (by decide), nat 4 (by decide)]
  unfold byteArrayReadU64 byteArrayReadU32
  change _ ∧ _ ∧ (_ = byteArrayRead d (o.toNat + 2)) ∧ (_ = byteArrayRead d (o.toNat + 3)) ∧ _
  generalize o.toNat = n
  change _
  generalize byteArrayRead d n = b0
  generalize byteArrayRead d (n + 1) = b1
  generalize byteArrayRead d (n + 2) = b2
  generalize byteArrayRead d (n + 3) = b3
  generalize e4 : byteArrayRead d (n + 4) = b4
  generalize e5 : byteArrayRead d (n + 4 + 1) = b5
  generalize e6 : byteArrayRead d (n + 4 + 2) = b6
  generalize e7 : byteArrayRead d (n + 4 + 3) = b7
  have mask : ~~~((0xFF : UInt64) <<< 8) = 0xFFFFFFFFFFFF00FF := by decide
  rw [mask]
  have low : ∀ j, j < 64 → ((0xFFFFFFFFFFFF00FF : UInt64).toBitVec).getLsbD j = decide (j < 8 ∨ 16 ≤ j) := by decide
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  all_goals
    first
      | apply UInt8.toBitVec_inj.mp
      | apply UInt32.toBitVec_inj.mp
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [UInt64.toBitVec_toUInt8, UInt64.toBitVec_toUInt32, UInt64.toBitVec_and, UInt64.toBitVec_shiftRight,
      UInt64.toBitVec_or, UInt64.toBitVec_shiftLeft, UInt32.toBitVec_toUInt64, UInt32.toBitVec_or,
      UInt32.toBitVec_shiftLeft, UInt8.toBitVec_toUInt32]
    have cases32 : i < 32 := by omega
    have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨
      i = 13 ∨ i = 14 ∨ i = 15 ∨ i = 16 ∨ i = 17 ∨ i = 18 ∨ i = 19 ∨ i = 20 ∨ i = 21 ∨ i = 22 ∨ i = 23 ∨ i = 24 ∨ i =
      25 ∨ i = 26 ∨ i = 27 ∨ i = 28 ∨ i = 29 ∨ i = 30 ∨ i = 31 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first
      | omega
      | (simp; done)
      | (simp [low]; done)
      | (simp [e4, e5, e6, e7]; done)

/-- The position with nothing but its unpaid gain. -/
abbrev flatOf (l : Leg) : Leg :=
  { l with side := SIDE_FLAT, rawBasis := 0, lockedMm := 0, cachedMm := 0, cachedIm := 0 }

/-- What a call that succeeded did, position `i` being the closed one. -/
structure Facts (r : Clear) (i : Nat) (l : Leg) (n' : Numbers) (index : UInt64) : Prop where
  small : i < 8
  here : legAt (r.c.acctOrEmpty r.pfl.key).data i = l
  first : ∀ j < i, (legAt (r.c.acctOrEmpty r.pfl.key).data j).active = 0 ∨
    (legAt (r.c.acctOrEmpty r.pfl.key).data j).marketId ≠ r.m.marketId
  used : l.active ≠ 0
  number : l.marketId = r.m.marketId
  market : l.market = r.mkt.key
  open_ : l.side ≠ SIDE_FLAT
  settled : l.entryK = Positions.index r.m l.side
  status : r.m.status = STATUS_ACTIVE ∨ r.m.status = STATUS_WINDDOWN
  data : r.ix.size = 1
  apart : r.mkt.key ≠ r.pfl.key
  marketOwner : (r.c.acctOrEmpty r.mkt.key).owner = r.pid
  marketMagic : r.m.magic = MAGIC_MARKET
  marketSize : (r.c.acctOrEmpty r.mkt.key).data.size = 464
  portfolioSize : (r.c.acctOrEmpty r.pfl.key).data.size = 976
  closed : Closed (mineOf l r.m (byteArrayReadU64 (r.c.acctOrEmpty r.pfl.key).data (144 + i * 104)))
    (numbersOf l r.m r.h) n' index
  /-- Only the data of the two accounts changes, not their lengths. -/
  marketData : ∃ data, data.size = 464 ∧
    r.after.acctOrEmpty r.mkt.key = { r.c.acctOrEmpty r.mkt.key with data := data }
  portfolioData : ∃ data, data.size = 976 ∧
    r.after.acctOrEmpty r.pfl.key = { r.c.acctOrEmpty r.pfl.key with data := data }
  newMarket : r.m' = if l.side = SIDE_LONG
    then { r.m with oiLong := n'.contracts, rawBasisLong := n'.units, adlLong := index, activeLegs := n'.openPositions }
    else { r.m with oiShort := n'.contracts, rawBasisShort := n'.units, adlShort := index,
                    activeLegs := n'.openPositions }
  newHeader : r.h' = { r.h with capital := n'.free, totalLockedMm := n'.locked, totalMm := n'.mm, totalIm := n'.im }
  places : (∀ j, j < 8 → j ≠ i →
      legAt (r.after.acctOrEmpty r.pfl.key).data j = legAt (r.c.acctOrEmpty r.pfl.key).data j) ∧
    (l.posPnl ≠ 0 → legAt (r.after.acctOrEmpty r.pfl.key).data i = flatOf l) ∧
    (l.posPnl = 0 → legAt (r.after.acctOrEmpty r.pfl.key).data i = noPosition)
  others : ∀ k ∉ [r.mkt.key, r.pfl.key], r.after.accts k = r.c.accts k
  slot : r.after.slot = r.c.slot

/-- The text's position at place `i` is the record at the same bytes. -/
theorem legAt_record (d : ByteArray) {i : UInt64} (hi : i.toNat < 8) :
    legAt d i.toNat = Rec.Leg.toLayout (Rec.Leg.readBytesAt d (placeAt i)) := by
  have off (o : UInt64) (h : o.toNat ≤ 104) := place_toNat (o := o) hi h
  rw [legAt_eq]
  unfold Rec.Leg.readBytesAt legFrom
  simp only [off 1 (by decide), off 2 (by decide), off 3 (by decide), off 4 (by decide), off 8 (by decide),
    off 16 (by decide), off 48 (by decide), off 56 (by decide), off 64 (by decide), off 72 (by decide),
    off 80 (by decide), off 88 (by decide), off 96 (by decide), place_nat hi]
  rfl

theorem legAt_record' (d : ByteArray) {j : Nat} (hj : j < 8) :
    legAt d j = Rec.Leg.toLayout (Rec.Leg.readBytesAt d (placeAt (UInt64.ofNat j))) := by
  have nat : (UInt64.ofNat j).toNat = j := UInt64.toNat_ofNat_of_lt' (Nat.lt_trans hj (by decide))
  have := legAt_record d (i := UInt64.ofNat j) (by rw [nat]; exact hj)
  rwa [nat] at this

theorem acctOrEmpty_of {c : Chain} {k : Pubkey} {a : ChainAcct} (h : c.accts k = some a) : c.acctOrEmpty k = a := by
  simp only [Chain.acctOrEmpty, h]

private theorem among {d : ByteArray} {mid j : UInt64} (h : [0, 1, 2, 3, 4, 5, 6, 7].find? (hit d mid) = some j) :
    hit d mid j = true ∧ ∀ k : Nat, k < j.toNat → hit d mid (UInt64.ofNat k) = false := by
  refine ⟨List.find?_some h, fun k hk => ?_⟩
  have small := among_eight h
  have hj : j = UInt64.ofNat j.toNat := UInt64.ofNat_toNat.symm
  obtain ⟨_, as, bs, split, before⟩ := List.find?_eq_some_iff_append.mp h
  have at_ : ∀ k < j.toNat, UInt64.ofNat k ∈ as := by
    have shape : [0, 1, 2, 3, 4, 5, 6, 7] = (List.range 8).map UInt64.ofNat := rfl
    have length : as.length = j.toNat := by
      have l : as.length < 8 := by
        have := congrArg List.length split
        simp only [List.length_cons, List.length_nil, List.length_append] at this
        omega
      have := congrArg (fun xs => xs[as.length]?) split
      rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self, List.getElem?_cons_zero, shape,
        List.getElem?_map, List.getElem?_range l] at this
      have := Option.some.inj this
      rw [← this, UInt64.toNat_ofNat_of_lt' (Nat.lt_trans l (by decide))]
    intro k hk
    have := congrArg (fun xs => xs.take as.length) split
    rw [List.take_left, shape, ← List.map_take, List.take_range] at this
    rw [← this]
    exact List.mem_map.mpr ⟨k, List.mem_range.mpr (by omega), rfl⟩
  have := before _ (at_ k hk)
  simpa using this

/-- What Op 13 reads, with the names of the text. -/
theorem seen_eq {x : Query.Inputs (Fin Impl.ClearPosition.Clear.count)} {c : Chain} {k0 k1 : Pubkey} {j : UInt64}
    (a0 : x.acct Impl.ClearPosition.Clear.mkt = c.acctOrEmpty k0)
    (a1 : x.acct Impl.ClearPosition.Clear.pfl = c.acctOrEmpty k1) (hj : j.toNat < 8) :
    mineSeen (seenOf x j) = mineOf (legAt (c.acctOrEmpty k1).data j.toNat) (marketRec c k0)
        (byteArrayReadU64 (c.acctOrEmpty k1).data (144 + j.toNat * 104)) ∧
      numbersSeen (seenOf x j) = numbersOf (legAt (c.acctOrEmpty k1).data j.toNat) (marketRec c k0)
        (portfolioRec c k1) := by
  rw [legAt_record _ hj, marketRec, portfolioRec, Rec.Market.layout_readBytes, Rec.Portfolio.layout_readBytes]
  unfold mineSeen numbersSeen mineOf numbersOf seenOf legOi legRaw
  rw [a0, a1, place_nat hj]
  refine ⟨rfl, ?_⟩
  simp only [beq_iff_eq]
  rfl

theorem facts (r : Clear) : ∃ i l n' index, Facts r i l n' index := by
  obtain ⟨c1, calls, ran, writable, others, slotEq⟩ := ran_of_ok r.ok
  obtain ⟨mkt, pfl, x, j, new, ms, k0, k1, saw, sat, read, compute, apart, wrote⟩ := did r.bounds ran
  obtain ⟨rfl, rfl⟩ : r.mkt = mkt ∧ r.pfl = pfl := by simpa using ms
  have sat0 := sat (Clear.mkt, Rec.Market.account { writable := true }) (List.Mem.head _)
  have sat1 := sat (Clear.pfl, Rec.Portfolio.accountOf Impl.NewPortfolio.accountSize { writable := true })
    (List.Mem.tail _ (List.Mem.head _))
  obtain ⟨a, geta, isa, owna, lama⟩ := saw.account sat0 rfl
  obtain ⟨b, getb, isb, ownb, lamb⟩ := saw.account sat1 rfl
  rw [k0] at geta
  rw [k1] at getb
  have ea := acctOrEmpty_of geta
  have eb := acctOrEmpty_of getb
  have wa : metaIsWritable [r.mkt, r.pfl] r.mkt.key = true := by
    have := saw.writable Clear.mkt
    rw [k0] at this
    exact this ▸ sat0.writable rfl
  have wb : metaIsWritable [r.mkt, r.pfl] r.pfl.key = true := by
    have := saw.writable Clear.pfl
    rw [k1] at this
    exact this ▸ sat1.writable rfl
  have size {n : Nat} {s : UInt64} (h : n < 2 ^ 64) (e : UInt64.ofNat n = s) : n = s.toNat := by
    rw [← e, UInt64.toNat_ofNat_of_lt' h]
  have ba := r.bounds.2.1 r.mkt List.mem_cons_self
  have bb := r.bounds.2.1 r.pfl (List.mem_cons_of_mem _ List.mem_cons_self)
  have bix := r.bounds.2.2
  rw [ea] at ba
  rw [eb] at bb
  have sa : a.data.size = 464 := by
    have e : UInt64.ofNat (x.acct Clear.mkt).data.size = 464 := sat0.exactSize 464 rfl
    rw [isa] at e
    exact size (by omega) e
  have sb : b.data.size = 976 := by
    have e : UInt64.ofNat (x.acct Clear.pfl).data.size = 976 := sat1.exactSize 976 rfl
    rw [isb] at e
    exact size (by omega) e
  have marker : byteArrayReadU32 a.data 0 = Rec.Market.marker := by
    have := sat0.tag _ _ rfl
    rwa [isa] at this
  have rx := read.ix
  have rs := read.status
  have rf := read.first
  have rm := read.market
  have ro := read.open_
  rw [isa] at rs rf
  rw [isb] at rf rm ro
  rw [saw.data] at rx
  have hj := among_eight rf
  have pj := place_nat hj
  obtain ⟨found, before⟩ := among rf
  obtain ⟨settled, closed, other⟩ := closeOne_ok compute
  have m : marketRec r.c r.mkt.key = Rec.Market.toLayout Rec.Market.marker (Rec.Market.readBytes a.data) := by
    rw [marketRec, ea, Rec.Market.layout_readBytes, marker]
  have h : portfolioRec r.c r.pfl.key =
      Rec.Portfolio.toLayout (byteArrayReadU32 b.data 0) (Rec.Portfolio.readBytes b.data) := by
    rw [portfolioRec, eb, Rec.Portfolio.layout_readBytes]
  have here := legAt_record b.data hj
  have seenClosed : mineSeen (seenOf x j) = mineOf (legAt b.data j.toNat) r.m
        (byteArrayReadU64 b.data (144 + j.toNat * 104)) ∧
      numbersSeen (seenOf x j) = numbersOf (legAt b.data j.toNat) r.m r.h := by
    have := seen_eq (c := r.c) (k0 := r.mkt.key) (k1 := r.pfl.key) (j := j) (isa.trans ea.symm) (isb.trans eb.symm) hj
    rwa [eb] at this
  -- the words written
  have mine : (seenOf x j).side = (Rec.Leg.readBytesAt b.data (placeAt j)).side := by
    change (Rec.Leg.readBytesAt (x.acct Clear.pfl).data (placeAt j)).side = _
    rw [isb]
  have afterMkt : r.after.acctOrEmpty r.mkt.key =
      { a with data := DslLifecycle.applyWordsBytes a.data (marketPuts new).words } := by
    refine acctOrEmpty_of ((writable _ wa).trans (reapZeroLamportAccounts_accts_some.mpr ⟨?_, lama⟩))
    have := wrote.written _ List.mem_cons_self (by simp) a geta
    rwa [TypedRecord.afterWrites_eq] at this
  have afterPfl : r.after.acctOrEmpty r.pfl.key =
      { b with data := DslLifecycle.applyWordsBytes b.data (portfolioPuts (seenOf x j) new).words } := by
    refine acctOrEmpty_of ((writable _ wb).trans (reapZeroLamportAccounts_accts_some.mpr ⟨?_, lamb⟩))
    have := wrote.written _ (List.mem_cons_of_mem _ List.mem_cons_self) (by simp) b getb
    rwa [TypedRecord.afterWrites_eq] at this
  -- the portfolio: the header's words, then the words of the place
  have word : (seenOf x j).word0 = byteArrayReadU64 b.data (placeAt j).toNat := by
    change byteArrayReadU64 (x.acct Clear.pfl).data _ = _
    rw [isb]
  have gain : (seenOf x j).gain = (Rec.Leg.readBytesAt b.data (placeAt j)).posPnl := by
    change (Rec.Leg.readBytesAt (x.acct Clear.pfl).data (placeAt j)).posPnl = _
    rw [isb]
  have low : 144 ≤ (placeAt j).toNat := by omega
  have high : (placeAt j).toNat + 104 ≤ 976 := by omega
  have room : (placeAt j).toNat + 104 < 2 ^ 64 := by omega
  let header := (Rec.Portfolio.set [.capital new.capital, .totalLockedMm new.totalLocked, .totalMm new.totalMm,
    .totalIm new.totalIm]).words
  let place := (placeAfter (seenOf x j) .nil).words
  have words : (portfolioPuts (seenOf x j) new).words = header ++ place := rfl
  let mid := DslLifecycle.applyWordsBytes b.data header
  have midSize : mid.size = 976 := by rw [DslLifecycle.applyWordsBytes_size, sb]
  have newData : DslLifecycle.applyWordsBytes b.data (portfolioPuts (seenOf x j) new).words =
      DslLifecycle.applyWordsBytes mid place := by
    rw [words, DslLifecycle.applyWordsBytes_append]
  have placeWords : place = if ((seenOf x j).gain == 0) = true then (Rec.Leg.initAt (placeAt j) default).words
      else (Rec.Leg.setAt (placeAt j) [.raw0 ((seenOf x j).word0 &&& ~~~((0xFF : UInt64) <<< 8)), .rawBasis 0,
        .lockedMm 0, .cachedMm 0, .cachedIm 0]).words := rfl
  have miss : ∀ o n : Nat, o + n ≤ (placeAt j).toNat ∨ (placeAt j).toNat + 104 ≤ o → TypedRecord.Miss place o n := by
    intro o n out
    rw [placeWords]
    split
    · exact Rec.Leg.setAt_miss (placeAt j) _ o n room out
    · exact Rec.Leg.setAt_miss (placeAt j) _ o n room out
  have headerMiss : ∀ o n : Nat, 144 ≤ o → TypedRecord.Miss header o n := fun o n h =>
    Rec.Portfolio.set_miss _ o n h
  have midLeg : ∀ k : UInt64, k.toNat < 8 → Rec.Leg.readBytesAt mid (placeAt k) =
      Rec.Leg.readBytesAt b.data (placeAt k) := fun k hk => by
    have := place_nat hk
    exact Rec.Leg.readBytesAt_outside _ _ _ (by omega) (headerMiss _ _ (by omega))
  have headerAfter : Rec.Portfolio.readBytes (DslLifecycle.applyWordsBytes mid place) =
      List.foldl (fun (r : Rec.Portfolio) (q : Rec.Portfolio.Put) => q.apply r) (Rec.Portfolio.readBytes b.data)
        [.capital new.capital, .totalLockedMm new.totalLocked, .totalMm new.totalMm, .totalIm new.totalIm] := by
    refine (Rec.Portfolio.readBytesAt_outside _ 0 _ (by decide) (miss 0 144 (.inl (by omega)))).trans ?_
    exact Rec.Portfolio.readBytes_set b.data _ (by omega)
  have markerAfter : byteArrayReadU32 (DslLifecycle.applyWordsBytes mid place) 0 = byteArrayReadU32 b.data 0 := by
    have marked : byteArrayReadU32 b.data 0 = Rec.Portfolio.marker := by
      have := sat1.tag _ _ rfl
      rwa [isb] at this
    rw [TypedRecord.read32_miss _ _ _ (miss 0 4 (.inl (by omega))), marked]
    exact Rec.Portfolio.set_marker b.data _ (by omega) marked
  have legNew : ∀ k : Nat, k < 8 → legAt (r.after.acctOrEmpty r.pfl.key).data k =
      Rec.Leg.toLayout (Rec.Leg.readBytesAt (DslLifecycle.applyWordsBytes mid place) (placeAt (UInt64.ofNat k))) :=
    fun k hk => by rw [afterPfl]; dsimp only; rw [newData, legAt_record' _ hk]
  have self : UInt64.ofNat j.toNat = j := UInt64.ofNat_toNat
  refine ⟨j.toNat, legAt b.data j.toNat, numbersOut (seenOf x j) new,
    if (seenOf x j).side == SIDE_LONG then new.adlLong else new.adlShort, ?_⟩
  have hit_ := found
  unfold hit at hit_
  rw [Bool.and_eq_true, bne_iff_ne, beq_iff_eq] at hit_
  have mr : r.m = Rec.Market.toLayout Rec.Market.marker (Rec.Market.readBytes a.data) := m
  constructor
  case small => exact hj
  case here => rw [eb]
  case first =>
    intro k hk
    rw [eb]
    have k8 : k < 8 := Nat.lt_trans hk hj
    have nat : (UInt64.ofNat k).toNat = k := UInt64.toNat_ofNat_of_lt' (Nat.lt_trans k8 (by decide))
    have no := before k hk
    unfold hit at no
    rw [legAt_record' _ k8, mr]
    by_cases z : (Rec.Leg.readBytesAt b.data (placeAt (UInt64.ofNat k))).active = 0
    · exact .inl z
    · refine .inr fun e => ?_
      rw [Bool.and_eq_false_iff] at no
      rcases no with no | no
      · rw [bne_eq_false_iff_eq] at no
        exact z no
      · exact Bool.eq_false_iff.mp no (beq_iff_eq.mpr e)
  case used =>
    rw [here]
    exact hit_.1
  case number =>
    rw [here, mr]
    exact hit_.2
  case market =>
    rw [here]
    exact rm.trans k0
  case open_ =>
    rw [here]
    exact ro
  case settled =>
    rw [here, mr]
    have e := settled
    change (Rec.Leg.readBytesAt (x.acct Clear.pfl).data (placeAt j)).entryK =
      if (Rec.Leg.readBytesAt (x.acct Clear.pfl).data (placeAt j)).side == SIDE_LONG
      then (Rec.Market.readBytes (x.acct Clear.mkt).data).kLong
      else (Rec.Market.readBytes (x.acct Clear.mkt).data).kShort at e
    rw [isa, isb] at e
    simp only [beq_iff_eq] at e
    exact e
  case status =>
    rw [mr]
    exact rs
  case data => exact size (by omega) rx
  case apart => exact apart
  case marketOwner => rw [ea, owna]
  case marketMagic =>
    rw [mr]
    rfl
  case marketSize => rw [ea, sa]
  case portfolioSize => rw [eb, sb]
  case closed =>
    rw [eb, ← seenClosed.1, ← seenClosed.2]
    exact closed
  case marketData =>
    exact ⟨DslLifecycle.applyWordsBytes a.data (marketPuts new).words,
      (DslLifecycle.applyWordsBytes_size _ _).trans sa, ea ▸ afterMkt⟩
  case portfolioData =>
    exact ⟨DslLifecycle.applyWordsBytes b.data (portfolioPuts (seenOf x j) new).words,
      (DslLifecycle.applyWordsBytes_size _ _).trans sb, eb ▸ afterPfl⟩
  case newMarket =>
    change marketRec r.after r.mkt.key = _
    have kept : byteArrayReadU32 (DslLifecycle.applyWordsBytes a.data (marketPuts new).words) 0 =
        Rec.Market.marker := Rec.Market.set_marker a.data _ (by omega) marker
    rw [marketRec, afterMkt]
    dsimp only
    rw [Rec.Market.layout_readBytes, kept, marketPuts, Rec.Market.readBytes_set _ _ (by omega), here]
    unfold numbersOut
    unfold OtherSide at other
    rw [mr, mine]
    rw [mine] at other
    by_cases long : (Rec.Leg.readBytesAt b.data (placeAt j)).side = SIDE_LONG
    · rw [ite_eq_left (show (Rec.Leg.readBytesAt b.data (placeAt j)).toLayout.side = SIDE_LONG from long)]
      simp only [long, beq_self_eq_true, ↓reduceIte] at other ⊢
      obtain ⟨o1, o2, o3⟩ := other
      rw [o1, o2, o3]
      simp only [seenOf, isa]
      rfl
    · have no : ((Rec.Leg.readBytesAt b.data (placeAt j)).side == SIDE_LONG) = false := beq_false_of_ne long
      rw [ite_eq_right (show ¬ (Rec.Leg.readBytesAt b.data (placeAt j)).toLayout.side = SIDE_LONG from long)]
      simp only [no, Bool.false_eq_true, ↓reduceIte] at other ⊢
      obtain ⟨o1, o2, o3⟩ := other
      rw [o1, o2, o3]
      simp only [seenOf, isa]
      rfl
  case newHeader =>
    change portfolioRec r.after r.pfl.key = _
    rw [portfolioRec, afterPfl]
    dsimp only
    rw [Rec.Portfolio.layout_readBytes, newData, headerAfter, markerAfter, show r.h = _ from h]
    rfl
  case places =>
    have target : Rec.Leg.readBytesAt mid (placeAt j) = Rec.Leg.readBytesAt b.data (placeAt j) := midLeg j hj
    have jRoom : (placeAt j).toNat + 104 ≤ mid.size := by omega
    refine ⟨fun k hk ne => ?_, fun paid => ?_, fun unpaid => ?_⟩
    · rw [legNew k hk, eb, legAt_record' _ hk]
      have nat : (UInt64.ofNat k).toNat = k := UInt64.toNat_ofNat_of_lt' (Nat.lt_trans hk (by decide))
      have at_ := place_nat (j := UInt64.ofNat k) (by rw [nat]; exact hk)
      rw [nat] at at_
      rw [Rec.Leg.readBytesAt_outside _ (placeAt (UInt64.ofNat k)) _ (by omega) (miss _ _ (by omega))]
      rw [midLeg _ (by rw [nat]; exact hk)]
    · have still : ((seenOf x j).gain == 0) = false := by
        rw [gain]
        rw [here] at paid
        exact beq_false_of_ne paid
      rw [legNew _ hj, self, placeWords, still, ite_eq_right Bool.false_ne_true,
        Rec.Leg.readBytesAt_setAt mid (placeAt j) _ jRoom (by omega), target, here, word]
      have bytes := flat_word b.data (placeAt j) (by omega)
      dsimp only at bytes
      obtain ⟨b0, b1, b2, b3, b4⟩ := bytes
      simp only [List.foldl_cons, List.foldl_nil, Rec.Leg.Put.apply, b0, b1, b2, b3, b4]
      rfl
    · have zero : ((seenOf x j).gain == 0) = true := by
        rw [gain]
        rw [here] at unpaid
        exact beq_iff_eq.mpr unpaid
      rw [legNew _ hj, self, placeWords, zero, ite_eq_left rfl,
        Rec.Leg.readBytesAt_initAt mid (placeAt j) _ jRoom (by omega)]
      rfl
  case others =>
    intro k out
    refine others k ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at out
    simp [metaIsWritable, Ne.symm out.1, Ne.symm out.2]
  case slot => exact slotEq

end Percolator.Core.Proofs.ClearPosition
