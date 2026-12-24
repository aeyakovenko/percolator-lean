import Percolator.Core.Proofs.Price

/-! # Two accepted calls of Op 4, built from record values -/

set_option autoImplicit false

namespace Percolator.Core.Audit.Cranks
open LeanSVM LeanSVM.Verify LeanSVM.Verify.CheckedDispatch LeanSVM.Verify.HandlerContract
open LeanSVM.Verify.DslLifecycle
open Percolator Percolator.Core Percolator.Core.Audit Percolator.Core.Audit.Positions Percolator.Core.Impl

/-- The bytes of a market whose record is `r`. -/
def marketBytes (r : Rec.Market) : ByteArray :=
  applyWordsBytes ⟨Array.replicate Rec.Market.size.toNat 0⟩ r.init.words

private theorem zeros_size : (⟨Array.replicate Rec.Market.size.toNat 0⟩ : ByteArray).size = Rec.Market.size.toNat :=
  Array.size_replicate

private theorem marketBytes_size (r : Rec.Market) : (marketBytes r).size = Rec.Market.size.toNat :=
  (applyWordsBytes_size _ _).trans zeros_size

private theorem marketBytes_read (r : Rec.Market) : Rec.Market.readBytes (marketBytes r) = r :=
  Rec.Market.readBytes_init _ r (by rw [zeros_size]; decide)

private theorem marketBytes_marker (r : Rec.Market) : byteArrayReadU32 (marketBytes r) 0 = Rec.Market.marker :=
  Rec.Market.init_marker _ r (by rw [zeros_size]; decide)

private def priceChain (data : ByteArray) (slot : UInt64 := 77) : Chain :=
  { slot := slot
    accts := fun k => [(⟨key 11, key 1, 7, data, false⟩ : ChainAcct)].find? (·.key == k)
    keysConsistent := fun k a found => beq_iff_eq.mp (by have := List.find?_some found; exact this) }

private def priceMetas := [({ key := key 11, isWritable := true } : TxAccMeta), { key := key 12, isWritable := false }]

private theorem price_bounds (data : ByteArray) (size : data.size = Rec.Market.size.toNat) (ix : ByteArray)
    (short : ix.size = 18) (slot : UInt64) : AgaveTxBounds (priceChain data slot) priceMetas [key 12] ix := by
  have held : (priceChain data slot).acctOrEmpty (key 11) = ⟨key 11, key 1, 7, data, false⟩ := rfl
  have other : (priceChain data slot).acctOrEmpty (key 12) = emptyChainAcct (key 12) := rfl
  unfold AgaveTxBounds
  simp only [priceMetas, List.length_cons, List.length_nil, List.forall_mem_cons, List.not_mem_nil, held, other,
    txAccSpecs, totalAccsBytes, size, short]
  simp [txAccSpecsAux, accOffsetNat, held, other, size]
  decide +kernel

/-- An active market with the price key `12` and both indices at their start. -/
private def fresh : Rec.Market :=
  { (default : Rec.Market) with status := STATUS_ACTIVE, oracleAuth := key 12, kLong := K_ZERO, kShort := K_ZERO }

/-- One contract on each side at price 1000000, ten percent budget, funding up to 100. -/
private def held : Rec.Market :=
  { fresh with markPrice := 1000000, maxMoveBps := 1000, oiLong := 1, oiShort := 1, rawBasisLong := 1,
               rawBasisShort := 1, fundingCfg := (100 : UInt64) <<< 32 }

/-- `held`, with the long side cut to one contract of three units. -/
private def cut : Rec.Market := { held with rawBasisLong := 3 }

private def priceCall (data : ByteArray) (size : data.size = Rec.Market.size.toNat) (ix : ByteArray)
    (isOp : 0 < ix.size ∧ byteArrayRead ix 0 = IxOp.updateOracle) (short : ix.size = 18) (slot : UInt64 := 77) : Price where
  c := priceChain data slot
  pid := key 1
  sg := [key 12]
  ix := ix
  metas := priceMetas
  cpi := defaultCpiHandler
  linked := []
  returns := fun _ _ => none
  enough := by decide
  fits := price_bounds data size ix short slot
  opcode := isOp
  policy := defaultCpiHandler_satisfies_cpiPolicyNested _
  unlinked := unlinked_nil

/-- Some bytes hold the record `r`. The calls below only know that, so nothing has to run the bytes. -/
private theorem some_market (r : Rec.Market) : ∃ data : ByteArray, data.size = Rec.Market.size.toNat ∧
    Rec.Market.readBytes data = r ∧ byteArrayReadU32 data 0 = Rec.Market.marker :=
  ⟨marketBytes r, marketBytes_size r, marketBytes_read r, marketBytes_marker r⟩

theorem price_examples : Price.Examples := by
  obtain ⟨a, aSize, aRead, aMarker⟩ := some_market fresh
  obtain ⟨b, bSize, bRead, bMarker⟩ := some_market held
  let first := priceCall a aSize ⟨#[IxOp.updateOracle, 100, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩
    (by decide) rfl
  let funded := priceCall b bSize ⟨#[IxOp.updateOracle, 0x40, 0x42, 0x0F, 0, 0, 0, 0, 0, 1, 5, 0, 0, 0, 0, 0, 0, 0]⟩
    (by decide) rfl
  have firstBefore : first.mkt.before = fresh := aRead
  have fundedBefore : funded.mkt.before = held := bRead
  have firstRecord : MarketAt first.mkt.old first.pid := ⟨show (7 : UInt64) ≠ 0 by decide, rfl, aSize, aMarker⟩
  have fundedRecord : MarketAt funded.mkt.old funded.pid := ⟨show (7 : UInt64) ≠ 0 by decide, rfl, bSize, bMarker⟩
  have firstOk : first.ok := by
    refine (price_works _).mpr ?_
    unfold Price.Allowed
    simp only [Price.diff, Price.budget, Price.fundingCap, Price.gain, Price.step, Price.exact, Price.long, Price.short, Price.kLong,
      Price.kShort, Price.empty, Price.dt, firstBefore]
    refine ⟨rfl, by show (priceMetas.map (·.key)).Nodup; decide, rfl, rfl, List.mem_cons_self, firstRecord, ?_⟩
    unfold Fits
    have slot : first.c.slot = 77 := rfl
    have new : first.new = 100 := by
      change byteArrayReadU64 ⟨_⟩ 1 = _
      decide +kernel
    have side : first.side = 0 := rfl
    have funding : first.funding = 0 := by
      change (byteArrayReadU64 ⟨_⟩ 10).toNat = _
      decide +kernel
    have oracle : first.oracle.key = key 12 := rfl
    simp only [slot, new, side, funding, oracle]
    decide +kernel
  have fundedOk : funded.ok := by
    refine (price_works _).mpr ?_
    unfold Price.Allowed
    simp only [Price.diff, Price.budget, Price.fundingCap, Price.gain, Price.step, Price.exact, Price.long, Price.short, Price.kLong,
      Price.kShort, Price.empty, Price.dt, fundedBefore]
    refine ⟨rfl, by show (priceMetas.map (·.key)).Nodup; decide, rfl, rfl, List.mem_cons_self, fundedRecord, ?_⟩
    unfold Fits
    have slot : funded.c.slot = 77 := rfl
    have new : funded.new = 1000000 := by
      change byteArrayReadU64 ⟨_⟩ 1 = _
      decide +kernel
    have side : funded.side = 1 := rfl
    have funding : funded.funding = 5 := by
      change (byteArrayReadU64 ⟨_⟩ 10).toNat = _
      decide +kernel
    have oracle : funded.oracle.key = key 12 := rfl
    simp only [slot, new, side, funding, oracle]
    decide +kernel
  have price : first.mkt.before.markPrice = 0 := congrArg Rec.Market.markPrice firstBefore
  have contracts : funded.mkt.before.oiLong = 1 := congrArg Rec.Market.oiLong fundedBefore
  have paid : funded.funding ≠ 0 := by
    have five : funded.funding = 5 := by
      change (byteArrayReadU64 ⟨_⟩ 10).toNat = _
      decide +kernel
    rw [five]
    decide
  -- a price down and up again, with one contract of three units
  obtain ⟨c, cSize, cRead, cMarker⟩ := some_market cut
  let down := priceCall c cSize ⟨#[IxOp.updateOracle, 0x3F, 0x42, 0x0F, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩
    (by decide) rfl
  have downBefore : down.mkt.before = cut := cRead
  have downRecord : MarketAt down.mkt.old down.pid := ⟨show (7 : UInt64) ≠ 0 by decide, rfl, cSize, cMarker⟩
  have downNew : down.new = 999999 := by
    change byteArrayReadU64 ⟨_⟩ 1 = _
    decide +kernel
  have downSide : down.side = 0 := rfl
  have downFunding : down.funding = 0 := by
    change (byteArrayReadU64 ⟨_⟩ 10).toNat = _
    decide +kernel
  have downSlot : down.c.slot = 77 := rfl
  have downOk : down.ok := by
    refine (price_works _).mpr ?_
    unfold Price.Allowed
    simp only [Price.diff, Price.budget, Price.fundingCap, Price.gain, Price.step, Price.exact, Price.long,
      Price.short, Price.kLong, Price.kShort, Price.empty, Price.dt, downBefore]
    refine ⟨rfl, by show (priceMetas.map (·.key)).Nodup; decide, rfl, rfl, List.mem_cons_self, downRecord, ?_⟩
    unfold Fits
    have oracle : down.oracle.key = key 12 := rfl
    simp only [downSlot, downNew, downSide, downFunding, oracle]
    decide +kernel
  obtain ⟨now, -, is, -⟩ := price_effect down downOk
  obtain ⟨e, eSize, eRead, eMarker⟩ := some_market down.mkt.after
  let up := priceCall e eSize ⟨#[IxOp.updateOracle, 0x40, 0x42, 0x0F, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩
    (by decide) rfl 78
  have upBefore : up.mkt.before = down.mkt.after := eRead
  have upRecord : MarketAt up.mkt.old up.pid := ⟨show (7 : UInt64) ≠ 0 by decide, rfl, eSize, eMarker⟩
  have upNew : up.new = 1000000 := by
    change byteArrayReadU64 ⟨_⟩ 1 = _
    decide +kernel
  have upSide : up.side = 0 := rfl
  have upFunding : up.funding = 0 := by
    change (byteArrayReadU64 ⟨_⟩ 10).toNat = _
    decide +kernel
  have upSlot : up.c.slot = 78 := rfl
  -- the market after the first call, as a record
  have after : down.mkt.after = { cut with
      markPrice := 999999, lastOracleSlot := 77,
      premiumEwma := down.premium, kLong := UInt64.ofNat down.kLong.toNat, kShort := UInt64.ofNat down.kShort.toNat,
      remLong := UInt64.ofNat down.remLong.toNat, remShort := UInt64.ofNat down.remShort.toNat } := by
    rw [now, downBefore, downNew, downSlot]
  have values : down.kLong.toNat = 4611686018427384570 ∧ down.kShort.toNat = 4611686018427397904 ∧ down.remLong.toNat = 2 ∧
      down.remShort.toNat = 0 ∧ down.gain < 0 := by
    simp only [Price.gain, Price.step, Price.exact, Price.long, Price.short, Price.kLong, Price.kShort,
      Price.remLong, Price.remShort, downBefore, downNew, downSide, downFunding]
    decide +kernel
  have upOk : up.ok := by
    refine (price_works _).mpr ?_
    unfold Price.Allowed
    simp only [Price.diff, Price.budget, Price.fundingCap, Price.gain, Price.step, Price.exact, Price.long,
      Price.short, Price.kLong, Price.kShort, Price.empty, Price.dt, upBefore]
    refine ⟨rfl, by show (priceMetas.map (·.key)).Nodup; decide, rfl, rfl, List.mem_cons_self, upRecord, ?_⟩
    unfold Fits
    have oracle : up.oracle.key = key 12 := rfl
    rw [after]
    simp only [upSlot, upNew, upSide, upFunding, oracle, values.1, values.2.1, values.2.2.1, values.2.2.2.1]
    decide +kernel
  have opposite : up.gain = -down.gain := by
    simp only [Price.gain, upBefore, upNew, upSide, downNew, downSide, downBefore]
    rw [after]
    have a : up.funding = 0 := upFunding
    have b : down.funding = 0 := downFunding
    rw [a, b]
    dsimp only [cut, held, fresh]
    decide +kernel
  refine ⟨⟨first, firstOk, price⟩, ⟨funded, fundedOk, fun h => absurd (contracts.symm.trans h.1) (by decide), paid⟩,
    down, up, downOk, upOk, opposite, upBefore, ?_, ?_⟩
  · rw [downBefore]
    decide
  · rw [after, downBefore]
    change UInt64.ofNat down.remLong.toNat ≠ 0
    rw [values.2.2.1]
    decide

end Percolator.Core.Audit.Cranks
