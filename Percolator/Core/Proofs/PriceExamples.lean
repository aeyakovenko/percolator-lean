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

private def priceChain (data : ByteArray) : Chain :=
  { slot := 77
    accts := fun k => [(⟨key 11, key 1, 7, data, false⟩ : ChainAcct)].find? (·.key == k)
    keysConsistent := fun k a found => beq_iff_eq.mp (by have := List.find?_some found; exact this) }

private def priceMetas := [({ key := key 11, isWritable := true } : TxAccMeta), { key := key 12, isWritable := false }]

private theorem price_bounds (data : ByteArray) (size : data.size = Rec.Market.size.toNat) (ix : ByteArray)
    (short : ix.size = 18) : AgaveTxBounds (priceChain data) priceMetas [key 12] ix := by
  have held : (priceChain data).acctOrEmpty (key 11) = ⟨key 11, key 1, 7, data, false⟩ := rfl
  have other : (priceChain data).acctOrEmpty (key 12) = emptyChainAcct (key 12) := rfl
  unfold AgaveTxBounds
  simp only [priceMetas, List.length_cons, List.length_nil, List.forall_mem_cons, List.not_mem_nil, held, other,
    txAccSpecs, List.map_cons, List.map_nil, totalAccsBytes, size, short]
  simp [txAccSpecsAux, accOffsetNat, held, other, size]
  decide +kernel

/-- An active market with the price key `12` and both indices at their start. -/
private def fresh : Rec.Market :=
  { (default : Rec.Market) with status := STATUS_ACTIVE, oracleAuth := key 12, kLong := K_ZERO, kShort := K_ZERO }

/-- One contract on each side at price 1000000, ten percent budget, funding up to 100. -/
private def held : Rec.Market :=
  { fresh with markPrice := 1000000, maxMoveBps := 1000, oiLong := 1, oiShort := 1, rawBasisLong := 1,
               rawBasisShort := 1, fundingCfg := (100 : UInt64) <<< 32 }

private def priceCall (data : ByteArray) (size : data.size = Rec.Market.size.toNat) (ix : ByteArray)
    (isOp : 0 < ix.size ∧ byteArrayRead ix 0 = IxOp.updateOracle) (short : ix.size = 18) : Price where
  c := priceChain data
  pid := key 1
  sg := [key 12]
  ix := ix
  metas := priceMetas
  cpi := defaultCpiHandler
  linked := []
  returns := fun _ _ => none
  enough := by decide
  fits := price_bounds data size ix short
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
    simp only [Price.diff, Price.budget, Price.fundingCap, Price.gain, Price.step, Price.up, Price.down, Price.kLong,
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
    simp only [Price.diff, Price.budget, Price.fundingCap, Price.gain, Price.step, Price.up, Price.down, Price.kLong,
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
  exact ⟨⟨first, firstOk, price⟩, funded, fundedOk, fun h => absurd (contracts.symm.trans h.1) (by decide), paid⟩

end Percolator.Core.Audit.Cranks
