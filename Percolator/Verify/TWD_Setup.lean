import Percolator.Verify.TypedWindDownAndLiveness

namespace Percolator.Verify.TypedWindDownAndLiveness

open LeanSVM LeanSVM.Verify
open LeanSVM.Verify.ChainLiveness (txAccSpecs_all_nonDup_of_nodup serializeTx_slot_accIsWritable)
open Percolator.TypedAccounts

open Lean in
local elab "setupFreshAccount" : term =>
  pure (mkConst (mkPrivateNameCore `Percolator.Core.SimpleOps
    `Percolator.Core.SimpleOps.checkFreshAccount))

theorem setup_fresh_ok {c metas sg ix pid n} (b : TxSlotBundle c metas sg ix pid n)
    {i : Fin n} (nd : b.nonDup i = true) (wr : metaIsWritable metas (b.key i) = true)
    {a : ChainAcct} {size : UInt64}
    (ha : c.accts (b.key i) = some a) (ho : a.owner = pid) (hs : a.data.size = size.toNat)
    (fit : 4 ≤ size.toNat) (hm : byteArrayReadU32 a.data 0 = 0) :
    (setupFreshAccount) (b.slotPtr i.val) b.progIdPtr size b.sPre = .ok () b.sPre := by
  have own := owned_magic b (i := i) nd ha ho hs fit hm (err := Err.accountAlreadyInitialized)
  change (do
    AccountView.requireWritable (b.slotPtr i.val)
    checkOwned (b.slotPtr i.val) b.progIdPtr size
    checkUninitErr (b.slotPtr i.val)) b.sPre = .ok () b.sPre
  exact bind_step (writable b (i := i) nd wr) own


def setup_cmMetas (dexKey mktKey mintKey oracleKey : Pubkey) : List TxAccMeta :=
  [⟨dexKey, true⟩, ⟨mktKey, true⟩, ⟨mintKey, false⟩, ⟨oracleKey, false⟩]

/-- Validity of the CreateMarket parameters, mirroring the handler guards (trade fee 0,
no optional trailing instruction data). -/
def setup_MarketParamsOk (initPrice imBps mmBps liqFeeBps maxMoveBps maxOi maxStaleness
    minMm : UInt64) : Prop :=
  0 < minMm ∧ (0 < initPrice ∧ initPrice ≤ MAX_PRICE) ∧
  (1 ≤ maxStaleness ∧ maxStaleness ≤ MAX_STALENESS) ∧
  (0 < mmBps ∧ mmBps < imBps ∧ imBps ≤ BPS_DEN) ∧
  (liqFeeBps ≤ mmBps ∧ maxMoveBps ≤ 1500) ∧
  (let k5 := 5 * maxMoveBps + (maxMoveBps * maxMoveBps * 12 + 9999) / 10000
   let liq := liqFeeBps + (liqFeeBps * k5 + 9999) / 10000
   k5.toNat + liq.toNat < 2 ^ 64 ∧ k5 + liq ≤ mmBps ∧
   mmBps.toNat + maxMoveBps.toNat < 2 ^ 64 ∧ mmBps + maxMoveBps ≤ imBps) ∧
  (0 < maxOi ∧ maxOi ≤ MAX_OI) ∧
  (maxOi.toNat * initPrice.toNat + POS_SCALE.toNat - 1) / POS_SCALE.toNat ≤ MAX_MKT_NOTIONAL.toNat

instance (a b c d e f g h : UInt64) : Decidable (setup_MarketParamsOk a b c d e f g h) := by
  unfold setup_MarketParamsOk; infer_instance

abbrev setup_zeroMarket : Market := Market.readBytes ByteArray.empty

theorem setup_op2_createMarket_constructive
    (c : Chain) (pid dexKey mktKey mintKey oracleKey : Pubkey) (d m : ChainAcct)
    (distinct : [dexKey, mktKey, mintKey, oracleKey].Nodup)
    (hd : c.accts dexKey = some d) (hm : c.accts mktKey = some m)
    (downer : d.owner = pid) (mowner : m.owner = pid)
    (dsize : d.data.size = Dex.size.toNat) (msize : m.data.size = Market.size.toNat)
    (dmagic : (Dex.readBytes d.data).magic = MAGIC_DEX)
    (fresh : byteArrayReadU32 m.data 0 = 0)
    (quote : (Dex.readBytes d.data).quoteMint = mintKey)
    (room : (Dex.readBytes d.data).nextMarketId.toNat + 1 < 2 ^ 64)
    (ix : ByteArray) (isz : ix.size = 81) (op : byteArrayRead ix 0 = IxOp.createMarket)
    (initPrice imBps mmBps liqFeeBps maxMoveBps maxOi maxStaleness minMm : UInt64)
    (r1 : byteArrayReadU64 ix 1 = initPrice) (r9 : byteArrayReadU64 ix 9 = imBps)
    (r17 : byteArrayReadU64 ix 17 = mmBps) (r25 : byteArrayReadU64 ix 25 = liqFeeBps)
    (r33 : byteArrayReadU64 ix 33 = 0) (r41 : byteArrayReadU64 ix 41 = maxMoveBps)
    (r49 : byteArrayReadU64 ix 49 = maxOi) (r65 : byteArrayReadU64 ix 65 = maxStaleness)
    (r73 : byteArrayReadU64 ix 73 = minMm)
    (params : setup_MarketParamsOk initPrice imBps mmBps liqFeeBps maxMoveBps maxOi maxStaleness minMm)
    (bounds : AgaveTxBounds c (setup_cmMetas dexKey mktKey mintKey oracleKey) [] ix) :
    ∃ t,
      Core.dispatch ACC_MEM_LO
        (serializeTx c (setup_cmMetas dexKey mktKey mintKey oracleKey) [] ix pid) = .ok () t ∧
      Core.entrypoint ACC_MEM_LO
        (serializeTx c (setup_cmMetas dexKey mktKey mintKey oracleKey) [] ix pid) = (0, t) ∧
      let post := commitTx c (setup_cmMetas dexKey mktKey mintKey oracleKey) [] t
      (∃ d' m', post.accts dexKey = some d' ∧ post.accts mktKey = some m' ∧
        d'.owner = pid ∧ d'.data.size = Dex.size.toNat ∧
        m'.owner = pid ∧ m'.data.size = Market.size.toNat ∧
        Dex.readBytes d'.data = { Dex.readBytes d.data with
          nextMarketId := (Dex.readBytes d.data).nextMarketId + 1 } ∧
        Market.readBytes m'.data = { setup_zeroMarket with
          magic := MAGIC_MARKET, status := STATUS_ACTIVE, maxFrontBps := 0
          marketId := (Dex.readBytes d.data).nextMarketId
          dex := dexKey, oracleAuth := oracleKey, markPrice := initPrice
          lastOracleSlot := c.slot, maxStaleness := maxStaleness
          imBps := imBps, mmBps := mmBps, liqFeeBps := liqFeeBps, tradeFeeBps := 0
          maxMoveBps := maxMoveBps, maxOi := maxOi, adlLong := ADL_ONE, adlShort := ADL_ONE
          kLong := K_ZERO, kShort := K_ZERO, minMm := minMm, fundingCfg := 0 }) ∧
      ∀ key, key ≠ dexKey → key ≠ mktKey → post.accts key = c.accts key := by
  let metas := setup_cmMetas dexKey mktKey mintKey oracleKey
  let b : TxSlotBundle c metas [] ix pid 4 :=
    mkStrictBundle bounds (by simp [metas, setup_cmMetas]) (fun j =>
      txAccSpecs_all_nonDup_of_nodup c metas [] (by simpa only [metas, setup_cmMetas,
        List.map_cons, List.map_nil] using distinct) j.val j.isLt)
  let di : Fin 4 := 0
  let mi : Fin 4 := 1
  let ki : Fin 4 := 2
  let oi : Fin 4 := 3
  have ndD : b.nonDup di = true := rfl
  have ndM : b.nonDup mi = true := rfl
  have ndK : b.nonDup ki = true := rfl
  have ndO : b.nonDup oi = true := rfl
  have getD : c.accts (b.key di) = some d := hd
  have getM : c.accts (b.key mi) = some m := hm
  have wD : metaIsWritable metas (b.key di) = true := by
    simp [metas, setup_cmMetas, di, TxSlotBundle.key, TxSlotBundle.accMeta, metaIsWritable]
  have wM : metaIsWritable metas (b.key mi) = true := by
    simp [metas, setup_cmMetas, mi, TxSlotBundle.key, TxSlotBundle.accMeta, metaIsWritable]
  let slice : LeanSVM.ByteSlice := ⟨afterAccsPtr ACC_MEM_LO b.specs + 8, UInt64.ofNat ix.size⟩
  have unpack : Lifecycle.CreateMarketAccs.unpack ACC_MEM_LO b.sPre =
      .ok (b.slotPtr 0, b.slotPtr 1, b.slotPtr 2, b.slotPtr 3, slice, b.progIdPtr) b.sPre := by
    unfold Lifecycle.CreateMarketAccs.unpack unpack4 Input.parseStrict4
    have count : 4 ≤ b.specs.length := by
      rw [TxSlotBundle.specs, txAccSpecs_length]; exact b.hLen
    have parse : Input.parse4 ACC_MEM_LO b.sPre =
        .ok (b.slotPtr 0, b.slotPtr 1, b.slotPtr 2, b.slotPtr 3, slice, b.progIdPtr) b.sPre :=
      b.validInput.parse4_valid count
    have nd (j : Fin 4) (h : b.nonDup j = true) :=
      (AccountView.requireNonDup_ok_iff (b.slotPtr j.val) PErr.aliasedAccounts b.sPre b.sPre).mpr
        ⟨(b.slot_info (i := j) h).2.2.1, rfl⟩
    exact bind_step (bind_step parse (bind_step (nd di ndD) (bind_step (nd mi ndM)
      (bind_step (nd ki ndK) (bind_step (nd oi ndO) rfl))))) rfl
  have ixlen : slice.len = 81 := by
    change UInt64.ofNat ix.size = 81
    rw [isz]; rfl
  have szLe : Dex.size.toNat ≤ (b.acct di).data.size := by simp only [slot_acct b getD, dsize, Nat.le_refl]
  have preD := Dex.readBytes_eq_read_pre b ndD szLe
  rw [slot_acct b getD] at preD
  have ownD := owned_magic b (i := di) ndD getD downer dsize (by decide) dmagic (err := PErr.invalidMagic)
  have freshM := setup_fresh_ok b (i := mi) ndM wM getM mowner msize (by decide) fresh
  have quoteOk : Dex.require_quoteMint (AccountView.dataPtr (b.slotPtr 0))
      (AccountView.keyPtr (b.slotPtr 2)) PErr.mintMismatch b.sPre = .ok () b.sPre := by
    apply (Dex.require_quoteMint_ok_iff ..).mpr
    refine ⟨?_, rfl⟩
    change (Dex.read b.sPre (b.dataPtr di.val)).quoteMint =
      readPubkey b.sPre (AccountView.keyPtr (b.slotPtr ki.val))
    rw [← preD, quote, b.lift_read_keyPtr (i := ki) ndK]
    rfl
  have ld (off : Nat) (v : UInt64) (hfit : off + 8 ≤ ix.size) (h : byteArrayReadU64 ix off = v) :
      loadU64 slice.ptr (UInt64.ofNat off) b.sPre = .ok v b.sPre := by
    apply (loadU64_ok_iff ..).mpr
    refine ⟨?_, rfl⟩
    have := serializeTx_ix_readU64 bounds (AccMemUnchanged.refl b.sPre _ _) (off := off) hfit
    rw [h] at this
    exact this.symm
  unfold Core.SimpleOps.handleCreateMarket
  refine bind_step unpack ?_
  dsimp only
  sorry

end Percolator.Verify.TypedWindDownAndLiveness
