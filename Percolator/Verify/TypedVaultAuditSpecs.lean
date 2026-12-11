import Percolator.PercolatorVault
import Percolator.Verify.TypedCompanionSuite
import Percolator.Verify.TypedVaultAmmRewards
import LeanSVM.Verify
import LeanSVM.Verify.MathAuto
open LeanSVM LeanSVM.Verify LeanSVM.Verify.SymExec LeanSVM.Verify.DoStep
open LeanSVM.AccountView (dataPtr keyPtr ownerPtr nextCursor)
open Percolator.PercolatorVault
open Percolator

namespace Percolator.Verify.TypedVaultAuditSpecs

private theorem bind_err {α β : Type} {m : SolanaM α} {f : α → SolanaM β}
    {c : UInt64} {s t : SvmState} (h : m s = .err c t) : (m >>= f) s = .err c t := by
  change SolanaM.bind m f s = .err c t
  unfold SolanaM.bind
  rw [h]

private theorem bind_ok {α β : Type} {m : SolanaM α} {f : α → SolanaM β}
    {a : α} {s t : SvmState} (h : m s = .ok a t) : (m >>= f) s = f a t := by
  change SolanaM.bind m f s = f a t
  unfold SolanaM.bind
  rw [h]

private theorem peel_ok_err {α β : Type} {m : SolanaM α} {f : α → SolanaM β}
    {a : α} {s t u : SvmState} {c : UInt64}
    (hm : m s = .ok a t) (h : (m >>= f) s = .err c u) : f a t = .err c u := by
  rw [bind_ok hm] at h
  exact h

private theorem legStrictErr {mktCur lp perc curSlot : UInt64} {s : SvmState} {mode : UInt8}
    (hnd : s.mem mktCur = ABI.nonDupMarker)
    (hkey : readPubkey s (keyPtr mktCur) = readPubkey s (lp + LegOff.market))
    (hown : readPubkey s (ownerPtr mktCur) = readPubkey s perc)
    (hlen : s.readU64 (mktCur + ABI.accDataLenOffset) = MktOff.size)
    (hmag : s.readU32 (dataPtr mktCur + MktOff.magic) = MAGIC_MARKET)
    (hk : s.readU64 (lp + LegOff.entryK) =
      s.readU64 (dataPtr mktCur +
        (if (s.readU8 (lp + LegOff.side) == SIDE_LONG) = true then MktOff.kLong else MktOff.kShort)))
    (hstrict : (mode == 1 || (mode == 2 &&
      s.readU8 (dataPtr mktCur + MktOff.status) == STATUS_ACTIVE)) = true)
    (hstale : s.readU64 (dataPtr mktCur + MktOff.lastOracleSlot) ≠ curSlot) :
    verifyLegMarketEntryKLoop mktCur lp perc curSlot 1 mode s = .err PErr.oracleStale s := by
  have hbeq : (s.readU64 (dataPtr mktCur + MktOff.lastOracleSlot) == curSlot) = false :=
    beq_eq_false_iff_ne.mpr hstale
  have hnd8 : s.readU8 mktCur = ABI.nonDupMarker := hnd
  have h1 : PercolatorVault.requireNonDup mktCur s = .ok () s := by
    unfold PercolatorVault.requireNonDup
    rw [bind_ok_iff]
    refine ⟨s.readU8 mktCur, s, rfl, ?_⟩
    apply require_succeeds
    rw [hnd8]
    exact beq_self_eq_true _
  have h2 : pubkeyEq (keyPtr mktCur) (lp + LegOff.market) s =
      .ok (decide (readPubkey s (keyPtr mktCur) = readPubkey s (lp + LegOff.market))) s :=
    (pubkeyEq_ok_iff _ _ _ s s).mpr ⟨rfl, rfl⟩
  have h3 : pubkeyEq (ownerPtr mktCur) perc s =
      .ok (decide (readPubkey s (ownerPtr mktCur) = readPubkey s perc)) s :=
    (pubkeyEq_ok_iff _ _ _ s s).mpr ⟨rfl, rfl⟩
  have h4 : AccountView.dataLen mktCur s = .ok (s.readU64 (mktCur + ABI.accDataLenOffset)) s := rfl
  have h5 : loadU32 (dataPtr mktCur) MktOff.magic s =
      .ok (s.readU32 (dataPtr mktCur + MktOff.magic)) s := rfl
  have h6 : loadU8 lp LegOff.side s = .ok (s.readU8 (lp + LegOff.side)) s := rfl
  have h7 : loadU64 lp LegOff.entryK s = .ok (s.readU64 (lp + LegOff.entryK)) s := rfl
  have h8 : loadU64 (dataPtr mktCur) MktOff.lastOracleSlot s =
      .ok (s.readU64 (dataPtr mktCur + MktOff.lastOracleSlot)) s := rfl
  have h9 : loadU8 (dataPtr mktCur) MktOff.status s =
      .ok (s.readU8 (dataPtr mktCur + MktOff.status)) s := rfl
  have hreq : SolanaM.require (s.readU64 (dataPtr mktCur + MktOff.lastOracleSlot) == curSlot)
      PErr.oracleStale s = .err PErr.oracleStale s := by
    unfold SolanaM.require SolanaM.fail
    rw [hbeq]
    rfl
  unfold verifyLegMarketEntryKLoop
  simp only [show ((1 : UInt64) > 0) = true from by decide, ↓reduceDIte]
  rw [bind_ok h1, bind_ok h2, hkey]
  simp only [decide_eq_true_eq, ↓reduceIte]
  rw [bind_ok h3, hown]
  rw [bind_ok (require_succeeds _ _ s (by simp)), bind_ok h4]
  have hlenOk : SolanaM.require (s.readU64 (mktCur + ABI.accDataLenOffset) == MktOff.size)
      Err.invalidAccountData s = .ok () s := by
    apply require_succeeds
    rw [hlen]
    exact beq_self_eq_true _
  rw [bind_ok hlenOk, bind_ok h5]
  have hmagOk : SolanaM.require (s.readU32 (dataPtr mktCur + MktOff.magic) == MAGIC_MARKET)
      PErr.invalidMagic s = .ok () s := by
    apply require_succeeds
    rw [hmag]
    exact beq_self_eq_true _
  rw [bind_ok hmagOk, bind_ok h6]
  have h10 : loadU64 (dataPtr mktCur)
      (if (s.readU8 (lp + LegOff.side) == SIDE_LONG) = true then MktOff.kLong else MktOff.kShort) s =
      .ok (s.readU64 (dataPtr mktCur +
        (if (s.readU8 (lp + LegOff.side) == SIDE_LONG) = true then MktOff.kLong else MktOff.kShort))) s := rfl
  rw [bind_ok h10, bind_ok h7]
  have hkOk : SolanaM.require (s.readU64 (lp + LegOff.entryK) ==
      s.readU64 (dataPtr mktCur +
        (if (s.readU8 (lp + LegOff.side) == SIDE_LONG) = true then MktOff.kLong else MktOff.kShort)))
      PErr.stalePortfolioLeg s = .ok () s := by
    apply require_succeeds
    rw [hk]
    exact beq_self_eq_true _
  rw [bind_ok hkOk, bind_ok h8, bind_ok h9]
  simp only [hstrict, ↓reduceIte]
  exact bind_err hreq

private theorem legLaxOk {mktCur lp perc curSlot : UInt64} {s : SvmState} {mode : UInt8}
    (hnd : s.mem mktCur = ABI.nonDupMarker)
    (hkey : readPubkey s (keyPtr mktCur) = readPubkey s (lp + LegOff.market))
    (hown : readPubkey s (ownerPtr mktCur) = readPubkey s perc)
    (hlen : s.readU64 (mktCur + ABI.accDataLenOffset) = MktOff.size)
    (hmag : s.readU32 (dataPtr mktCur + MktOff.magic) = MAGIC_MARKET)
    (hk : s.readU64 (lp + LegOff.entryK) =
      s.readU64 (dataPtr mktCur +
        (if (s.readU8 (lp + LegOff.side) == SIDE_LONG) = true then MktOff.kLong else MktOff.kShort)))
    (hlax : (mode == 1 || (mode == 2 &&
      s.readU8 (dataPtr mktCur + MktOff.status) == STATUS_ACTIVE)) = false)
    (hstale : s.readU64 (dataPtr mktCur + MktOff.lastOracleSlot) ≠ curSlot)
    (hrawSide : s.readU64 (dataPtr mktCur +
      (if (s.readU8 (lp + LegOff.side) == SIDE_LONG) = true then MktOff.rawBasisLong
       else MktOff.rawBasisShort)) = 0)
    (hrawB : s.readU64 (lp + LegOff.rawBasis) = 0)
    (hcache : s.readU64 (lp + LegOff.cachedMm) = 0) :
    verifyLegMarketEntryKLoop mktCur lp perc curSlot 1 mode s = .ok () s := by
  have hbne : (s.readU64 (dataPtr mktCur + MktOff.lastOracleSlot) != curSlot) = true := by
    rw [bne_iff_ne]
    exact hstale
  have hnd8 : s.readU8 mktCur = ABI.nonDupMarker := hnd
  have h1 : PercolatorVault.requireNonDup mktCur s = .ok () s := by
    unfold PercolatorVault.requireNonDup
    rw [bind_ok_iff]
    refine ⟨s.readU8 mktCur, s, rfl, ?_⟩
    apply require_succeeds
    rw [hnd8]
    exact beq_self_eq_true _
  have h2 : pubkeyEq (keyPtr mktCur) (lp + LegOff.market) s =
      .ok (decide (readPubkey s (keyPtr mktCur) = readPubkey s (lp + LegOff.market))) s :=
    (pubkeyEq_ok_iff _ _ _ s s).mpr ⟨rfl, rfl⟩
  have h3 : pubkeyEq (ownerPtr mktCur) perc s =
      .ok (decide (readPubkey s (ownerPtr mktCur) = readPubkey s perc)) s :=
    (pubkeyEq_ok_iff _ _ _ s s).mpr ⟨rfl, rfl⟩
  have h4 : AccountView.dataLen mktCur s = .ok (s.readU64 (mktCur + ABI.accDataLenOffset)) s := rfl
  have h5 : loadU32 (dataPtr mktCur) MktOff.magic s =
      .ok (s.readU32 (dataPtr mktCur + MktOff.magic)) s := rfl
  have h6 : loadU8 lp LegOff.side s = .ok (s.readU8 (lp + LegOff.side)) s := rfl
  have h7 : loadU64 lp LegOff.entryK s = .ok (s.readU64 (lp + LegOff.entryK)) s := rfl
  have h8 : loadU64 (dataPtr mktCur) MktOff.lastOracleSlot s =
      .ok (s.readU64 (dataPtr mktCur + MktOff.lastOracleSlot)) s := rfl
  have h9 : loadU8 (dataPtr mktCur) MktOff.status s =
      .ok (s.readU8 (dataPtr mktCur + MktOff.status)) s := rfl
  have hpost : loadU8 lp LegOff.postOracle s = .ok (s.readU8 (lp + LegOff.postOracle)) s := rfl
  have hraw : loadU64 lp LegOff.rawBasis s = .ok (s.readU64 (lp + LegOff.rawBasis)) s := rfl
  have hmark : loadU64 (dataPtr mktCur) MktOff.markPrice s =
      .ok (s.readU64 (dataPtr mktCur + MktOff.markPrice)) s := rfl
  have hmm : loadU64 (dataPtr mktCur) MktOff.mmBps s =
      .ok (s.readU64 (dataPtr mktCur + MktOff.mmBps)) s := rfl
  have hmin : loadU64 (dataPtr mktCur) MktOff.minMm s =
      .ok (s.readU64 (dataPtr mktCur + MktOff.minMm)) s := rfl
  have hcacheL : loadU64 lp LegOff.cachedMm s = .ok (s.readU64 (lp + LegOff.cachedMm)) s := rfl
  unfold verifyLegMarketEntryKLoop
  simp only [show ((1 : UInt64) > 0) = true from by decide, ↓reduceDIte]
  rw [bind_ok h1, bind_ok h2, hkey]
  simp only [decide_eq_true_eq, ↓reduceIte]
  rw [bind_ok h3, hown]
  rw [bind_ok (require_succeeds _ _ s (by simp)), bind_ok h4]
  have hlenOk : SolanaM.require (s.readU64 (mktCur + ABI.accDataLenOffset) == MktOff.size)
      Err.invalidAccountData s = .ok () s := by
    apply require_succeeds
    rw [hlen]
    exact beq_self_eq_true _
  rw [bind_ok hlenOk, bind_ok h5]
  have hmagOk : SolanaM.require (s.readU32 (dataPtr mktCur + MktOff.magic) == MAGIC_MARKET)
      PErr.invalidMagic s = .ok () s := by
    apply require_succeeds
    rw [hmag]
    exact beq_self_eq_true _
  rw [bind_ok hmagOk, bind_ok h6]
  have h10 : loadU64 (dataPtr mktCur)
      (if (s.readU8 (lp + LegOff.side) == SIDE_LONG) = true then MktOff.kLong else MktOff.kShort) s =
      .ok (s.readU64 (dataPtr mktCur +
        (if (s.readU8 (lp + LegOff.side) == SIDE_LONG) = true then MktOff.kLong else MktOff.kShort))) s := rfl
  rw [bind_ok h10, bind_ok h7]
  have hkOk : SolanaM.require (s.readU64 (lp + LegOff.entryK) ==
      s.readU64 (dataPtr mktCur +
        (if (s.readU8 (lp + LegOff.side) == SIDE_LONG) = true then MktOff.kLong else MktOff.kShort)))
      PErr.stalePortfolioLeg s = .ok () s := by
    apply require_succeeds
    rw [hk]
    exact beq_self_eq_true _
  rw [bind_ok hkOk, bind_ok h8, bind_ok h9]
  simp only [hlax, Bool.false_eq_true, ↓reduceIte]
  rw [bind_ok hpost]
  have hcond : (s.readU64 (dataPtr mktCur + MktOff.lastOracleSlot) != curSlot ||
      s.readU8 (lp + LegOff.postOracle) == 1) = true := by
    rw [hbne]
    rfl
  rw [bind_ok (require_succeeds _ _ s hcond), bind_ok hraw]
  have h11 : loadU64 (dataPtr mktCur)
      (if (s.readU8 (lp + LegOff.side) == SIDE_LONG) = true then MktOff.oiLong else MktOff.oiShort) s =
      .ok (s.readU64 (dataPtr mktCur +
        (if (s.readU8 (lp + LegOff.side) == SIDE_LONG) = true then MktOff.oiLong else MktOff.oiShort))) s := rfl
  have h12 : loadU64 (dataPtr mktCur)
      (if (s.readU8 (lp + LegOff.side) == SIDE_LONG) = true then MktOff.rawBasisLong
       else MktOff.rawBasisShort) s =
      .ok (s.readU64 (dataPtr mktCur +
        (if (s.readU8 (lp + LegOff.side) == SIDE_LONG) = true then MktOff.rawBasisLong
         else MktOff.rawBasisShort))) s := rfl
  rw [bind_ok h11, bind_ok h12, bind_ok hmark, bind_ok hmm, bind_ok hmin]
  have hrawSideB : (s.readU64 (dataPtr mktCur +
      (if (s.readU8 (lp + LegOff.side) == SIDE_LONG) = true then MktOff.rawBasisLong
       else MktOff.rawBasisShort)) == 0) = true := by
    rw [hrawSide]
    exact beq_self_eq_true _
  simp only [hrawSideB, ↓reduceIte]
  have hpure0 : (pure (0 : UInt64) : SolanaM UInt64) s = .ok 0 s := rfl
  rw [bind_ok hpure0]
  have hmargin : pvComputeMarginWithAdlFloor 0
      (s.readU64 (dataPtr mktCur +
        (if (s.readU8 (lp + LegOff.side) == SIDE_LONG) = true then MktOff.oiLong else MktOff.oiShort)))
      (s.readU64 (dataPtr mktCur +
        (if (s.readU8 (lp + LegOff.side) == SIDE_LONG) = true then MktOff.rawBasisLong
         else MktOff.rawBasisShort)))
      (s.readU64 (dataPtr mktCur + MktOff.markPrice))
      (s.readU64 (dataPtr mktCur + MktOff.mmBps))
      (s.readU64 (dataPtr mktCur + MktOff.minMm)) s = .ok 0 s := by
    unfold pvComputeMarginWithAdlFloor
    simp
  rw [bind_ok hmargin]
  have hexp : (if (s.readU64 (lp + LegOff.rawBasis) > 0 &&
      (0 : UInt64) < s.readU64 (dataPtr mktCur + MktOff.minMm)) then
      s.readU64 (dataPtr mktCur + MktOff.minMm) else 0) = 0 := by
    rw [hrawB]
    simp
  simp only [hexp]
  rw [bind_ok hcacheL]
  have hcacheOk : SolanaM.require (s.readU64 (lp + LegOff.cachedMm) == 0)
      PErr.stalePortfolioLeg s = .ok () s := by
    apply require_succeeds
    rw [hcache]
    exact beq_self_eq_true _
  rw [bind_ok hcacheOk]
  rfl

private theorem legLaxOkGen {mktCur lp perc curSlot effRaw expMm0 : UInt64} {s : SvmState}
    {mode : UInt8}
    (hnd : s.mem mktCur = ABI.nonDupMarker)
    (hkey : readPubkey s (keyPtr mktCur) = readPubkey s (lp + LegOff.market))
    (hown : readPubkey s (ownerPtr mktCur) = readPubkey s perc)
    (hlen : s.readU64 (mktCur + ABI.accDataLenOffset) = MktOff.size)
    (hmag : s.readU32 (dataPtr mktCur + MktOff.magic) = MAGIC_MARKET)
    (hk : s.readU64 (lp + LegOff.entryK) =
      s.readU64 (dataPtr mktCur +
        (if (s.readU8 (lp + LegOff.side) == SIDE_LONG) = true then MktOff.kLong else MktOff.kShort)))
    (hlax : (mode == 1 || (mode == 2 &&
      s.readU8 (dataPtr mktCur + MktOff.status) == STATUS_ACTIVE)) = false)
    (hstale : s.readU64 (dataPtr mktCur + MktOff.lastOracleSlot) ≠ curSlot)
    (hrawSidePos : 0 < (s.readU64 (dataPtr mktCur +
      (if (s.readU8 (lp + LegOff.side) == SIDE_LONG) = true then MktOff.rawBasisLong
       else MktOff.rawBasisShort))).toNat)
    (_hoiPos : 0 < (s.readU64 (dataPtr mktCur +
      (if (s.readU8 (lp + LegOff.side) == SIDE_LONG) = true then MktOff.oiLong
       else MktOff.oiShort))).toNat)
    (hEff : (if (s.readU64 (dataPtr mktCur +
        (if (s.readU8 (lp + LegOff.side) == SIDE_LONG) = true then MktOff.rawBasisLong
         else MktOff.rawBasisShort)) == 0) then pure 0
      else if (s.readU64 (dataPtr mktCur +
        (if (s.readU8 (lp + LegOff.side) == SIDE_LONG) = true then MktOff.oiLong
         else MktOff.oiShort)) >= s.readU64 (dataPtr mktCur +
        (if (s.readU8 (lp + LegOff.side) == SIDE_LONG) = true then MktOff.rawBasisLong
         else MktOff.rawBasisShort))) then pure (s.readU64 (lp + LegOff.rawBasis))
      else Math.mulDiv64Ceil (s.readU64 (lp + LegOff.rawBasis)) (s.readU64 (dataPtr mktCur +
        (if (s.readU8 (lp + LegOff.side) == SIDE_LONG) = true then MktOff.oiLong
         else MktOff.oiShort))) (s.readU64 (dataPtr mktCur +
        (if (s.readU8 (lp + LegOff.side) == SIDE_LONG) = true then MktOff.rawBasisLong
         else MktOff.rawBasisShort))) : SolanaM UInt64) s = .ok effRaw s)
    (hMm : pvComputeMarginWithAdlFloor effRaw
      (s.readU64 (dataPtr mktCur +
        (if (s.readU8 (lp + LegOff.side) == SIDE_LONG) = true then MktOff.oiLong else MktOff.oiShort)))
      (s.readU64 (dataPtr mktCur +
        (if (s.readU8 (lp + LegOff.side) == SIDE_LONG) = true then MktOff.rawBasisLong
         else MktOff.rawBasisShort)))
      (s.readU64 (dataPtr mktCur + MktOff.markPrice))
      (s.readU64 (dataPtr mktCur + MktOff.mmBps))
      (s.readU64 (dataPtr mktCur + MktOff.minMm)) s = .ok expMm0 s)
    (hCached : s.readU64 (lp + LegOff.cachedMm) =
      (if (s.readU64 (lp + LegOff.rawBasis) > 0 &&
          expMm0 < s.readU64 (dataPtr mktCur + MktOff.minMm))
        then s.readU64 (dataPtr mktCur + MktOff.minMm) else expMm0)) :
    verifyLegMarketEntryKLoop mktCur lp perc curSlot 1 mode s = .ok () s := by
  have hbne : (s.readU64 (dataPtr mktCur + MktOff.lastOracleSlot) != curSlot) = true := by
    rw [bne_iff_ne]
    exact hstale
  have hnd8 : s.readU8 mktCur = ABI.nonDupMarker := hnd
  have h1 : PercolatorVault.requireNonDup mktCur s = .ok () s := by
    unfold PercolatorVault.requireNonDup
    rw [bind_ok_iff]
    refine ⟨s.readU8 mktCur, s, rfl, ?_⟩
    apply require_succeeds
    rw [hnd8]
    exact beq_self_eq_true _
  have h2 : pubkeyEq (keyPtr mktCur) (lp + LegOff.market) s =
      .ok (decide (readPubkey s (keyPtr mktCur) = readPubkey s (lp + LegOff.market))) s :=
    (pubkeyEq_ok_iff _ _ _ s s).mpr ⟨rfl, rfl⟩
  have h3 : pubkeyEq (ownerPtr mktCur) perc s =
      .ok (decide (readPubkey s (ownerPtr mktCur) = readPubkey s perc)) s :=
    (pubkeyEq_ok_iff _ _ _ s s).mpr ⟨rfl, rfl⟩
  have h4 : AccountView.dataLen mktCur s = .ok (s.readU64 (mktCur + ABI.accDataLenOffset)) s := rfl
  have h5 : loadU32 (dataPtr mktCur) MktOff.magic s =
      .ok (s.readU32 (dataPtr mktCur + MktOff.magic)) s := rfl
  have h6 : loadU8 lp LegOff.side s = .ok (s.readU8 (lp + LegOff.side)) s := rfl
  have h7 : loadU64 lp LegOff.entryK s = .ok (s.readU64 (lp + LegOff.entryK)) s := rfl
  have h8 : loadU64 (dataPtr mktCur) MktOff.lastOracleSlot s =
      .ok (s.readU64 (dataPtr mktCur + MktOff.lastOracleSlot)) s := rfl
  have h9 : loadU8 (dataPtr mktCur) MktOff.status s =
      .ok (s.readU8 (dataPtr mktCur + MktOff.status)) s := rfl
  have hpost : loadU8 lp LegOff.postOracle s = .ok (s.readU8 (lp + LegOff.postOracle)) s := rfl
  have hraw : loadU64 lp LegOff.rawBasis s = .ok (s.readU64 (lp + LegOff.rawBasis)) s := rfl
  have hmark : loadU64 (dataPtr mktCur) MktOff.markPrice s =
      .ok (s.readU64 (dataPtr mktCur + MktOff.markPrice)) s := rfl
  have hmm : loadU64 (dataPtr mktCur) MktOff.mmBps s =
      .ok (s.readU64 (dataPtr mktCur + MktOff.mmBps)) s := rfl
  have hmin : loadU64 (dataPtr mktCur) MktOff.minMm s =
      .ok (s.readU64 (dataPtr mktCur + MktOff.minMm)) s := rfl
  have hcacheL : loadU64 lp LegOff.cachedMm s = .ok (s.readU64 (lp + LegOff.cachedMm)) s := rfl
  unfold verifyLegMarketEntryKLoop
  simp only [show ((1 : UInt64) > 0) = true from by decide, ↓reduceDIte]
  rw [bind_ok h1, bind_ok h2, hkey]
  simp only [decide_eq_true_eq, ↓reduceIte]
  rw [bind_ok h3, hown]
  rw [bind_ok (require_succeeds _ _ s (by simp)), bind_ok h4]
  have hlenOk : SolanaM.require (s.readU64 (mktCur + ABI.accDataLenOffset) == MktOff.size)
      Err.invalidAccountData s = .ok () s := by
    apply require_succeeds
    rw [hlen]
    exact beq_self_eq_true _
  rw [bind_ok hlenOk, bind_ok h5]
  have hmagOk : SolanaM.require (s.readU32 (dataPtr mktCur + MktOff.magic) == MAGIC_MARKET)
      PErr.invalidMagic s = .ok () s := by
    apply require_succeeds
    rw [hmag]
    exact beq_self_eq_true _
  rw [bind_ok hmagOk, bind_ok h6]
  have h10 : loadU64 (dataPtr mktCur)
      (if (s.readU8 (lp + LegOff.side) == SIDE_LONG) = true then MktOff.kLong else MktOff.kShort) s =
      .ok (s.readU64 (dataPtr mktCur +
        (if (s.readU8 (lp + LegOff.side) == SIDE_LONG) = true then MktOff.kLong else MktOff.kShort))) s := rfl
  rw [bind_ok h10, bind_ok h7]
  have hkOk : SolanaM.require (s.readU64 (lp + LegOff.entryK) ==
      s.readU64 (dataPtr mktCur +
        (if (s.readU8 (lp + LegOff.side) == SIDE_LONG) = true then MktOff.kLong else MktOff.kShort)))
      PErr.stalePortfolioLeg s = .ok () s := by
    apply require_succeeds
    rw [hk]
    exact beq_self_eq_true _
  rw [bind_ok hkOk, bind_ok h8, bind_ok h9]
  simp only [hlax, Bool.false_eq_true, ↓reduceIte]
  rw [bind_ok hpost]
  have hcond : (s.readU64 (dataPtr mktCur + MktOff.lastOracleSlot) != curSlot ||
      s.readU8 (lp + LegOff.postOracle) == 1) = true := by
    rw [hbne]
    rfl
  rw [bind_ok (require_succeeds _ _ s hcond), bind_ok hraw]
  have h11 : loadU64 (dataPtr mktCur)
      (if (s.readU8 (lp + LegOff.side) == SIDE_LONG) = true then MktOff.oiLong else MktOff.oiShort) s =
      .ok (s.readU64 (dataPtr mktCur +
        (if (s.readU8 (lp + LegOff.side) == SIDE_LONG) = true then MktOff.oiLong else MktOff.oiShort))) s := rfl
  have h12 : loadU64 (dataPtr mktCur)
      (if (s.readU8 (lp + LegOff.side) == SIDE_LONG) = true then MktOff.rawBasisLong
       else MktOff.rawBasisShort) s =
      .ok (s.readU64 (dataPtr mktCur +
        (if (s.readU8 (lp + LegOff.side) == SIDE_LONG) = true then MktOff.rawBasisLong
         else MktOff.rawBasisShort))) s := rfl
  rw [bind_ok h11, bind_ok h12, bind_ok hmark, bind_ok hmm, bind_ok hmin]
  have hrawNe : (s.readU64 (dataPtr mktCur +
      (if (s.readU8 (lp + LegOff.side) == SIDE_LONG) = true then MktOff.rawBasisLong
       else MktOff.rawBasisShort)) == 0) = false := by
    apply beq_eq_false_iff_ne.mpr
    intro hz
    rw [hz] at hrawSidePos
    simp at hrawSidePos
  simp only [hrawNe, Bool.false_eq_true, ↓reduceIte] at hEff ⊢
  have hcacheOk : SolanaM.require (s.readU64 (lp + LegOff.cachedMm) ==
      (if (s.readU64 (lp + LegOff.rawBasis) > 0 &&
          expMm0 < s.readU64 (dataPtr mktCur + MktOff.minMm))
        then s.readU64 (dataPtr mktCur + MktOff.minMm) else expMm0))
      PErr.stalePortfolioLeg s = .ok () s := by
    apply require_succeeds
    rw [hCached]
    exact beq_self_eq_true _
  by_cases hge : s.readU64 (dataPtr mktCur +
      (if (s.readU8 (lp + LegOff.side) == SIDE_LONG) = true then MktOff.oiLong
       else MktOff.oiShort)) >= s.readU64 (dataPtr mktCur +
      (if (s.readU8 (lp + LegOff.side) == SIDE_LONG) = true then MktOff.rawBasisLong
       else MktOff.rawBasisShort))
  · simp only [hge, ↓reduceIte] at hEff ⊢
    rw [bind_ok hEff, bind_ok hMm, bind_ok hcacheL, bind_ok hcacheOk]
    rfl
  · simp only [hge, ↓reduceIte] at hEff ⊢
    rw [bind_ok hEff, bind_ok hMm, bind_ok hcacheL, bind_ok hcacheOk]
    rfl

theorem verifyLeg_mode1_rejects_stale {mktCur lp perc curSlot : UInt64} {s : SvmState}
    (hnd : s.mem mktCur = ABI.nonDupMarker)
    (hkey : readPubkey s (keyPtr mktCur) = readPubkey s (lp + LegOff.market))
    (hown : readPubkey s (ownerPtr mktCur) = readPubkey s perc)
    (hlen : s.readU64 (mktCur + ABI.accDataLenOffset) = MktOff.size)
    (hmag : s.readU32 (dataPtr mktCur + MktOff.magic) = MAGIC_MARKET)
    (hk : s.readU64 (lp + LegOff.entryK) =
      s.readU64 (dataPtr mktCur +
        (if (s.readU8 (lp + LegOff.side) == SIDE_LONG) = true then MktOff.kLong else MktOff.kShort)))
    (hstale : s.readU64 (dataPtr mktCur + MktOff.lastOracleSlot) ≠ curSlot) :
    verifyLegMarketEntryKLoop mktCur lp perc curSlot 1 1 s = .err PErr.oracleStale s :=
  legStrictErr hnd hkey hown hlen hmag hk (by
    have h1 : ((1 : UInt8) == 1) = true := by decide
    rw [h1]
    rfl) hstale

theorem verifyLeg_mode2_active_rejects_stale {mktCur lp perc curSlot : UInt64} {s : SvmState}
    (hnd : s.mem mktCur = ABI.nonDupMarker)
    (hkey : readPubkey s (keyPtr mktCur) = readPubkey s (lp + LegOff.market))
    (hown : readPubkey s (ownerPtr mktCur) = readPubkey s perc)
    (hlen : s.readU64 (mktCur + ABI.accDataLenOffset) = MktOff.size)
    (hmag : s.readU32 (dataPtr mktCur + MktOff.magic) = MAGIC_MARKET)
    (hk : s.readU64 (lp + LegOff.entryK) =
      s.readU64 (dataPtr mktCur +
        (if (s.readU8 (lp + LegOff.side) == SIDE_LONG) = true then MktOff.kLong else MktOff.kShort)))
    (hact : s.readU8 (dataPtr mktCur + MktOff.status) = STATUS_ACTIVE)
    (hstale : s.readU64 (dataPtr mktCur + MktOff.lastOracleSlot) ≠ curSlot) :
    verifyLegMarketEntryKLoop mktCur lp perc curSlot 1 2 s = .err PErr.oracleStale s :=
  legStrictErr hnd hkey hown hlen hmag hk (by
    have h1 : ((2 : UInt8) == 1) = false := by decide
    have h2 : ((2 : UInt8) == 2) = true := by decide
    have h3 : (s.readU8 (dataPtr mktCur + MktOff.status) == STATUS_ACTIVE) = true :=
      beq_iff_eq.mpr hact
    rw [h1, h2, h3]
    rfl) hstale

theorem verifyLeg_mode2_winddown_allows_stale {mktCur lp perc curSlot : UInt64} {s : SvmState}
    (hnd : s.mem mktCur = ABI.nonDupMarker)
    (hkey : readPubkey s (keyPtr mktCur) = readPubkey s (lp + LegOff.market))
    (hown : readPubkey s (ownerPtr mktCur) = readPubkey s perc)
    (hlen : s.readU64 (mktCur + ABI.accDataLenOffset) = MktOff.size)
    (hmag : s.readU32 (dataPtr mktCur + MktOff.magic) = MAGIC_MARKET)
    (hk : s.readU64 (lp + LegOff.entryK) =
      s.readU64 (dataPtr mktCur +
        (if (s.readU8 (lp + LegOff.side) == SIDE_LONG) = true then MktOff.kLong else MktOff.kShort)))
    (hwind : s.readU8 (dataPtr mktCur + MktOff.status) ≠ STATUS_ACTIVE)
    (hstale : s.readU64 (dataPtr mktCur + MktOff.lastOracleSlot) ≠ curSlot)
    (hrawSide : s.readU64 (dataPtr mktCur +
      (if (s.readU8 (lp + LegOff.side) == SIDE_LONG) = true then MktOff.rawBasisLong
       else MktOff.rawBasisShort)) = 0)
    (hrawB : s.readU64 (lp + LegOff.rawBasis) = 0)
    (hcache : s.readU64 (lp + LegOff.cachedMm) = 0) :
    verifyLegMarketEntryKLoop mktCur lp perc curSlot 1 2 s = .ok () s :=
  legLaxOk hnd hkey hown hlen hmag hk (by
    have h1 : ((2 : UInt8) == 1) = false := by decide
    have h2 : ((2 : UInt8) == 2) = true := by decide
    have h3 : (s.readU8 (dataPtr mktCur + MktOff.status) == STATUS_ACTIVE) = false :=
      beq_eq_false_iff_ne.mpr hwind
    rw [h1, h2, h3]
    rfl) hstale hrawSide hrawB hcache

theorem verifyLeg_mode0_allows_stale {mktCur lp perc curSlot : UInt64} {s : SvmState}
    (hnd : s.mem mktCur = ABI.nonDupMarker)
    (hkey : readPubkey s (keyPtr mktCur) = readPubkey s (lp + LegOff.market))
    (hown : readPubkey s (ownerPtr mktCur) = readPubkey s perc)
    (hlen : s.readU64 (mktCur + ABI.accDataLenOffset) = MktOff.size)
    (hmag : s.readU32 (dataPtr mktCur + MktOff.magic) = MAGIC_MARKET)
    (hk : s.readU64 (lp + LegOff.entryK) =
      s.readU64 (dataPtr mktCur +
        (if (s.readU8 (lp + LegOff.side) == SIDE_LONG) = true then MktOff.kLong else MktOff.kShort)))
    (hstale : s.readU64 (dataPtr mktCur + MktOff.lastOracleSlot) ≠ curSlot)
    (hrawSide : s.readU64 (dataPtr mktCur +
      (if (s.readU8 (lp + LegOff.side) == SIDE_LONG) = true then MktOff.rawBasisLong
       else MktOff.rawBasisShort)) = 0)
    (hrawB : s.readU64 (lp + LegOff.rawBasis) = 0)
    (hcache : s.readU64 (lp + LegOff.cachedMm) = 0) :
    verifyLegMarketEntryKLoop mktCur lp perc curSlot 1 0 s = .ok () s :=
  legLaxOk hnd hkey hown hlen hmag hk (by
    have h1 : ((0 : UInt8) == 1) = false := by decide
    have h2 : ((0 : UInt8) == 2) = false := by decide
    rw [h1, h2]
    rfl) hstale hrawSide hrawB hcache

theorem verifyLeg_mode2_winddown_allows_stale_gen {mktCur lp perc curSlot effRaw expMm0 : UInt64}
    {s : SvmState}
    (hnd : s.mem mktCur = ABI.nonDupMarker)
    (hkey : readPubkey s (keyPtr mktCur) = readPubkey s (lp + LegOff.market))
    (hown : readPubkey s (ownerPtr mktCur) = readPubkey s perc)
    (hlen : s.readU64 (mktCur + ABI.accDataLenOffset) = MktOff.size)
    (hmag : s.readU32 (dataPtr mktCur + MktOff.magic) = MAGIC_MARKET)
    (hk : s.readU64 (lp + LegOff.entryK) =
      s.readU64 (dataPtr mktCur +
        (if (s.readU8 (lp + LegOff.side) == SIDE_LONG) = true then MktOff.kLong else MktOff.kShort)))
    (hwind : s.readU8 (dataPtr mktCur + MktOff.status) ≠ STATUS_ACTIVE)
    (hstale : s.readU64 (dataPtr mktCur + MktOff.lastOracleSlot) ≠ curSlot)
    (hrawSidePos : 0 < (s.readU64 (dataPtr mktCur +
      (if (s.readU8 (lp + LegOff.side) == SIDE_LONG) = true then MktOff.rawBasisLong
       else MktOff.rawBasisShort))).toNat)
    (hoiPos : 0 < (s.readU64 (dataPtr mktCur +
      (if (s.readU8 (lp + LegOff.side) == SIDE_LONG) = true then MktOff.oiLong
       else MktOff.oiShort))).toNat)
    (hEff : (if (s.readU64 (dataPtr mktCur +
        (if (s.readU8 (lp + LegOff.side) == SIDE_LONG) = true then MktOff.rawBasisLong
         else MktOff.rawBasisShort)) == 0) then pure 0
      else if (s.readU64 (dataPtr mktCur +
        (if (s.readU8 (lp + LegOff.side) == SIDE_LONG) = true then MktOff.oiLong
         else MktOff.oiShort)) >= s.readU64 (dataPtr mktCur +
        (if (s.readU8 (lp + LegOff.side) == SIDE_LONG) = true then MktOff.rawBasisLong
         else MktOff.rawBasisShort))) then pure (s.readU64 (lp + LegOff.rawBasis))
      else Math.mulDiv64Ceil (s.readU64 (lp + LegOff.rawBasis)) (s.readU64 (dataPtr mktCur +
        (if (s.readU8 (lp + LegOff.side) == SIDE_LONG) = true then MktOff.oiLong
         else MktOff.oiShort))) (s.readU64 (dataPtr mktCur +
        (if (s.readU8 (lp + LegOff.side) == SIDE_LONG) = true then MktOff.rawBasisLong
         else MktOff.rawBasisShort))) : SolanaM UInt64) s = .ok effRaw s)
    (hMm : pvComputeMarginWithAdlFloor effRaw
      (s.readU64 (dataPtr mktCur +
        (if (s.readU8 (lp + LegOff.side) == SIDE_LONG) = true then MktOff.oiLong else MktOff.oiShort)))
      (s.readU64 (dataPtr mktCur +
        (if (s.readU8 (lp + LegOff.side) == SIDE_LONG) = true then MktOff.rawBasisLong
         else MktOff.rawBasisShort)))
      (s.readU64 (dataPtr mktCur + MktOff.markPrice))
      (s.readU64 (dataPtr mktCur + MktOff.mmBps))
      (s.readU64 (dataPtr mktCur + MktOff.minMm)) s = .ok expMm0 s)
    (hCached : s.readU64 (lp + LegOff.cachedMm) =
      (if (s.readU64 (lp + LegOff.rawBasis) > 0 &&
          expMm0 < s.readU64 (dataPtr mktCur + MktOff.minMm))
        then s.readU64 (dataPtr mktCur + MktOff.minMm) else expMm0)) :
    verifyLegMarketEntryKLoop mktCur lp perc curSlot 1 2 s = .ok () s :=
  legLaxOkGen hnd hkey hown hlen hmag hk (by
    have h1 : ((2 : UInt8) == 1) = false := by decide
    have h2 : ((2 : UInt8) == 2) = true := by decide
    have h3 : (s.readU8 (dataPtr mktCur + MktOff.status) == STATUS_ACTIVE) = false :=
      beq_eq_false_iff_ne.mpr hwind
    rw [h1, h2, h3]
    rfl) hstale hrawSidePos hoiPos hEff hMm hCached

theorem verifyLeg_mode0_allows_stale_gen {mktCur lp perc curSlot effRaw expMm0 : UInt64}
    {s : SvmState}
    (hnd : s.mem mktCur = ABI.nonDupMarker)
    (hkey : readPubkey s (keyPtr mktCur) = readPubkey s (lp + LegOff.market))
    (hown : readPubkey s (ownerPtr mktCur) = readPubkey s perc)
    (hlen : s.readU64 (mktCur + ABI.accDataLenOffset) = MktOff.size)
    (hmag : s.readU32 (dataPtr mktCur + MktOff.magic) = MAGIC_MARKET)
    (hk : s.readU64 (lp + LegOff.entryK) =
      s.readU64 (dataPtr mktCur +
        (if (s.readU8 (lp + LegOff.side) == SIDE_LONG) = true then MktOff.kLong else MktOff.kShort)))
    (hstale : s.readU64 (dataPtr mktCur + MktOff.lastOracleSlot) ≠ curSlot)
    (hrawSidePos : 0 < (s.readU64 (dataPtr mktCur +
      (if (s.readU8 (lp + LegOff.side) == SIDE_LONG) = true then MktOff.rawBasisLong
       else MktOff.rawBasisShort))).toNat)
    (hoiPos : 0 < (s.readU64 (dataPtr mktCur +
      (if (s.readU8 (lp + LegOff.side) == SIDE_LONG) = true then MktOff.oiLong
       else MktOff.oiShort))).toNat)
    (hEff : (if (s.readU64 (dataPtr mktCur +
        (if (s.readU8 (lp + LegOff.side) == SIDE_LONG) = true then MktOff.rawBasisLong
         else MktOff.rawBasisShort)) == 0) then pure 0
      else if (s.readU64 (dataPtr mktCur +
        (if (s.readU8 (lp + LegOff.side) == SIDE_LONG) = true then MktOff.oiLong
         else MktOff.oiShort)) >= s.readU64 (dataPtr mktCur +
        (if (s.readU8 (lp + LegOff.side) == SIDE_LONG) = true then MktOff.rawBasisLong
         else MktOff.rawBasisShort))) then pure (s.readU64 (lp + LegOff.rawBasis))
      else Math.mulDiv64Ceil (s.readU64 (lp + LegOff.rawBasis)) (s.readU64 (dataPtr mktCur +
        (if (s.readU8 (lp + LegOff.side) == SIDE_LONG) = true then MktOff.oiLong
         else MktOff.oiShort))) (s.readU64 (dataPtr mktCur +
        (if (s.readU8 (lp + LegOff.side) == SIDE_LONG) = true then MktOff.rawBasisLong
         else MktOff.rawBasisShort))) : SolanaM UInt64) s = .ok effRaw s)
    (hMm : pvComputeMarginWithAdlFloor effRaw
      (s.readU64 (dataPtr mktCur +
        (if (s.readU8 (lp + LegOff.side) == SIDE_LONG) = true then MktOff.oiLong else MktOff.oiShort)))
      (s.readU64 (dataPtr mktCur +
        (if (s.readU8 (lp + LegOff.side) == SIDE_LONG) = true then MktOff.rawBasisLong
         else MktOff.rawBasisShort)))
      (s.readU64 (dataPtr mktCur + MktOff.markPrice))
      (s.readU64 (dataPtr mktCur + MktOff.mmBps))
      (s.readU64 (dataPtr mktCur + MktOff.minMm)) s = .ok expMm0 s)
    (hCached : s.readU64 (lp + LegOff.cachedMm) =
      (if (s.readU64 (lp + LegOff.rawBasis) > 0 &&
          expMm0 < s.readU64 (dataPtr mktCur + MktOff.minMm))
        then s.readU64 (dataPtr mktCur + MktOff.minMm) else expMm0)) :
    verifyLegMarketEntryKLoop mktCur lp perc curSlot 1 0 s = .ok () s :=
  legLaxOkGen hnd hkey hown hlen hmag hk (by
    have h1 : ((0 : UInt8) == 1) = false := by decide
    have h2 : ((0 : UInt8) == 2) = false := by decide
    rw [h1, h2]
    rfl) hstale hrawSidePos hoiPos hEff hMm hCached

theorem op7_full_preconditions_and_ungriefability {input : Ptr} {s t : SvmState}
    (hSp : 8 ≤ s.stackSp.toNat)
    (h : handleRequestVaultAmmExit input s = .ok () t) :
    ∃ (vault vaultPfl vaultAuthPda matcherProg ammCtx : AccountView) (n : UInt64)
      (ix : LeanSVM.ByteSlice) (progId : Ptr),
      Input.parseIxOnly input s = .ok (n, vault, ix, progId) s ∧
      AccountView.nextCursor vault s = .ok vaultPfl s ∧
      s.readU64 (dataPtr vault + PvOff.totalShares) > 0 ∧
      s.readU64 (dataPtr vault + PvOff.totalPendingShares) > 0 ∧
      s.readU64 (dataPtr vault + PvOff.totalPendingShares) ≤
        s.readU64 (dataPtr vault + PvOff.totalShares) ∧
      (∃ (pendVal : UInt64) (s₁ : SvmState),
        Math.mulDiv64 (s.readU64 (dataPtr vault + PvOff.totalPendingShares))
          (s.readU64 (dataPtr vaultPfl + PflOff.capital) +
            s.readU64 (dataPtr vaultPfl + PflOff.totalLockedMm))
          (s.readU64 (dataPtr vault + PvOff.totalShares)) s = .ok pendVal s₁ ∧
        pendVal.toNat = (s.readU64 (dataPtr vault + PvOff.totalPendingShares)).toNat *
          ((s.readU64 (dataPtr vaultPfl + PflOff.capital)).toNat +
            (s.readU64 (dataPtr vaultPfl + PflOff.totalLockedMm)).toNat) /
          (s.readU64 (dataPtr vault + PvOff.totalShares)).toNat ∧
        (s.readU64 (dataPtr vaultPfl + PflOff.capital)).toNat +
          (s.readU64 (dataPtr vaultPfl + PflOff.totalLockedMm)).toNat < 2 ^ 64 ∧
        (pendVal >
          s.readU64 (dataPtr vaultPfl + PflOff.capital) ∨
        (s.readU64 (dataPtr vaultPfl + PflOff.totalIm) > 0 ∧
          s.readU64 (dataPtr vaultPfl + PflOff.totalIm) >
            (if s.readU64 (dataPtr vaultPfl + PflOff.capital) +
                s.readU64 (dataPtr vaultPfl + PflOff.totalLockedMm) ≥ pendVal then
              s.readU64 (dataPtr vaultPfl + PflOff.capital) +
                s.readU64 (dataPtr vaultPfl + PflOff.totalLockedMm) - pendVal
            else 0) / 5))) ∧
      readPubkey s (keyPtr matcherProg) =
        readPubkey s (dataPtr vault + PvOff.allowedMatcherProg) ∧
      readPubkey s (keyPtr vaultPfl) =
        readPubkey s (dataPtr vault + PvOff.vaultPortfolio) ∧
      readPubkey s (ownerPtr vaultPfl) =
        readPubkey s (dataPtr vault + PvOff.percProg) ∧
      s.readU64 (vaultPfl + ABI.accDataLenOffset) = PflOff.size ∧
      s.readU32 (dataPtr vaultPfl + PflOff.magic) = MAGIC_PORTFOLIO ∧
      readPubkey s (dataPtr vaultPfl + PflOff.owner) =
        readPubkey s (keyPtr vaultAuthPda) ∧
      readPubkey s (ownerPtr ammCtx) =
        readPubkey s (dataPtr vault + PvOff.allowedMatcherProg) ∧
      s.readU8 (ammCtx + ABI.accIsWritableOffset) ≠ 0 := by
  unfold handleRequestVaultAmmExit at h
  svm_symexec h using [checkPvVault, PercolatorVault.requireNonDup]
  have htot : (s.readU64 (dataPtr vaultPfl + PflOff.capital) +
      s.readU64 (dataPtr vaultPfl + PflOff.totalLockedMm)).toNat =
      (s.readU64 (dataPtr vaultPfl + PflOff.capital)).toNat +
        (s.readU64 (dataPtr vaultPfl + PflOff.totalLockedMm)).toNat := by
    rw [UInt64.toNat_add]
    exact Nat.mod_eq_of_lt hadd
  have hval : pendVal.toNat =
      (s.readU64 (dataPtr vault + PvOff.totalPendingShares)).toNat *
        ((s.readU64 (dataPtr vaultPfl + PflOff.capital)).toNat +
          (s.readU64 (dataPtr vaultPfl + PflOff.totalLockedMm)).toNat) /
        (s.readU64 (dataPtr vault + PvOff.totalShares)).toNat := by
    rw [← htot]
    exact hmulDiv_2
  exact ⟨vault, vaultPfl, vaultAuthPda, matcherProg, ammCtx, n, _, progId, hparse,
    hcursor, hreq_17.1.1, hreq_17.1.2,
    hreq_17.2, ⟨pendVal, s₁, hmulDiv, hval, hadd, hreq_18⟩, hreq_9, hreq_10, hreq_11,
    hreq_12, hreq_13, hreq_14, hreq_15, hreq_16⟩

theorem op8_full_preconditions_and_symmetric_ungriefability {input : Ptr} {s t : SvmState}
    (hSp : 8 ≤ s.stackSp.toNat)
    (h : handleCancelVaultAmmExit input s = .ok () t) :
    ∃ (vault vaultPfl vaultAuthPda matcherProg ammCtx : AccountView) (n : UInt64)
      (ix : LeanSVM.ByteSlice) (progId : Ptr),
      Input.parseIxOnly input s = .ok (n, vault, ix, progId) s ∧
      AccountView.nextCursor vault s = .ok vaultPfl s ∧
      (s.readU64 (dataPtr vault + PvOff.totalPendingShares) = 0 ∨
        (s.readU64 (dataPtr vault + PvOff.totalShares) > 0 ∧
          s.readU64 (dataPtr vault + PvOff.totalPendingShares) ≤
            s.readU64 (dataPtr vault + PvOff.totalShares) ∧
          (∃ (pendVal : UInt64) (s₁ : SvmState),
            Math.mulDiv64 (s.readU64 (dataPtr vault + PvOff.totalPendingShares))
              (s.readU64 (dataPtr vaultPfl + PflOff.capital) +
                s.readU64 (dataPtr vaultPfl + PflOff.totalLockedMm))
              (s.readU64 (dataPtr vault + PvOff.totalShares)) s = .ok pendVal s₁ ∧
            pendVal.toNat = (s.readU64 (dataPtr vault + PvOff.totalPendingShares)).toNat *
              ((s.readU64 (dataPtr vaultPfl + PflOff.capital)).toNat +
                (s.readU64 (dataPtr vaultPfl + PflOff.totalLockedMm)).toNat) /
              (s.readU64 (dataPtr vault + PvOff.totalShares)).toNat ∧
            (s.readU64 (dataPtr vaultPfl + PflOff.capital)).toNat +
              (s.readU64 (dataPtr vaultPfl + PflOff.totalLockedMm)).toNat < 2 ^ 64 ∧
            pendVal ≤
              s.readU64 (dataPtr vaultPfl + PflOff.capital) ∧
            (s.readU64 (dataPtr vaultPfl + PflOff.totalIm) = 0 ∨
              s.readU64 (dataPtr vaultPfl + PflOff.totalIm) ≤
                (if s.readU64 (dataPtr vaultPfl + PflOff.capital) +
                    s.readU64 (dataPtr vaultPfl + PflOff.totalLockedMm) ≥ pendVal then
                  s.readU64 (dataPtr vaultPfl + PflOff.capital) +
                    s.readU64 (dataPtr vaultPfl + PflOff.totalLockedMm) - pendVal
                else 0) / 5)))) ∧
      readPubkey s (keyPtr matcherProg) =
        readPubkey s (dataPtr vault + PvOff.allowedMatcherProg) ∧
      readPubkey s (keyPtr vaultPfl) =
        readPubkey s (dataPtr vault + PvOff.vaultPortfolio) ∧
      readPubkey s (ownerPtr vaultPfl) =
        readPubkey s (dataPtr vault + PvOff.percProg) ∧
      s.readU64 (vaultPfl + ABI.accDataLenOffset) = PflOff.size ∧
      s.readU32 (dataPtr vaultPfl + PflOff.magic) = MAGIC_PORTFOLIO ∧
      readPubkey s (dataPtr vaultPfl + PflOff.owner) =
        readPubkey s (keyPtr vaultAuthPda) ∧
      readPubkey s (ownerPtr ammCtx) =
        readPubkey s (dataPtr vault + PvOff.allowedMatcherProg) ∧
      s.readU8 (ammCtx + ABI.accIsWritableOffset) ≠ 0 := by
  unfold handleCancelVaultAmmExit at h
  svm_symexec +split h using [checkPvVault, PercolatorVault.requireNonDup]
  · exact ⟨vault, vaultPfl, vaultAuthPda, matcherProg, ammCtx, n, _, progId, hparse,
      hcursor, Or.inl hc, hreq_9, hreq_10,
      hreq_11, hreq_12, hreq_13, hreq_14, hreq_15, hreq_16⟩
  · have h18 := hreq_18
    simp only [Bool.or_eq_false_iff, Bool.and_eq_false_iff, decide_eq_false_iff_not] at h18
    obtain ⟨hcap0, him0⟩ := h18
    have hcap : pendVal ≤ s.readU64 (dataPtr vaultPfl + PflOff.capital) :=
      UInt64.le_iff_toNat_le.mpr (Nat.le_of_not_gt fun hgt =>
        hcap0 (UInt64.lt_iff_toNat_lt.mpr hgt))
    have htot : (s.readU64 (dataPtr vaultPfl + PflOff.capital) +
        s.readU64 (dataPtr vaultPfl + PflOff.totalLockedMm)).toNat =
        (s.readU64 (dataPtr vaultPfl + PflOff.capital)).toNat +
          (s.readU64 (dataPtr vaultPfl + PflOff.totalLockedMm)).toNat := by
      rw [UInt64.toNat_add]
      exact Nat.mod_eq_of_lt hadd
    have hval : pendVal.toNat =
        (s.readU64 (dataPtr vault + PvOff.totalPendingShares)).toNat *
          ((s.readU64 (dataPtr vaultPfl + PflOff.capital)).toNat +
            (s.readU64 (dataPtr vaultPfl + PflOff.totalLockedMm)).toNat) /
          (s.readU64 (dataPtr vault + PvOff.totalShares)).toNat := by
      rw [← htot]
      exact hmulDiv_2
    refine ⟨vault, vaultPfl, vaultAuthPda, matcherProg, ammCtx, n, _, progId, hparse,
      hcursor, Or.inr ⟨hreq_17.1, hreq_17.2,
      ⟨pendVal, s₁, hmulDiv, hval, hadd, hcap, ?_⟩⟩, hreq_9, hreq_10, hreq_11, hreq_12,
      hreq_13, hreq_14, hreq_15, hreq_16⟩
    rcases him0 with hnz | hle
    · exact Or.inl (UInt64.toNat_inj.mp (Nat.eq_zero_of_not_pos fun hpos =>
        hnz (UInt64.lt_iff_toNat_lt.mpr hpos)))
    · exact Or.inr (UInt64.le_iff_toNat_le.mpr (Nat.le_of_not_gt fun hgt =>
        hle (UInt64.lt_iff_toNat_lt.mpr hgt)))

theorem op7_op8_mutually_exclusive {pendVal freeCap totIm remEq : UInt64} :
    ¬ ((pendVal > freeCap ∨ (totIm > 0 ∧ totIm > remEq / 5)) ∧
      (pendVal ≤ freeCap ∧ (totIm = 0 ∨ totIm ≤ remEq / 5))) := by
  rintro ⟨h7, h8⟩
  have h1 : pendVal.toNat > freeCap.toNat ∨
      (totIm.toNat > 0 ∧ totIm.toNat > (remEq / 5).toNat) := by
    rcases h7 with hgt | ⟨hpos, hgt⟩
    · exact Or.inl (UInt64.lt_iff_toNat_lt.mp hgt)
    · exact Or.inr ⟨UInt64.lt_iff_toNat_lt.mp hpos, by
        have hdiv : (remEq / 5).toNat = remEq.toNat / 5 := UInt64.toNat_div remEq 5
        rw [hdiv]
        exact UInt64.lt_iff_toNat_lt.mp hgt⟩
  have h2 : pendVal.toNat ≤ freeCap.toNat ∧
      (totIm.toNat = 0 ∨ totIm.toNat ≤ (remEq / 5).toNat) := by
    refine ⟨UInt64.le_iff_toNat_le.mp h8.1, ?_⟩
    rcases h8.2 with hz | hle
    · exact Or.inl (by simp [hz])
    · exact Or.inr (by
        have hdiv : (remEq / 5).toNat = remEq.toNat / 5 := UInt64.toNat_div remEq 5
        rw [hdiv]
        exact UInt64.le_iff_toNat_le.mp hle)
  rcases h1 with hgt | ⟨hpos, hgt⟩
  · omega
  · rcases h2.2 with hz | hle
    · omega
    · omega

theorem op7_op8_handlers_mutually_exclusive {input : Ptr} {s s1 s2 : SvmState}
    (hSp : 8 ≤ s.stackSp.toNat)
    (h7 : handleRequestVaultAmmExit input s = .ok () s1) :
    handleCancelVaultAmmExit input s ≠ .ok () s2 := by
  intro h8
  obtain ⟨vault7, vaultPfl7, _, _, _, n7, _, progId7, hparse7, hcursor7, _, hpend7, _,
    ⟨pendVal7, sA, hmul7, _, _, hgrief7⟩, _, _, _, _, _, _, _, _⟩ :=
    op7_full_preconditions_and_ungriefability hSp h7
  obtain ⟨vault8, vaultPfl8, _, _, _, n8, _, progId8, hparse8, hcursor8, hpend8,
    _, _, _, _, _, _, _, _⟩ :=
    op8_full_preconditions_and_symmetric_ungriefability hSp h8
  rw [hparse7] at hparse8
  cases hparse8
  rw [hcursor7] at hcursor8
  cases hcursor8
  rcases hpend8 with hzero | ⟨_, _, pendVal8, sB, hmul8, _, _, hcap8, him8⟩
  · rw [hzero] at hpend7
    exact absurd hpend7 (by simp)
  · rw [hmul7] at hmul8
    cases hmul8
    exact op7_op8_mutually_exclusive ⟨hgrief7, hcap8, him8⟩

theorem totalPending_request_add {oldPend reqShares newPend : UInt64} {s t : SvmState}
    (h : checkedAdd64 oldPend reqShares s = .ok newPend t) :
    newPend.toNat = oldPend.toNat + reqShares.toNat ∧
      oldPend.toNat + reqShares.toNat < 2 ^ 64 ∧ newPend = oldPend + reqShares ∧ t = s := by
  have h' := (checkedAdd64_ok_iff oldPend reqShares newPend s t).mp h
  exact ⟨h'.2.2.1, h'.1, h'.2.1, h'.2.2.2⟩

theorem totalPending_cancel_sub {curPend oldPend newPend : UInt64} {s t : SvmState}
    (h : checkedSub64 curPend oldPend Err.arithmeticOverflow s = .ok newPend t) :
    newPend.toNat = curPend.toNat - oldPend.toNat ∧
      oldPend.toNat ≤ curPend.toNat ∧ newPend = curPend - oldPend ∧ t = s := by
  have h' := (checkedSub64_ok_iff curPend oldPend Err.arithmeticOverflow newPend s t).mp h
  exact ⟨h'.2.2.1, h'.1, h'.2.1, h'.2.2.2⟩

theorem totalPending_withdraw_sub {curPend burnSh earlyPend newPend : UInt64} {s t : SvmState}
    (h : checkedSub64 curPend (if burnSh ≥ earlyPend then earlyPend else burnSh)
      Err.arithmeticOverflow s = .ok newPend t) :
    newPend.toNat = curPend.toNat -
        (if burnSh ≥ earlyPend then earlyPend else burnSh).toNat ∧
      (if burnSh ≥ earlyPend then earlyPend else burnSh).toNat ≤ curPend.toNat ∧
      newPend = curPend - (if burnSh ≥ earlyPend then earlyPend else burnSh) ∧ t = s ∧
      (if burnSh ≥ earlyPend then earlyPend else burnSh) ≤ earlyPend ∧
      (if burnSh ≥ earlyPend then earlyPend else burnSh) ≤ burnSh := by
  have h' := (checkedSub64_ok_iff curPend
    (if burnSh ≥ earlyPend then earlyPend else burnSh) Err.arithmeticOverflow newPend s t).mp h
  refine ⟨h'.2.2.1, h'.1, h'.2.1, h'.2.2.2, ?_, ?_⟩
  · split
    · exact UInt64.le_refl _
    · rename_i hge
      exact UInt64.le_iff_toNat_le.mpr (by
        have hle : burnSh.toNat ≤ earlyPend.toNat :=
          UInt64.le_iff_toNat_le.mp (Nat.le_of_not_ge hge)
        omega)
  · split
    · rename_i hge
      exact UInt64.le_iff_toNat_le.mpr (by
        have hle : earlyPend.toNat ≤ burnSh.toNat :=
          UInt64.le_iff_toNat_le.mp hge
        omega)
    · exact UInt64.le_refl _

theorem handleCancelWithdrawVault_totalPendingShares {input : Ptr} {s t : SvmState}
    (hSpLo : 40 < s.stackSp.toNat)
    (hSpHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hVaultSpan : ∀ (vault receipt owner : AccountView) (ix : LeanSVM.ByteSlice) (progId : Ptr),
      Input.parseStrict3 input PErr.aliasedAccounts s =
        .ok (vault, receipt, owner, ix, progId) s → SpanValid (dataPtr vault) PvOff.size)
    (hReceiptSpan : ∀ (vault receipt owner : AccountView) (ix : LeanSVM.ByteSlice) (progId : Ptr),
      Input.parseStrict3 input PErr.aliasedAccounts s =
        .ok (vault, receipt, owner, ix, progId) s → SpanValid (dataPtr receipt) PvRecOff.size)
    (hDisj : ∀ (vault receipt owner : AccountView) (ix : LeanSVM.ByteSlice) (progId : Ptr),
      Input.parseStrict3 input PErr.aliasedAccounts s =
        .ok (vault, receipt, owner, ix, progId) s →
        spansDisjoint (dataPtr vault) PvOff.size (dataPtr receipt) PvRecOff.size)
    (h : handleCancelWithdrawVault input s = .ok () t) :
    ∃ (vault receipt owner : AccountView) (ix : LeanSVM.ByteSlice) (progId : Ptr)
      (curSlot newPend : UInt64) (sC sW : SvmState),
      Input.parseStrict3 input PErr.aliasedAccounts s =
        .ok (vault, receipt, owner, ix, progId) s ∧
      PercolatorVault.getClockSlot s = .ok curSlot sC ∧
      checkedSub64 (s.readU64 (dataPtr vault + PvOff.totalPendingShares))
        (s.readU64 (dataPtr receipt + PvRecOff.pendingWithdrawShares))
        Err.arithmeticOverflow sC = .ok newPend sW ∧
      (SpanValid (dataPtr vault) PvOff.size →
        t.readU64 (dataPtr vault + PvOff.totalPendingShares) = newPend ∧
        newPend.toNat + (s.readU64 (dataPtr receipt +
          PvRecOff.pendingWithdrawShares)).toNat =
          (s.readU64 (dataPtr vault + PvOff.totalPendingShares)).toNat ∧
        (s.readU64 (dataPtr receipt + PvRecOff.pendingWithdrawShares)).toNat ≤
          (s.readU64 (dataPtr vault + PvOff.totalPendingShares)).toNat) := by
  unfold handleCancelWithdrawVault at h
  svm_symexec h using [checkPvVault]
  obtain ⟨curSlot, sC, hClk, h⟩ := (bind_ok_iff ..).mp h
  have ⟨hSlot, _, _, _, _⟩ := DoStep.do_getSlot_ok hSpLo hSpHi
    (Percolator.Verify.TypedVaultAmmRewards.pv_getClockSlot_eq _ _ _ hClk)
  svm_symexec h using [accruePvReceipt]
  have hvSpan : SpanValid (dataPtr vault) PvOff.size := hVaultSpan vault receipt owner _ progId hparse
  have hrSpan : SpanValid (dataPtr receipt) PvRecOff.size :=
    hReceiptSpan vault receipt owner _ progId hparse
  have e1 : sC.readU64 (dataPtr vault + PvOff.totalPendingShares) =
      s.readU64 (dataPtr vault + PvOff.totalPendingShares) := by
    have hNW : (dataPtr vault + PvOff.totalPendingShares).toNat + 8 ≤ 2 ^ 64 :=
      (hvSpan.field_noWrap (off := PvOff.totalPendingShares) (w := 8) (by decide)).2.1
    exact readU64_eq_of_memEqRange hNW fun x hx => by
      have h1 := (hvSpan.field_noWrap (off := PvOff.totalPendingShares) (w := 8) (by decide)).2.2
      have h2 : (dataPtr vault + PvOff.totalPendingShares).toNat ≤ x.toNat := hx.1
      have hxAcc : ¬ x.toNat < STACK_MEM_HI.toNat := by omega
      exact (DoStep.do_getSlot_ok hSpLo hSpHi
        (Percolator.Verify.TypedVaultAmmRewards.pv_getClockSlot_eq _ _ _ hClk)).2.2.2.1 x hxAcc
  have e2 : sC.readU64 (dataPtr receipt + PvRecOff.pendingWithdrawShares) =
      s.readU64 (dataPtr receipt + PvRecOff.pendingWithdrawShares) := by
    have hNW : (dataPtr receipt + PvRecOff.pendingWithdrawShares).toNat + 8 ≤ 2 ^ 64 :=
      (hrSpan.field_noWrap (off := PvRecOff.pendingWithdrawShares) (w := 8) (by decide)).2.1
    exact readU64_eq_of_memEqRange hNW fun x hx => by
      have h1 := (hrSpan.field_noWrap (off := PvRecOff.pendingWithdrawShares) (w := 8)
        (by decide)).2.2
      have h2 : (dataPtr receipt + PvRecOff.pendingWithdrawShares).toNat ≤ x.toNat := hx.1
      have hxAcc : ¬ x.toNat < STACK_MEM_HI.toNat := by omega
      exact (DoStep.do_getSlot_ok hSpLo hSpHi
        (Percolator.Verify.TypedVaultAmmRewards.pv_getClockSlot_eq _ _ _ hClk)).2.2.2.1 x hxAcc
  have hleS : (s.readU64 (dataPtr receipt + PvRecOff.pendingWithdrawShares)).toNat ≤
      (s.readU64 (dataPtr vault + PvOff.totalPendingShares)).toNat := by
    rw [← e1, ← e2]
    exact hsub
  have hsubOk : checkedSub64 (s.readU64 (dataPtr vault + PvOff.totalPendingShares))
      (s.readU64 (dataPtr receipt + PvRecOff.pendingWithdrawShares))
      Err.arithmeticOverflow sC =
      .ok (s.readU64 (dataPtr vault + PvOff.totalPendingShares) -
        s.readU64 (dataPtr receipt + PvRecOff.pendingWithdrawShares)) sC :=
    checkedSub64_succeeds _ _ _ _ hleS
  have hdisjVR : spansDisjoint (dataPtr vault) PvOff.size (dataPtr receipt) PvRecOff.size :=
    hDisj vault receipt owner _ progId hparse
  have hstore : t.readU64 (dataPtr vault + PvOff.totalPendingShares) =
      sC.readU64 (dataPtr vault + PvOff.totalPendingShares) -
        sC.readU64 (dataPtr receipt + PvRecOff.pendingWithdrawShares) := by
    have hNWv : (dataPtr vault + PvOff.totalPendingShares).toNat + 8 ≤ 2 ^ 64 :=
      (hvSpan.field_noWrap (off := PvOff.totalPendingShares) (w := 8) (by decide)).2.1
    have hNWr : ∀ off : UInt64, off.toNat + 8 ≤ PvRecOff.size.toNat →
        (dataPtr receipt + off).toNat + 8 ≤ 2 ^ 64 :=
      fun off hfit => (hrSpan.field_noWrap (off := off) (w := 8) hfit).2.1
    have hdisj8 : ∀ off : UInt64, off.toNat + 8 ≤ PvRecOff.size.toNat →
        spansDisjoint (dataPtr receipt + off) 8 (dataPtr vault + PvOff.totalPendingShares) 8 := by
      intro off hfit
      have hsub := spansDisjoint_sub_left (o1 := off) (w1 := 8) hrSpan hfit hdisjVR.symm
      exact (spansDisjoint_sub_left (o1 := PvOff.totalPendingShares) (w1 := 8) hvSpan
        (by decide) hsub.symm).symm
    have step : ∀ (st : SvmState) (off : UInt64) (v : UInt64),
        off.toNat + 8 ≤ PvRecOff.size.toNat →
        (st.writeU64 (dataPtr receipt + off) v).readU64
          (dataPtr vault + PvOff.totalPendingShares) =
          st.readU64 (dataPtr vault + PvOff.totalPendingShares) :=
      fun st off v hfit => readU64_writeU64_disjoint_span st _ _ _ (hNWr off hfit) hNWv
        (hdisj8 off hfit)
    rw [hsC₈, step sC₇ _ _ (by decide), hsC₇, step sC₆ _ _ (by decide), hsC₆,
      step sC₅ _ _ (by decide), hsC₅, step sC₄ _ _ (by decide), hsC₄,
      step sC₃ _ _ (by decide), hsC₃, step sC₂ _ _ (by decide), hsC₂,
      step sC₁ _ _ (by decide), hsC₁]
    exact SvmState.readU64_writeU64_same ..
  rw [e1, e2] at hstore
  have hnat := u64_sub_toNat_noWrap hleS
  refine ⟨vault, receipt, owner, _, progId, curSlot, _, sC, sC, hparse, hClk, hsubOk,
    fun _ => ⟨hstore, by omega, hleS⟩⟩

theorem handleRequestWithdrawVault_totalPendingShares {input : Ptr} {s t : SvmState}
    (hSpLo : 200 < s.stackSp.toNat)
    (hSpHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (h : handleRequestWithdrawVault input s = .ok () t) :
    ∃ (n : UInt64) (vault : AccountView) (ix : LeanSVM.ByteSlice) (progId receipt owner vaultPfl
      percProg mCtx : Ptr) (sC pre sNav sM : SvmState) (totCap nav capPayout : UInt64),
      Input.parseIxOnly input s = .ok (n, vault, ix, progId) s ∧
      vault.nextCursor s = .ok receipt s ∧ nextCursor receipt s = .ok owner s ∧
      nextCursor owner s = .ok vaultPfl s ∧ nextCursor vaultPfl s = .ok percProg s ∧
      Percolator.Verify.TypedVaultAmmRewards.pvNavCtx (n - 5) percProg sC = .ok mCtx pre ∧
      loadFreshPvNav vault.dataPtr vaultPfl percProg mCtx s.slot 2 pre =
        .ok (totCap, nav) sNav ∧
      (if totCap == 0 then (pure (0 : UInt64) : SolanaM UInt64) else
        Math.mulDiv64 (s.readU64 (ix.ptr + 1)) totCap
          (s.readU64 (vault.dataPtr + PvOff.totalShares))) sNav = .ok capPayout sM ∧
      checkedAdd64 (sM.readU64 (vault.dataPtr + PvOff.totalPendingShares))
        (s.readU64 (ix.ptr + 1)) sM =
        .ok (sM.readU64 (vault.dataPtr + PvOff.totalPendingShares) +
          s.readU64 (ix.ptr + 1)) sM ∧
      (SpanValid (dataPtr receipt) PvRecOff.size → SpanValid vault.dataPtr PvOff.size →
        spansDisjoint (dataPtr receipt) PvRecOff.size vault.dataPtr PvOff.size →
        t.readU64 (vault.dataPtr + PvOff.totalPendingShares) =
          sM.readU64 (vault.dataPtr + PvOff.totalPendingShares) + s.readU64 (ix.ptr + 1) ∧
        (sM.readU64 (vault.dataPtr + PvOff.totalPendingShares)).toNat +
          (s.readU64 (ix.ptr + 1)).toNat < 2 ^ 64) := by
  unfold handleRequestWithdrawVault at h
  svm_symexec h using [checkPvVault, PercolatorVault.requireNonDup]
  obtain ⟨curSlot, sC, hClk, h⟩ := (bind_ok_iff ..).mp h
  have ⟨hSlot, _, _, _, _⟩ := DoStep.do_getSlot_ok (by omega) hSpHi
    (Percolator.Verify.TypedVaultAmmRewards.pv_getClockSlot_eq _ _ _ hClk)
  subst hSlot
  svm_symexec h
  obtain ⟨mCtx, pre, hCtx, h⟩ :=
    Percolator.Verify.TypedVaultAmmRewards.navCtx_bind (n := n - 5) (perc := percProg) h
  obtain ⟨⟨totCap, navDep⟩, sNav, hNav, h⟩ := (bind_ok_iff ..).mp h
  by_cases hzero : (totCap == 0) = true
  · simp only [hzero, ↓reduceIte] at h
    obtain ⟨capPayout, sM, hCap, h⟩ := (bind_ok_iff ..).mp h
    svm_symexec h using [accruePvReceipt, checkedAdd64]
    have haddPend : (sM.readU64 (vault.dataPtr + PvOff.totalPendingShares)).toNat +
        (s.readU64 (ix.ptr + 1)).toNat < 2 ^ 64 := by assumption
    refine ⟨n, vault, ix, progId, receipt, owner, vaultPfl, percProg, mCtx, sC, pre, sNav, sM,
      totCap, navDep, capPayout, hparse, hcursor, hcursor_1, hcursor_2, hcursor_3, hCtx, hNav,
      by simpa only [hzero, ↓reduceIte] using hCap, checkedAdd64_succeeds _ _ _ haddPend,
      fun hr hv hd => ⟨by svm_frame_close, haddPend⟩⟩
  · simp only [hzero, Bool.false_eq_true, ↓reduceIte] at h
    obtain ⟨capPayout, sM, hCap, h⟩ := (bind_ok_iff ..).mp h
    svm_symexec h using [accruePvReceipt, checkedAdd64]
    have haddPend : (sM.readU64 (vault.dataPtr + PvOff.totalPendingShares)).toNat +
        (s.readU64 (ix.ptr + 1)).toNat < 2 ^ 64 := by assumption
    refine ⟨n, vault, ix, progId, receipt, owner, vaultPfl, percProg, mCtx, sC, pre, sNav, sM,
      totCap, navDep, capPayout, hparse, hcursor, hcursor_1, hcursor_2, hcursor_3, hCtx, hNav,
      by simpa only [hzero, Bool.false_eq_true, ↓reduceIte] using hCap,
      checkedAdd64_succeeds _ _ _ haddPend, fun hr hv hd => ⟨by svm_frame_close,
      haddPend⟩⟩

local macro "skipVaultStep " h:ident : tactic =>
  `(tactic| obtain ⟨_, _, _, $h⟩ := (bind_ok_iff ..).mp $h)

theorem handleWithdrawVault_totalPendingShares {input : Ptr} {s t : SvmState}
    (h : handleWithdrawVault input s = .ok () t) :
    ∃ (n : UInt64) (vault : AccountView) (ix : LeanSVM.ByteSlice) (progId receipt owner : Ptr)
      (curSlot : UInt64) (sPre sC sW : SvmState),
      Input.parseIxOnly input s = .ok (n, vault, ix, progId) s ∧
      vault.nextCursor s = .ok receipt s ∧ nextCursor receipt s = .ok owner s ∧
      PercolatorVault.getClockSlot sPre = .ok curSlot sC ∧
      checkedSub64 (sC.readU64 (vault.dataPtr + PvOff.totalPendingShares))
        (if sC.readU64 (ix.ptr + 1) ≥
          sC.readU64 (dataPtr receipt + PvRecOff.pendingWithdrawShares)
         then sC.readU64 (dataPtr receipt + PvRecOff.pendingWithdrawShares)
         else sC.readU64 (ix.ptr + 1)) Err.arithmeticOverflow sC =
        .ok (sC.readU64 (vault.dataPtr + PvOff.totalPendingShares) -
          (if sC.readU64 (ix.ptr + 1) ≥
            sC.readU64 (dataPtr receipt + PvRecOff.pendingWithdrawShares)
           then sC.readU64 (dataPtr receipt + PvRecOff.pendingWithdrawShares)
           else sC.readU64 (ix.ptr + 1))) sC ∧
      storeU64 vault.dataPtr PvOff.totalPendingShares
        (sC.readU64 (vault.dataPtr + PvOff.totalPendingShares) -
          (if sC.readU64 (ix.ptr + 1) ≥
            sC.readU64 (dataPtr receipt + PvRecOff.pendingWithdrawShares)
           then sC.readU64 (dataPtr receipt + PvRecOff.pendingWithdrawShares)
           else sC.readU64 (ix.ptr + 1))) sC = .ok () sW ∧
      (SpanValid vault.dataPtr PvOff.size →
        sW.readU64 (vault.dataPtr + PvOff.totalPendingShares) =
          sC.readU64 (vault.dataPtr + PvOff.totalPendingShares) -
            (if sC.readU64 (ix.ptr + 1) ≥
              sC.readU64 (dataPtr receipt + PvRecOff.pendingWithdrawShares)
             then sC.readU64 (dataPtr receipt + PvRecOff.pendingWithdrawShares)
             else sC.readU64 (ix.ptr + 1))) ∧
      (if sC.readU64 (ix.ptr + 1) ≥ sC.readU64 (dataPtr receipt + PvRecOff.pendingWithdrawShares)
       then sC.readU64 (dataPtr receipt + PvRecOff.pendingWithdrawShares)
       else sC.readU64 (ix.ptr + 1)).toNat ≤
        (sC.readU64 (vault.dataPtr + PvOff.totalPendingShares)).toNat ∧
      (sC.readU64 (vault.dataPtr + PvOff.totalPendingShares) -
        (if sC.readU64 (ix.ptr + 1) ≥ sC.readU64 (dataPtr receipt + PvRecOff.pendingWithdrawShares)
         then sC.readU64 (dataPtr receipt + PvRecOff.pendingWithdrawShares)
         else sC.readU64 (ix.ptr + 1))).toNat =
        (sC.readU64 (vault.dataPtr + PvOff.totalPendingShares)).toNat -
          (if sC.readU64 (ix.ptr + 1) ≥ sC.readU64 (dataPtr receipt + PvRecOff.pendingWithdrawShares)
           then sC.readU64 (dataPtr receipt + PvRecOff.pendingWithdrawShares)
           else sC.readU64 (ix.ptr + 1)).toNat := by
  unfold handleWithdrawVault at h
  obtain ⟨⟨n, vault, ix, progId⟩, hparse, h⟩ :=
    bind_pureM_ok (SvmPeel.PureOp.pureM (m := Input.parseIxOnly input)) h
  dsimp only at h
  obtain ⟨_, h⟩ := SvmPeel.bind_require_ok h
  obtain ⟨receipt, hcursor, h⟩ :=
    bind_pureM_ok (SvmPeel.PureOp.pureM (m := vault.nextCursor)) h
  obtain ⟨owner, hcursor_1, h⟩ :=
    bind_pureM_ok (SvmPeel.PureOp.pureM (m := nextCursor receipt)) h
  (iterate 45 skipVaultStep h)
  obtain ⟨curSlot, sC, hClk, h⟩ := (bind_ok_iff ..).mp h
  replace h := SvmPeel.bind_loadU64_ok h
  replace h := SvmPeel.bind_loadU64_ok h
  obtain ⟨_, hCA, h⟩ := bind_pureM_ok (SvmPeel.PureOp.pureM (m := checkedAdd64 _ _)) h
  obtain ⟨_, h⟩ := SvmPeel.bind_require_ok h
  replace h := SvmPeel.bind_loadU64_ok h
  replace h := SvmPeel.bind_loadU64_ok h
  obtain ⟨_, h⟩ := SvmPeel.bind_require_ok h
  replace h := SvmPeel.bind_loadU64_ok h
  replace h := SvmPeel.bind_loadU64_ok h
  replace h := SvmPeel.bind_loadU64_ok h
  obtain ⟨newPend, sSub, hsubOk, h⟩ := (bind_ok_iff ..).mp h
  have hSubSt := (checkedSub64_ok_iff ..).mp hsubOk
  obtain ⟨_, hEqPend, _, hsSubEq⟩ := hSubSt
  subst hsSubEq
  subst hEqPend
  obtain ⟨_, sW, hStore, _⟩ := (bind_ok_iff ..).mp h
  have hhelp := totalPending_withdraw_sub hsubOk
  refine ⟨n, vault, ix, progId, receipt, owner, curSlot, _, _, sW,
    hparse, hcursor, hcursor_1, hClk, hsubOk, hStore, ?_, hhelp.2.1, hhelp.1⟩
  intro _
  rw [(storeU64_ok_iff ..).mp hStore]
  exact SvmState.readU64_writeU64_same ..

end Percolator.Verify.TypedVaultAuditSpecs
