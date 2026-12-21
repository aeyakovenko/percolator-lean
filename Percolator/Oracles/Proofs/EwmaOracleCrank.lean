import Percolator.Oracles.Audit.EwmaOracle
import Percolator.Oracles.Proofs.OracleAdapterCommon

/-!
# Percolator.Oracles.Proofs.EwmaOracleCrank

Kernel-pure proofs of `EwmaOracle` Promises 3, 4, and 7 directly over REAL
`Percolator.EwmaOracle.dispatch`:
- `ewmaUnknownOpRejects_proved`: empty ix or `op ≥ 3` rejects pre-CPI.
- `ewmaCrankGuardAndBounds_proved`: Op 1 pre-CPI guard & pinning + pure
  `computeSettleStepU64` monotonicity/step-cap + `clampAfterHoursBandU64` band bounds.
- `ewmaCrankRejectsTerminatedOrSpoofed_proved`: Op 1 rejects pre-CPI (`cpiTrace = []`)
  whenever `state ∉ {STATE_LIVE, STATE_SETTLING}` or `percProg`/`mkt` is spoofed.
-/
namespace Percolator.Oracles.Proofs

open LeanSVM LeanSVM.Verify LeanSVM.Verify.HandlerContract
open LeanSVM.Verify.SymExec LeanSVM.Math LeanSVM.AccountView
open Percolator Percolator.OracleAdapter Percolator.EwmaOracle Percolator.Oracles.Audit

theorem ewo_exec_err_accts {c : Chain} {pid : Pubkey} {ms : List TxAccMeta}
    {sg : List Pubkey} {ix : ByteArray} {e : UInt64} {t : SvmState}
    (hErr : Percolator.EwmaOracle.dispatch ACC_MEM_LO (serializeTx c ms sg ix pid) = .err e t) :
    ewmaOk c pid ms sg ix = false ∧ (runEwma c pid ms sg ix).accts = c.accts := by
  simp [ewmaOk, runEwma, Contract.succeeded, executeChainTxn, hErr]

private theorem ewo_withCpi_readU8 (s : SvmState) (h : VerifyCpiHandler) (p : Ptr) :
    ({ s with cpiHandler := h }).readU8 p = s.readU8 p := rfl

private theorem ewo_withCpi_readU32 (s : SvmState) (h : VerifyCpiHandler) (p : Ptr) :
    ({ s with cpiHandler := h }).readU32 p = s.readU32 p := rfl

private theorem ewo_withCpi_readU64 (s : SvmState) (h : VerifyCpiHandler) (p : Ptr) :
    ({ s with cpiHandler := h }).readU64 p = s.readU64 p := rfl

private theorem ewo_withCpi_readPubkey (s : SvmState) (h : VerifyCpiHandler) (p : Ptr) :
    readPubkey { s with cpiHandler := h } p = readPubkey s p := rfl

theorem ewo_dispatch_with_eq_op {c : Chain} {pid : Pubkey} {ms : List TxAccMeta}
    {sg : List Pubkey} {ix : ByteArray} {cpiH : VerifyCpiHandler}
    (hB : AgaveTxBounds c ms sg ix) (hPos : 0 < ix.size) :
    let s0 := { serializeTx c ms sg ix pid with cpiHandler := cpiH }
    Percolator.EwmaOracle.dispatch ACC_MEM_LO s0 =
      if byteArrayRead ix 0 == 0 then Percolator.EwmaOracle.handleInitEwmaOracle ACC_MEM_LO s0
      else if byteArrayRead ix 0 == 1 then Percolator.EwmaOracle.handleCrank ACC_MEM_LO s0
      else if byteArrayRead ix 0 == 2 then Percolator.EwmaOracle.handleTriggerSettle ACC_MEM_LO s0
      else SolanaM.fail PErr.invalidInstruction s0 := by
  intro s0
  have hv := hB.valid_input_withCpi pid cpiH
  have hParse : Input.parseIxOnly ACC_MEM_LO s0 =
      SvmStep.ok (UInt64.ofNat (txAccSpecs c ms sg).length, accPtr ACC_MEM_LO (txAccSpecs c ms sg) 0,
        ({ ptr := afterAccsPtr ACC_MEM_LO (txAccSpecs c ms sg) + 8,
           len := UInt64.ofNat ix.size } : LeanSVM.ByteSlice),
        afterAccsPtr ACC_MEM_LO (txAccSpecs c ms sg) + 8 + UInt64.ofNat ix.size) s0 :=
    hv.parseIxOnly_valid
  have hGe1 : (decide ((1 : UInt64) ≤ UInt64.ofNat ix.size)) = true := by
    simp only [decide_eq_true_eq]
    exact UInt64.le_iff_toNat_le.mpr (by
      rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by have := hB.2.2
                                                    omega)]
      exact hPos)
  have hOp0 : s0.mem (afterAccsPtr ACC_MEM_LO (txAccSpecs c ms sg) + 8 + 0) = byteArrayRead ix 0 := by
    simpa [s0] using ix_readU8 (pid := pid) hB (off := 0) hPos
  unfold Percolator.EwmaOracle.dispatch
  simp only [Bind.bind, SolanaM.bind, hParse, SolanaM.require, ge_iff_le, hGe1, ↓reduceIte,
    SolanaM.pure, loadU8, rawLoadU8, SvmState.readU8, hOp0]
  split
  · rfl
  · split
    · rfl
    · split
      · rfl
      · rfl

/-- **Promise 7 (`EwmaUnknownOpRejects`).** -/
theorem ewmaUnknownOpRejects_proved : EwmaUnknownOpRejects := by
  intro c pid ms sg ix cpiH hB hBad
  have hForCpi : ∀ hC : VerifyCpiHandler,
      ∃ e t, ewmaDispatchWith c pid ms sg ix hC = .err e t ∧ t.cpiTrace = [] := by
    intro hC
    have hv := hB.valid_input_withCpi pid hC
    have hParse : Input.parseIxOnly ACC_MEM_LO
        { serializeTx c ms sg ix pid with cpiHandler := hC } =
        SvmStep.ok (UInt64.ofNat (txAccSpecs c ms sg).length, accPtr ACC_MEM_LO (txAccSpecs c ms sg) 0,
          ({ ptr := afterAccsPtr ACC_MEM_LO (txAccSpecs c ms sg) + 8,
             len := UInt64.ofNat ix.size } : LeanSVM.ByteSlice),
          afterAccsPtr ACC_MEM_LO (txAccSpecs c ms sg) + 8 + UInt64.ofNat ix.size)
          { serializeTx c ms sg ix pid with cpiHandler := hC } := hv.parseIxOnly_valid
    rcases hBad with hZero | hGe3
    · refine ⟨Err.invalidInstructionData,
        { serializeTx c ms sg ix pid with cpiHandler := hC }, ?_, rfl⟩
      unfold ewmaDispatchWith Percolator.EwmaOracle.dispatch
      have h0 : (decide ((1 : UInt64) ≤ UInt64.ofNat ix.size)) = false := by
        rw [hZero]
        decide
      simp only [Bind.bind, SolanaM.bind, hParse, SolanaM.require, ge_iff_le, h0,
        Bool.false_eq_true, ↓reduceIte, SolanaM.fail]
    · have hPos : 0 < ix.size := by
        cases hSz : ix.size with
        | zero =>
          have hB0 : byteArrayRead ix 0 = 0 := by
            unfold byteArrayRead
            simp [hSz]
          rw [hB0] at hGe3
          exact absurd hGe3 (by decide)
        | succ _ => exact Nat.succ_pos _
      have hDisp := ewo_dispatch_with_eq_op (pid := pid) (cpiH := hC) hB hPos
      have hNe0 : (byteArrayRead ix 0 == 0) = false := by
        simp only [beq_eq_false_iff_ne]
        intro h
        rw [h] at hGe3
        exact absurd hGe3 (by decide)
      have hNe1 : (byteArrayRead ix 0 == 1) = false := by
        simp only [beq_eq_false_iff_ne]
        intro h
        rw [h] at hGe3
        exact absurd hGe3 (by decide)
      have hNe2 : (byteArrayRead ix 0 == 2) = false := by
        simp only [beq_eq_false_iff_ne]
        intro h
        rw [h] at hGe3
        exact absurd hGe3 (by decide)
      refine ⟨PErr.invalidInstruction,
        { serializeTx c ms sg ix pid with cpiHandler := hC }, ?_, rfl⟩
      unfold ewmaDispatchWith
      rw [hDisp]
      dsimp only
      rw [hNe0, hNe1, hNe2]
      rfl
  obtain ⟨e, t, hErr, hTr⟩ := hForCpi cpiH
  obtain ⟨eD, tD, hErrD, _⟩ := hForCpi defaultCpiHandler
  have hDef : Percolator.EwmaOracle.dispatch ACC_MEM_LO
      (serializeTx c ms sg ix pid) = .err eD tD := by
    simpa [ewmaDispatchWith, serializeTx] using hErrD
  exact ⟨⟨e, t, hErr, hTr⟩, ewo_exec_err_accts hDef⟩

/-! ### Pure Bounds: `computeSettleStepU64` and `clampAfterHoursBandU64` -/

private theorem computeSettleStepU64_bounds (cur target maxStep : UInt64) (isEmpty : Bool) :
    let nxt := computeSettleStepU64 cur target maxStep isEmpty
    (isEmpty = true → nxt = target) ∧
    (isEmpty = false →
      min cur.toNat target.toNat ≤ nxt.toNat ∧
      nxt.toNat ≤ max cur.toNat target.toNat ∧
      (if cur ≤ target then nxt.toNat - cur.toNat ≤ maxStep.toNat
       else cur.toNat - nxt.toNat ≤ maxStep.toNat)) := by
  dsimp only
  unfold computeSettleStepU64
  cases isEmpty with
  | true => exact ⟨fun _ => rfl, fun h => Bool.noConfusion h⟩
  | false =>
    refine ⟨fun h => Bool.noConfusion h, fun _ => ?_⟩
    simp only [Bool.false_eq_true, ↓reduceIte, ge_iff_le]
    by_cases hLe : cur ≤ target
    · simp only [hLe, ↓reduceIte]
      have hLeN : cur.toNat ≤ target.toNat := UInt64.le_iff_toNat_le.mp hLe
      have hD : (target - cur).toNat = target.toNat - cur.toNat :=
        UInt64.toNat_sub_of_le target cur hLe
      have hTLt : target.toNat < 2 ^ 64 := target.toNat_lt
      by_cases hLt : target - cur < maxStep
      · simp only [hLt, ↓reduceIte]
        have hLtN : (target - cur).toNat < maxStep.toNat := UInt64.lt_iff_toNat_lt.mp hLt
        have hAdd : (cur + (target - cur)).toNat = target.toNat := by
          rw [UInt64.toNat_add, hD, Nat.mod_eq_of_lt (by omega)]
          omega
        rw [hAdd]
        omega
      · simp only [hLt, ↓reduceIte]
        have hGeN : maxStep.toNat ≤ (target - cur).toNat := by
          have := mt UInt64.lt_iff_toNat_lt.mpr hLt
          omega
        have hAdd : (cur + maxStep).toNat = cur.toNat + maxStep.toNat := by
          rw [UInt64.toNat_add, Nat.mod_eq_of_lt (by omega)]
        rw [hAdd]
        omega
    · simp only [hLe, ↓reduceIte]
      have hGtN : target.toNat < cur.toNat := by
        have := mt UInt64.le_iff_toNat_le.mpr hLe
        omega
      have hLeC : target ≤ cur := UInt64.le_iff_toNat_le.mpr (by omega)
      have hD : (cur - target).toNat = cur.toNat - target.toNat :=
        UInt64.toNat_sub_of_le cur target hLeC
      by_cases hLt : cur - target < maxStep
      · simp only [hLt, ↓reduceIte]
        have hLtN : (cur - target).toNat < maxStep.toNat := UInt64.lt_iff_toNat_lt.mp hLt
        have hSub : (cur - (cur - target)).toNat = target.toNat := by
          rw [UInt64.toNat_sub_of_le cur (cur - target) (UInt64.le_iff_toNat_le.mpr (by omega)), hD]
          omega
        rw [hSub]
        omega
      · simp only [hLt, ↓reduceIte]
        have hGeN : maxStep.toNat ≤ (cur - target).toNat := by
          have := mt UInt64.lt_iff_toNat_lt.mpr hLt
          omega
        have hSub : (cur - maxStep).toNat = cur.toNat - maxStep.toNat :=
          UInt64.toNat_sub_of_le cur maxStep (UInt64.le_iff_toNat_le.mpr (by omega))
        rw [hSub]
        omega

private theorem clampAfterHoursBandU64_bounds
    (cur cand lastLive bandDelta : UInt64) (ahBandBps : UInt16) (premUp : Bool)
    (hB : ahBandBps ≠ 0) (hL : lastLive ≠ 0) :
    let bandLo := if lastLive > bandDelta + BPS_DEN then lastLive - bandDelta else BPS_DEN
    let bandHi := if lastLive ≤ MAX_PRICE - bandDelta then lastLive + bandDelta else MAX_PRICE
    let res := clampAfterHoursBandU64 cur cand lastLive bandDelta ahBandBps premUp
    (premUp = true → (bandHi ≤ cur → res = cur) ∧ (cur < bandHi → res ≤ bandHi)) ∧
    (premUp = false → (cur ≤ bandLo → res = cur) ∧ (bandLo < cur → bandLo ≤ res)) := by
  dsimp only
  unfold clampAfterHoursBandU64
  have hOff : (ahBandBps == 0 || lastLive == 0) = false := by
    simp [beq_eq_false_iff_ne, hB, hL]
  simp only [hOff, Bool.false_eq_true, ↓reduceIte, ge_iff_le]
  cases premUp with
  | true =>
    refine ⟨fun _ => ?_, fun h => Bool.noConfusion h⟩
    simp only [↓reduceIte]
    let bandHi := if lastLive ≤ MAX_PRICE - bandDelta then lastLive + bandDelta else MAX_PRICE
    change (bandHi ≤ cur → (if bandHi ≤ cur then cur else if cand ≤ bandHi then cand else bandHi) = cur) ∧
      (cur < bandHi → (if bandHi ≤ cur then cur else if cand ≤ bandHi then cand else bandHi) ≤ bandHi)
    constructor
    · intro hGe
      simp [hGe]
    · intro hLt
      have hNotGe : ¬ bandHi ≤ cur :=
        fun h => absurd (UInt64.lt_of_lt_of_le hLt h) (UInt64.lt_irrefl _)
      simp only [hNotGe, ↓reduceIte]
      split
      · assumption
      · exact UInt64.le_refl _
  | false =>
    refine ⟨fun h => Bool.noConfusion h, fun _ => ?_⟩
    simp only [Bool.false_eq_true, ↓reduceIte]
    let bandLo := if lastLive > bandDelta + BPS_DEN then lastLive - bandDelta else BPS_DEN
    change (cur ≤ bandLo → (if cur ≤ bandLo then cur else if bandLo ≤ cand then cand else bandLo) = cur) ∧
      (bandLo < cur → bandLo ≤ (if cur ≤ bandLo then cur else if bandLo ≤ cand then cand else bandLo))
    constructor
    · intro hLe
      simp [hLe]
    · intro hGt
      have hNotLe : ¬ cur ≤ bandLo :=
        fun h => absurd (UInt64.lt_of_lt_of_le hGt h) (UInt64.lt_irrefl _)
      simp only [hNotLe, ↓reduceIte]
      split
      · assumption
      · exact UInt64.le_refl _

/-! ### Op 1 (`handleCrank`) Pre-CPI Guard Split & Proofs of Promises 3–4 -/

private theorem ewo_bind_assoc {α β γ : Type} (m : SolanaM α) (f : α → SolanaM β)
    (g : β → SolanaM γ) : ((m >>= f) >>= g) = (m >>= fun a => f a >>= g) := by
  funext s
  cases h : m s with
  | ok a s1 => simp [Bind.bind, SolanaM.bind, h]
  | err e s1 => simp [Bind.bind, SolanaM.bind, h]

private theorem ewo_pure_bind {α β : Type} (a : α) (f : α → SolanaM β) :
    (Pure.pure a >>= f) = f a := rfl

private theorem ewo_cpiFree_nextCursor (v : AccountView) : CpiFree (AccountView.nextCursor v) := by
  intro s
  constructor
  · intro a u h
    rw [((nextCursor_ok_iff v a s u).mp h).1]
  · intro e u h
    unfold AccountView.nextCursor at h
    simp only [Bind.bind, SolanaM.bind, rawLoadU8] at h
    split at h
    · cases h
    · cases h

private theorem ewo_cpiFree_skipAccounts (p : Ptr) (k : UInt64) :
    CpiFree (Input.skipAccounts p k) := by
  induction kNat : k.toNat generalizing p k with
  | zero =>
    have hk0 : k = 0 := UInt64.toNat_inj.mp (kNat.trans rfl)
    subst hk0
    intro s
    unfold Input.skipAccounts
    simp only [↓reduceDIte]
    constructor
    · intro _ _ h
      cases h
      rfl
    · intro _ _ h
      cases h
  | succ m ih =>
    have hkNe : k ≠ 0 := fun h => by
      subst h
      simp at kNat
    unfold Input.skipAccounts
    simp only [hkNe, ↓reduceDIte]
    have hNext : (k - 1).toNat = m := by
      have h1 : (1 : UInt64).toNat = 1 := rfl
      rw [UInt64.toNat_sub_of_le k 1 (UInt64.le_iff_toNat_le.mpr (by omega)), h1, kNat]
      omega
    exact CpiFree.bind (ewo_cpiFree_nextCursor p) (fun next => ih next (k - 1) hNext)

private theorem ewo_cpiFree_parseIxOnly (input : Ptr) : CpiFree (Input.parseIxOnly input) := by
  unfold Input.parseIxOnly
  refine CpiFree.bind (CpiFree.of_pure fun _ => ⟨_, rfl⟩) fun _ =>
    CpiFree.bind (ewo_cpiFree_skipAccounts _ _) fun _ =>
    CpiFree.bind (CpiFree.of_pure fun _ => ⟨_, rfl⟩) fun _ => CpiFree.pure _

/-- Exact pre-CPI header/pinning prefix of `Percolator.EwmaOracle.handleCrank`. -/
private def ewoCrankPre (input : Ptr) :
    SolanaM (AccountView × AccountView × AccountView × AccountView × AccountView × UInt8) := do
  let (n, cfg, _, progId) ← Input.parseIxOnly input
  SolanaM.require (n >= 5) Err.notEnoughAccountKeys
  let mkt      ← AccountView.nextCursor cfg
  let liveFeed ← AccountView.nextCursor mkt
  let ewoPda   ← AccountView.nextCursor liveFeed
  let percProg ← AccountView.nextCursor ewoPda
  SolanaM.require ((← rawLoadU8 cfg) == ABI.nonDupMarker &&
                   (← rawLoadU8 mkt) == ABI.nonDupMarker &&
                   (← rawLoadU8 liveFeed) == ABI.nonDupMarker &&
                   (← rawLoadU8 ewoPda) == ABI.nonDupMarker &&
                   (← rawLoadU8 percProg) == ABI.nonDupMarker) PErr.aliasedAccounts
  SolanaM.require (← AccountView.isWritable cfg) Err.invalidAccountData
  SolanaM.require (← pubkeyEq (AccountView.ownerPtr cfg) progId) Err.illegalOwner
  SolanaM.require ((← AccountView.dataLen cfg) == EwoOff.size) Err.invalidAccountData
  let d := AccountView.dataPtr cfg
  SolanaM.require ((← loadU32 d EwoOff.magic) == MAGIC_EWMA_ORACLE) PErr.invalidMagic
  let st ← loadU8 d EwoOff.state
  SolanaM.require (st == STATE_LIVE || st == STATE_SETTLING) EErr.terminated
  SolanaM.require (← pubkeyEq (AccountView.keyPtr percProg) (d + EwoOff.percProg)) OErr.progMismatch
  SolanaM.require (← pubkeyEq (AccountView.keyPtr mkt) (d + EwoOff.market)) PErr.marketMismatch
  SolanaM.require (← pubkeyEq (AccountView.ownerPtr mkt) (AccountView.keyPtr percProg)) Err.illegalOwner
  SolanaM.require ((← AccountView.dataLen mkt) == MktOff.size) Err.invalidAccountData
  let mData := AccountView.dataPtr mkt
  SolanaM.require ((← loadU32 mData MktOff.magic) == MAGIC_MARKET) PErr.invalidMagic
  return (cfg, mkt, liveFeed, ewoPda, percProg, st)

/-- Exact post-guard suffix of `Percolator.EwmaOracle.handleCrank`. -/
private def ewoCrankPost
    (r : AccountView × AccountView × AccountView × AccountView × AccountView × UInt8) :
    SolanaM Unit := do
  let (cfg, mkt, liveFeed, ewoPda, percProg, st) := r
  let d := AccountView.dataPtr cfg
  let mData := AccountView.dataPtr mkt
  let (curSlot, curTs) ← getClockSlotAndTs
  let curMark    ← loadU64 mData MktOff.markPrice
  let lastSlot   ← loadU64 mData MktOff.lastOracleSlot
  let rawMaxMove ← loadU64 mData MktOff.maxMoveBps
  let oiL        ← loadU64 mData MktOff.oiLong
  let oiS        ← loadU64 mData MktOff.oiShort
  let rL         ← loadU64 mData MktOff.rawBasisLong
  let rS         ← loadU64 mData MktOff.rawBasisShort
  let isEmpty    := oiL == 0 && oiS == 0 && rL == 0 && rS == 0
  let effMaxMove := if curSlot == lastSlot + 1 && rawMaxMove > 1 then rawMaxMove >>> 1 else rawMaxMove
  let maxAllowed ← mulDiv64 curMark effMaxMove BPS_DEN
  let bump       ← loadU8 d EwoOff.pdaBump
  if st == STATE_SETTLING then
    let target ← loadU64 d EwoOff.settledPrice
    let nextMark := computeSettleStepU64 curMark target maxAllowed isEmpty
    cpiUpdateOracle cfg mkt ewoPda percProg nextMark bump
    storeU64 d EwoOff.ewmaPrice     nextMark
    storeU64 d EwoOff.lastCrankSlot curSlot
    if nextMark == target then
      storeU8 d EwoOff.state STATE_TERMINATED
  else
    let feedKind   ← loadU8  d EwoOff.feedKind
    let flags      ← loadU8  d EwoOff.flags
    let maxAge     ← loadU64 d EwoOff.maxFeedAge
    let maxConfBps ← loadU64 d EwoOff.maxConfBps
    let (rawP, rawC) ← parseOracleFeed liveFeed
      (d + EwoOff.liveFeed) (d + EwoOff.liveFeedOwner) (d + EwoOff.liveFeedId)
      feedKind ((flags &&& FLAG_PIN_LIVE_FID) != 0) true maxAge curSlot curTs
    let liveConfOk : Bool ← if rawP > 0 then do
        let maxC ← mulDiv64 rawP maxConfBps BPS_DEN
        pure (rawC <= maxC)
      else pure false
    let nextMark ← if rawP > 0 && liveConfOk then do
        let flooredP := if rawP < BPS_DEN then BPS_DEN else rawP
        pure (computeSettleStepU64 curMark flooredP maxAllowed isEmpty)
      else if isEmpty then
        SolanaM.fail OErr.feedStale
      else do
        let premBiased ← loadU64 mData MktOff.premiumEwma
        if premBiased == 0 || premBiased == PREM_ZERO then
          pure curMark
        else
          let premUp  := premBiased > PREM_ZERO
          let premMag := if premUp then premBiased - PREM_ZERO else PREM_ZERO - premBiased
          let maxPremE6 := rawMaxMove * 100
          let premClamped := if premMag < maxPremE6 then premMag else maxPremE6
          let decaySlots  ← loadU64 d EwoOff.decaySlots
          let horizon     ← loadU64 d EwoOff.markHorizonSlots
          let dtRaw := if curSlot > lastSlot then curSlot - lastSlot else 0
          let dt    := if dtRaw < decaySlots then dtRaw else decaySlots
          let step1    ← mulDiv64 curMark premClamped POS_SCALE
          let rawNudge ← mulDiv64 step1 dt horizon
          let nudge    := if rawNudge < maxAllowed then rawNudge else maxAllowed
          let cand     := if premUp then
              let up := curMark + nudge
              if up <= MAX_PRICE then up else MAX_PRICE
            else
              if curMark > nudge + BPS_DEN then curMark - nudge else BPS_DEN
          let ahBandBps ← loadU16 d EwoOff.ahBandBps
          if ahBandBps == 0 then
            pure cand
          else
            let lastLive ← loadU64 d EwoOff.lastLivePrice
            let bandDelta ← mulDiv64 lastLive ahBandBps.toUInt64 BPS_DEN
            pure (clampAfterHoursBandU64 curMark cand lastLive bandDelta ahBandBps premUp)
    if !(rawP > 0 && liveConfOk) && !isEmpty then
      SolanaM.require (nextMark != curMark) OErr.feedStale
    cpiUpdateOracle cfg mkt ewoPda percProg nextMark bump
    storeU64 d EwoOff.ewmaPrice     nextMark
    storeU64 d EwoOff.lastCrankSlot curSlot
    if rawP > 0 && liveConfOk then
      let flooredP := if rawP < BPS_DEN then BPS_DEN else rawP
      storeU64 d EwoOff.lastLivePrice flooredP

private theorem ewo_handleCrank_eq_pre_bind_post (input : Ptr) :
    Percolator.EwmaOracle.handleCrank input = (ewoCrankPre input >>= ewoCrankPost) := by
  unfold Percolator.EwmaOracle.handleCrank ewoCrankPre ewoCrankPost
  simp only [ewo_bind_assoc, ewo_pure_bind]

private theorem cpiFree_ewoCrankPre (input : Ptr) : CpiFree (ewoCrankPre input) := by
  unfold ewoCrankPre
  refine CpiFree.bind (ewo_cpiFree_parseIxOnly input) fun _ =>
    CpiFree.bind (CpiFree.require _ _) fun _ =>
    CpiFree.bind (ewo_cpiFree_nextCursor _) fun _ =>
    CpiFree.bind (ewo_cpiFree_nextCursor _) fun _ =>
    CpiFree.bind (ewo_cpiFree_nextCursor _) fun _ =>
    CpiFree.bind (ewo_cpiFree_nextCursor _) fun _ =>
    CpiFree.bind (CpiFree.of_pure fun _ => ⟨_, rfl⟩) fun _ =>
    CpiFree.bind (CpiFree.of_pure fun _ => ⟨_, rfl⟩) fun _ =>
    CpiFree.bind (CpiFree.of_pure fun _ => ⟨_, rfl⟩) fun _ =>
    CpiFree.bind (CpiFree.of_pure fun _ => ⟨_, rfl⟩) fun _ =>
    CpiFree.bind (CpiFree.of_pure fun _ => ⟨_, rfl⟩) fun _ =>
    CpiFree.bind (CpiFree.require _ _) fun _ =>
    CpiFree.bind (CpiFree.of_pure fun _ => ⟨_, rfl⟩) fun _ =>
    CpiFree.bind (CpiFree.require _ _) fun _ =>
    CpiFree.bind (CpiFree.pubkeyEq _ _) fun _ =>
    CpiFree.bind (CpiFree.require _ _) fun _ =>
    CpiFree.bind (CpiFree.dataLen _) fun _ =>
    CpiFree.bind (CpiFree.require _ _) fun _ =>
    CpiFree.bind (CpiFree.loadU32 _ _) fun _ =>
    CpiFree.bind (CpiFree.require _ _) fun _ =>
    CpiFree.bind (CpiFree.loadU8 _ _) fun _ =>
    CpiFree.bind (CpiFree.require _ _) fun _ =>
    CpiFree.bind (CpiFree.pubkeyEq _ _) fun _ =>
    CpiFree.bind (CpiFree.require _ _) fun _ =>
    CpiFree.bind (CpiFree.pubkeyEq _ _) fun _ =>
    CpiFree.bind (CpiFree.require _ _) fun _ =>
    CpiFree.bind (CpiFree.pubkeyEq _ _) fun _ =>
    CpiFree.bind (CpiFree.require _ _) fun _ =>
    CpiFree.bind (CpiFree.dataLen _) fun _ =>
    CpiFree.bind (CpiFree.require _ _) fun _ =>
    CpiFree.bind (CpiFree.loadU32 _ _) fun _ =>
    CpiFree.bind (CpiFree.require _ _) fun _ =>
    CpiFree.pure _

private theorem ewoCrankPre_ok_facts
    {c : Chain} {pid : Pubkey} {ms : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {cpiH : VerifyCpiHandler}
    {r : AccountView × AccountView × AccountView × AccountView × AccountView × UInt8}
    {u : SvmState}
    (hB : AgaveTxBounds c ms sg ix)
    (hOk : ewoCrankPre ACC_MEM_LO
      { serializeTx c ms sg ix pid with cpiHandler := cpiH } = .ok r u) :
    ∃ cfg mkt liveFeed ewoPda percProg rest,
      ms = cfg :: mkt :: liveFeed :: ewoPda :: percProg :: rest ∧
      metaIsWritable ms cfg.key = true ∧
      (c.acctOrEmpty cfg.key).owner = pid ∧
      (c.acctOrEmpty cfg.key).data.size = EwoOff.size.toNat ∧
      let e0 := readEwma (c.acctOrEmpty cfg.key).data
      e0.magic = MAGIC_EWMA_ORACLE ∧
      (e0.state = STATE_LIVE ∨ e0.state = STATE_SETTLING) ∧
      percProg.key = e0.percProg ∧
      mkt.key = e0.market ∧
      (c.acctOrEmpty mkt.key).owner = percProg.key ∧
      (c.acctOrEmpty mkt.key).data.size = MktOff.size.toNat ∧
      byteArrayReadU32 (c.acctOrEmpty mkt.key).data MktOff.magic.toNat = MAGIC_MARKET := by
  have hv := hB.valid_input_withCpi pid cpiH
  have hSpLen : (txAccSpecs c ms sg).length = ms.length := txAccSpecs_length c ms sg
  unfold ewoCrankPre at hOk
  obtain ⟨⟨n, cfgP, ixS, progIdP⟩, hParse, hOk⟩ := step_parseIxOnly hOk
  rw [parseIxOnly_withCpi (pid := pid) (cpiH := cpiH) hB] at hParse
  cases hParse
  svm_symexec hOk
  have hLenGe5 : 5 ≤ ms.length := length_ge_of_u64 hB (by decide) hreq
  rcases ms with _ | ⟨cfg, _ | ⟨mkt, _ | ⟨liveFeed, _ | ⟨ewoPda, _ | ⟨percProg, rest⟩⟩⟩⟩⟩
  · simp at hLenGe5
  · simp at hLenGe5
  · simp at hLenGe5
  · simp at hLenGe5
  · simp at hLenGe5
  rw [nextCursor_withCpi (pid := pid) (cpiH := cpiH) hB (i := 0) (by simp)] at hcursor
  cases hcursor
  rw [nextCursor_withCpi (pid := pid) (cpiH := cpiH) hB (i := 1) (by simp)] at hcursor_1
  cases hcursor_1
  rw [nextCursor_withCpi (pid := pid) (cpiH := cpiH) hB (i := 2) (by simp)] at hcursor_2
  cases hcursor_2
  rw [nextCursor_withCpi (pid := pid) (cpiH := cpiH) hB (i := 3) (by simp)] at hcursor_3
  cases hcursor_3
  have hnd0 : ((txAccSpecs c (cfg :: mkt :: liveFeed :: ewoPda :: percProg :: rest) sg)[0]'(by
      simp [hSpLen])).isDup = false :=
    nonDup_of_marker_on_validInput hv (by simp [hSpLen]) hreq_1.1.1.1.1
  have hnd1 : ((txAccSpecs c (cfg :: mkt :: liveFeed :: ewoPda :: percProg :: rest) sg)[1]'(by
      simp [hSpLen])).isDup = false :=
    nonDup_of_marker_on_validInput hv (by simp [hSpLen]) hreq_1.1.1.1.2
  have hnd4 : ((txAccSpecs c (cfg :: mkt :: liveFeed :: ewoPda :: percProg :: rest) sg)[4]'(by
      simp [hSpLen])).isDup = false :=
    nonDup_of_marker_on_validInput hv (by simp [hSpLen]) hreq_1.2
  have hI0 := serializeTx_slot_info c (cfg :: mkt :: liveFeed :: ewoPda :: percProg :: rest)
    sg ix pid hB (j := 0) (by simp) hnd0
  have hI1 := serializeTx_slot_info c (cfg :: mkt :: liveFeed :: ewoPda :: percProg :: rest)
    sg ix pid hB (j := 1) (by simp) hnd1
  have hI4 := serializeTx_slot_info c (cfg :: mkt :: liveFeed :: ewoPda :: percProg :: rest)
    sg ix pid hB (j := 4) (by simp) hnd4
  simp only [List.getElem_cons_succ, List.getElem_cons_zero] at hI0 hI1 hI4
  have hCfgWrt : metaIsWritable (cfg :: mkt :: liveFeed :: ewoPda :: percProg :: rest)
      cfg.key = true := by
    simp only [ewo_withCpi_readU8] at hreq_2
    exact hI0.2.2.2.2.2.2.2.2.1.mp hreq_2
  have hCfgOwn : (c.acctOrEmpty cfg.key).owner = pid := by
    simp only [ewo_withCpi_readPubkey] at hreq_3
    rw [hI0.2.2.2.2.1, serializeTx_progId_eq c _ sg ix pid hB] at hreq_3
    exact hreq_3
  have hCfgSz : (c.acctOrEmpty cfg.key).data.size = EwoOff.size.toNat := by
    simp only [ewo_withCpi_readU64] at hreq_4
    rw [hI0.2.2.2.2.2.2.1] at hreq_4
    have hT := congrArg UInt64.toNat hreq_4
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by have := hI0.2.1
                                                  omega)] at hT
    exact hT
  have hCfgMag : (readEwma (c.acctOrEmpty cfg.key).data).magic = MAGIC_EWMA_ORACLE := by
    simp only [ewo_withCpi_readU32] at hreq_5
    have hR := serializeTx_slot_readU32 c (cfg :: mkt :: liveFeed :: ewoPda :: percProg :: rest)
      sg ix pid hB (j := 0) (by simp) hnd0 0 (by
        simp only [List.getElem_cons_zero, hCfgSz]
        decide)
    simpa [readEwma, EwoOff.magic] using hR.symm.trans hreq_5
  have hCfgSt : (readEwma (c.acctOrEmpty cfg.key).data).state = STATE_LIVE ∨
      (readEwma (c.acctOrEmpty cfg.key).data).state = STATE_SETTLING := by
    simp only [ewo_withCpi_readU8] at hreq_6
    have hR := serializeTx_slot_readU8 c (cfg :: mkt :: liveFeed :: ewoPda :: percProg :: rest)
      sg ix pid hB (j := 0) (by simp) hnd0 4 (by
        simp only [List.getElem_cons_zero, hCfgSz]
        decide)
    simp only [List.getElem_cons_zero] at hR
    rcases hreq_6 with hL | hS
    · left
      simpa [readEwma, EwoOff.state] using hR.symm.trans hL
    · right
      simpa [readEwma, EwoOff.state] using hR.symm.trans hS
  have hPercPin : percProg.key = (readEwma (c.acctOrEmpty cfg.key).data).percProg := by
    simp only [ewo_withCpi_readPubkey] at hreq_7
    have hR := serializeTx_slot_readPubkey c (cfg :: mkt :: liveFeed :: ewoPda :: percProg :: rest)
      sg ix pid hB (j := 0) (by simp) hnd0 16 (by
        simp only [List.getElem_cons_zero, hCfgSz]
        decide)
    simp only [List.getElem_cons_zero] at hR
    rw [hI4.2.2.2.1, show EwoOff.percProg = UInt64.ofNat 16 from rfl, hR] at hreq_7
    exact hreq_7
  have hMktPin : mkt.key = (readEwma (c.acctOrEmpty cfg.key).data).market := by
    simp only [ewo_withCpi_readPubkey] at hreq_8
    have hR := serializeTx_slot_readPubkey c (cfg :: mkt :: liveFeed :: ewoPda :: percProg :: rest)
      sg ix pid hB (j := 0) (by simp) hnd0 48 (by
        simp only [List.getElem_cons_zero, hCfgSz]
        decide)
    simp only [List.getElem_cons_zero] at hR
    rw [hI1.2.2.2.1, show EwoOff.market = UInt64.ofNat 48 from rfl, hR] at hreq_8
    exact hreq_8
  have hMktOwn : (c.acctOrEmpty mkt.key).owner = percProg.key := by
    simp only [ewo_withCpi_readPubkey] at hreq_9
    rw [hI1.2.2.2.2.1, hI4.2.2.2.1] at hreq_9
    exact hreq_9
  have hMktSz : (c.acctOrEmpty mkt.key).data.size = MktOff.size.toNat := by
    simp only [ewo_withCpi_readU64] at hreq_10
    rw [hI1.2.2.2.2.2.2.1] at hreq_10
    have hT := congrArg UInt64.toNat hreq_10
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by have := hI1.2.1
                                                  omega)] at hT
    exact hT
  have hMktMag : byteArrayReadU32 (c.acctOrEmpty mkt.key).data MktOff.magic.toNat =
      MAGIC_MARKET := by
    simp only [ewo_withCpi_readU32] at hreq_11
    have hR := serializeTx_slot_readU32 c (cfg :: mkt :: liveFeed :: ewoPda :: percProg :: rest)
      sg ix pid hB (j := 1) (by simp) hnd1 0 (by
        simp only [List.getElem_cons_succ, List.getElem_cons_zero, hMktSz]
        decide)
    simp only [List.getElem_cons_succ, List.getElem_cons_zero] at hR
    simpa [MktOff.magic] using hR.symm.trans hreq_11
  exact ⟨cfg, mkt, liveFeed, ewoPda, percProg, rest, rfl, hCfgWrt, hCfgOwn, hCfgSz,
    hCfgMag, hCfgSt, hPercPin, hMktPin, hMktOwn, hMktSz, hMktMag⟩

/-- **Promise 3 (`EwmaCrankGuardAndBounds`).** -/
theorem ewmaCrankGuardAndBounds_proved : EwmaCrankGuardAndBounds := by
  refine ⟨?_, computeSettleStepU64_bounds, clampAfterHoursBandU64_bounds⟩
  intro c pid ms sg ix cpiH post hB hPos hOp1 hOk
  have hD := ewo_dispatch_with_eq_op (pid := pid) (cpiH := cpiH) hB hPos
  simp only [hOp1, show (1 : UInt8) ≠ 0 by decide, beq_iff_eq, ↓reduceIte] at hD
  unfold ewmaDispatchWith at hOk
  rw [hD, ewo_handleCrank_eq_pre_bind_post] at hOk
  obtain ⟨r, u, hPre, _⟩ := step_bind hOk
  exact ewoCrankPre_ok_facts hB hPre

/-- **Promise 4 (`EwmaCrankRejectsTerminatedOrSpoofed`).** -/
theorem ewmaCrankRejectsTerminatedOrSpoofed_proved : EwmaCrankRejectsTerminatedOrSpoofed := by
  dsimp only [EwmaCrankRejectsTerminatedOrSpoofed]
  intro c pid cfg mkt liveFeed ewoPda percProg rest sg ix cpiH hB hPos hOp1 hBad
  have hForCpi : ∀ hC : VerifyCpiHandler,
      ∃ e t, ewmaDispatchWith c pid (cfg :: mkt :: liveFeed :: ewoPda :: percProg :: rest)
        sg ix hC = .err e t ∧ t.cpiTrace = [] := by
    intro hC
    have hD := ewo_dispatch_with_eq_op (pid := pid) (cpiH := hC) hB hPos
    simp only [hOp1, show (1 : UInt8) ≠ 0 by decide, beq_iff_eq, ↓reduceIte] at hD
    unfold ewmaDispatchWith
    rw [hD, ewo_handleCrank_eq_pre_bind_post]
    cases hPre : ewoCrankPre ACC_MEM_LO
        { serializeTx c (cfg :: mkt :: liveFeed :: ewoPda :: percProg :: rest) sg ix pid with
          cpiHandler := hC } with
    | err e t =>
      exact ⟨e, t, by simp [Bind.bind, SolanaM.bind, hPre],
        (cpiFree_ewoCrankPre ACC_MEM_LO _).2 e t hPre⟩
    | ok r u =>
      obtain ⟨cfg', mkt', _, _, percProg', _, hMs, _, _, _, _, hSt, hPerc, hMkt, _⟩ :=
        ewoCrankPre_ok_facts hB hPre
      simp only [List.cons.injEq] at hMs
      obtain ⟨rfl, rfl, _, _, rfl, _⟩ := hMs
      rcases hBad with ⟨hNeL, hNeS⟩ | hBadP | hBadM
      · rcases hSt with hL | hS
        · exact False.elim (hNeL hL)
        · exact False.elim (hNeS hS)
      · exact False.elim (hBadP hPerc)
      · exact False.elim (hBadM hMkt)
  obtain ⟨e, t, hErr, hTr⟩ := hForCpi cpiH
  obtain ⟨eD, tD, hErrD, _⟩ := hForCpi defaultCpiHandler
  have hDef : Percolator.EwmaOracle.dispatch ACC_MEM_LO
      (serializeTx c (cfg :: mkt :: liveFeed :: ewoPda :: percProg :: rest) sg ix pid) =
      .err eD tD := by
    simpa [ewmaDispatchWith, serializeTx] using hErrD
  exact ⟨⟨e, t, hErr, hTr⟩, ewo_exec_err_accts hDef⟩

end Percolator.Oracles.Proofs
