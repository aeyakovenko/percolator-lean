import Percolator.Oracle.Impl.EwmaDsl
import LeanSVM.Verify.Hygiene

/-!
# Percolator.Oracles.Proofs.EwmaDslEq

Exact refinement of the DSL-backed `ewma_oracle.so` handlers. Each of `handleInitEwmaOracle`,
`handleCrank` and `handleTriggerSettle` is equal, as a function on every input pointer and every
`SvmState`, to the straight-line form kept here (`initRef`, `crankRef`, `settleRef`). The proofs
of the handler promises rewrite with these equalities.
-/

set_option autoImplicit false

namespace Percolator.EwmaOracle

open LeanSVM LeanSVM.Input LeanSVM.Math LeanSVM.CPI Percolator Percolator.OracleAdapter

/-! ### Word-0 patch equals a one-byte `state` store -/

private theorem u32_bytes_roundtrip (b0 b1 b2 b3 : UInt8) :
    let u : UInt32 := b0.toUInt32 ||| (b1.toUInt32 <<< 8) ||| (b2.toUInt32 <<< 16) ||| (b3.toUInt32 <<< 24)
    u.toUInt16.toUInt8 = b0 ∧ (u.toUInt16 >>> 8).toUInt8 = b1 ∧
    (u >>> 16).toUInt16.toUInt8 = b2 ∧ ((u >>> 16).toUInt16 >>> 8).toUInt8 = b3 := by
  have hGe : ∀ (b : UInt8) (k : Nat), 8 ≤ k → b.toBitVec.getLsbD k = false :=
    fun b k hk => BitVec.getLsbD_of_ge b.toBitVec k hk
  refine ⟨?_, ?_, ?_, ?_⟩
  · apply UInt8.toBitVec_inj.mp
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [UInt16.toBitVec_toUInt8, UInt32.toBitVec_toUInt16, UInt32.toBitVec_or,
      UInt32.toBitVec_shiftLeft, UInt8.toBitVec_toUInt32, BitVec.getLsbD_setWidth,
      BitVec.getLsbD_or, hi, show i < 16 by omega, show i < 32 by omega, decide_true, Bool.true_and]
    simp [hi, show i < 16 by omega, show i < 24 by omega, show i < 32 by omega]
  · apply UInt8.toBitVec_inj.mp
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [UInt16.toBitVec_toUInt8, UInt16.toBitVec_shiftRight, UInt32.toBitVec_toUInt16,
      UInt32.toBitVec_or, UInt32.toBitVec_shiftLeft, UInt8.toBitVec_toUInt32,
      BitVec.getLsbD_setWidth, hi, decide_true, Bool.true_and]
    simp [hi, show ¬ 8 + i < 8 by omega, show 8 + i < 16 by omega, show i < 16 by omega]
  · apply UInt8.toBitVec_inj.mp
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [UInt16.toBitVec_toUInt8, UInt32.toBitVec_toUInt16, UInt32.toBitVec_shiftRight,
      UInt32.toBitVec_or, UInt32.toBitVec_shiftLeft, UInt8.toBitVec_toUInt32,
      BitVec.getLsbD_setWidth, hi, show i < 16 by omega, decide_true, Bool.true_and]
    simp [hi, hGe _ (16 + i) (by omega), hGe _ (16 + i - 8) (by omega), show ¬ 16 + i < 8 by omega,
      show ¬ 16 + i < 16 by omega, show 16 + i < 24 by omega, show 16 + i < 32 by omega,
      show i < 32 by omega]
  · apply UInt8.toBitVec_inj.mp
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [UInt16.toBitVec_toUInt8, UInt16.toBitVec_shiftRight, UInt32.toBitVec_toUInt16,
      UInt32.toBitVec_shiftRight, UInt32.toBitVec_or, UInt32.toBitVec_shiftLeft,
      UInt8.toBitVec_toUInt32, BitVec.getLsbD_setWidth, hi, decide_true, Bool.true_and]
    simp [hi, hGe _ (16 + (8 + i)) (by omega), hGe _ (16 + (8 + i) - 8) (by omega),
      show 8 + i < 16 by omega, show ¬ 16 + (8 + i) < 8 by omega,
      show ¬ 16 + (8 + i) < 16 by omega, show ¬ 16 + (8 + i) < 24 by omega,
      show 16 + (8 + i) < 32 by omega, show 16 + (8 + i) - 24 = i by omega]

private theorem patchStateWord0_halves (lo hi : UInt32) (st : UInt8) :
    let w := patchStateWord0 (lo.toUInt64 ||| (hi.toUInt64 <<< 32)) st
    w.toUInt32 = lo ∧ (w >>> 32).toUInt32 = ((hi &&& 0xFFFFFF00) ||| st.toUInt32) := by
  dsimp only [patchStateWord0]
  have hMaskLow : ∀ (j : Fin 32), (0xFFFFFF00FFFFFFFF#64 : BitVec 64).getLsbD j.val = true := by
    decide
  have hMaskHigh : ∀ (j : Fin 32),
      (0xFFFFFF00FFFFFFFF#64 : BitVec 64).getLsbD (32 + j.val) =
        (0xFFFFFF00#32 : BitVec 32).getLsbD j.val := by
    decide
  constructor
  · apply UInt32.toBitVec_inj.mp
    apply BitVec.eq_of_getLsbD_eq
    intro i hiLt
    simp only [UInt64.toBitVec_toUInt32, UInt64.toBitVec_or, UInt64.toBitVec_and,
      UInt64.toBitVec_shiftLeft, UInt32.toBitVec_toUInt64, UInt8.toBitVec_toUInt64,
      BitVec.getLsbD_setWidth, BitVec.getLsbD_or, BitVec.getLsbD_and,
      hiLt, show i < 64 by omega, decide_true, Bool.true_and]
    simp [hiLt, show i < 64 by omega, hMaskLow ⟨i, hiLt⟩]
  · apply UInt32.toBitVec_inj.mp
    apply BitVec.eq_of_getLsbD_eq
    intro i hiLt
    have hGe32 : (lo.toBitVec).getLsbD (32 + i) = false :=
      BitVec.getLsbD_of_ge lo.toBitVec (32 + i) (by omega)
    have hMH : (0xFFFFFF00FFFFFFFF#64 : BitVec 64)[32 + i]'(by omega) =
        (0xFFFFFF00#32 : BitVec 32)[i]'hiLt := hMaskHigh ⟨i, hiLt⟩
    simp only [UInt64.toBitVec_toUInt32, UInt64.toBitVec_shiftRight, UInt64.toBitVec_or,
      UInt64.toBitVec_and, UInt64.toBitVec_shiftLeft, UInt32.toBitVec_toUInt64,
      UInt8.toBitVec_toUInt64, UInt32.toBitVec_or, UInt32.toBitVec_and, UInt8.toBitVec_toUInt32,
      BitVec.getLsbD_setWidth, BitVec.getLsbD_or, BitVec.getLsbD_and,
      hiLt, decide_true, Bool.true_and]
    simp [hiLt, show ¬ 32 + i < 32 by omega, show 32 + i < 64 by omega,
      show i < 64 by omega, hMH]

private theorem writeU32_readU32_eq (s : SvmState) (p : Ptr) :
    s.writeU32 p (s.readU32 p) = s := by
  have hb := u32_bytes_roundtrip (s.mem p) (s.mem (p + 1)) (s.mem (p + 2)) (s.mem (p + 3))
  have h21 : p + 2 + 1 = p + 3 := by
    rw [UInt64.add_assoc]
    rfl
  cases s with
  | mk mem _ _ _ _ _ _ _ _ _ _ _ =>
    simp only [SvmState.writeU32, SvmState.writeU16, SvmState.writeU8, SvmState.readU32]
    congr 1
    funext a
    rw [h21, hb.1, hb.2.1, hb.2.2.1, hb.2.2.2]
    by_cases h3 : a = p + 3
    · subst h3
      simp
    · by_cases h2 : a = p + 2
      · subst h2
        simp [beq_iff_eq, h3]
      · by_cases h1 : a = p + 1
        · subst h1
          simp [beq_iff_eq, h3, h2]
        · by_cases h0 : a = p
          · subst h0
            simp [beq_iff_eq, h3, h2, h1]
          · simp [beq_iff_eq, h3, h2, h1, h0]

private theorem u32_patch_low_byte (b0 b1 b2 b3 st : UInt8) :
    let u : UInt32 := b0.toUInt32 ||| (b1.toUInt32 <<< 8) ||| (b2.toUInt32 <<< 16) ||| (b3.toUInt32 <<< 24)
    ((u &&& (0xFFFFFF00 : UInt32)) ||| st.toUInt32) =
      st.toUInt32 ||| (b1.toUInt32 <<< 8) ||| (b2.toUInt32 <<< 16) ||| (b3.toUInt32 <<< 24) := by
  have hGe8 : ∀ (b : UInt8) (k : Nat), 8 ≤ k → b.toBitVec.getLsbD k = false :=
    fun b k hk => BitVec.getLsbD_of_ge b.toBitVec k hk
  have hM0 : ∀ (j : Fin 8), (0xFFFFFF00#32 : BitVec 32)[j.val]'(by omega) = false := by decide
  have hM1 : ∀ (j : Fin 32), 8 ≤ j.val → (0xFFFFFF00#32 : BitVec 32)[j.val] = true := by decide
  apply UInt32.toBitVec_inj.mp
  apply BitVec.eq_of_getLsbD_eq
  intro i hiLt
  simp only [UInt32.toBitVec_or, UInt32.toBitVec_and, UInt32.toBitVec_shiftLeft,
    UInt8.toBitVec_toUInt32, BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_setWidth,
    hiLt, decide_true, Bool.true_and]
  by_cases h8 : i < 8
  · simp [hM0 ⟨i, h8⟩, h8, hiLt, show i < 16 by omega, show i < 24 by omega]
  · simp [hM1 ⟨i, hiLt⟩ (show 8 ≤ i by omega), hGe8 _ i (by omega), h8, hiLt]

private theorem writeU64_patchStateWord0_eq_writeU8 (s : SvmState) (p : Ptr) (st : UInt8) :
    s.writeU64 p (patchStateWord0 (s.readU64 p) st) =
      s.writeU8 (p + 4) st := by
  have hh := patchStateWord0_halves (s.readU32 p) (s.readU32 (p + 4)) st
  simp only [SvmState.writeU64, SvmState.readU64]
  rw [hh.1, hh.2, writeU32_readU32_eq]
  have hPatch : ((s.readU32 (p + 4) &&& (0xFFFFFF00 : UInt32)) ||| st.toUInt32) =
      st.toUInt32 ||| ((s.mem (p + 4 + 1)).toUInt32 <<< 8) |||
      ((s.mem (p + 4 + 2)).toUInt32 <<< 16) ||| ((s.mem (p + 4 + 3)).toUInt32 <<< 24) := by
    unfold SvmState.readU32
    exact u32_patch_low_byte _ _ _ _ st
  rw [hPatch]
  have hb := u32_bytes_roundtrip st (s.mem (p + 4 + 1)) (s.mem (p + 4 + 2)) (s.mem (p + 4 + 3))
  have h421 : p + 4 + 2 + 1 = p + 4 + 3 := by
    rw [UInt64.add_assoc]
    rfl
  cases s with
  | mk mem _ _ _ _ _ _ _ _ _ _ _ =>
    simp only [SvmState.writeU32, SvmState.writeU16, SvmState.writeU8]
    congr 1
    funext a
    rw [h421, hb.1, hb.2.1, hb.2.2.1, hb.2.2.2]
    by_cases h3 : a = p + 4 + 3
    · subst h3
      simp [beq_iff_eq, show p + 4 + 3 ≠ p + 4 by
        intro heq
        have := congrArg UInt64.toNat heq
        rw [UInt64.toNat_add] at this
        change ((p + 4).toNat + 3) % 2 ^ 64 = (p + 4).toNat at this
        have hlt := (p + 4).toNat_lt
        omega]
    · by_cases h2 : a = p + 4 + 2
      · subst h2
        simp [beq_iff_eq, h3, show p + 4 + 2 ≠ p + 4 by
          intro heq
          have := congrArg UInt64.toNat heq
          rw [UInt64.toNat_add] at this
          change ((p + 4).toNat + 2) % 2 ^ 64 = (p + 4).toNat at this
          have hlt := (p + 4).toNat_lt
          omega]
      · by_cases h1 : a = p + 4 + 1
        · subst h1
          simp [beq_iff_eq, h3, h2, show p + 4 + 1 ≠ p + 4 by
            intro heq
            have := congrArg UInt64.toNat heq
            rw [UInt64.toNat_add] at this
            change ((p + 4).toNat + 1) % 2 ^ 64 = (p + 4).toNat at this
            have hlt := (p + 4).toNat_lt
            omega]
        · by_cases h0 : a = p + 4
          · subst h0
            simp [beq_iff_eq, h3, h2, h1]
          · simp [beq_iff_eq, h3, h2, h1, h0]

private theorem writeU8_comm (s : SvmState) (a b : UInt64) (v w : UInt8) (h : a ≠ b) :
    (s.writeU8 a v).writeU8 b w = (s.writeU8 b w).writeU8 a v := by
  cases s
  simp only [SvmState.writeU8]
  congr 1
  funext x
  by_cases hb : x = b
  · subst hb
    simp [h.symm]
  · by_cases ha : x = a
    · subst ha
      simp [hb]
    · simp [ha, hb]

/-! ### Commit and normalisation lemmas -/

private theorem state_ne (d : UInt64) (k : UInt64) (hk : k ≠ 4) : d + 4 ≠ d + k := fun h =>
  hk (UInt64.add_right_inj d |>.mp h).symm

theorem ite_bind_dsl {α β : Type} (c : Prop) [Decidable c] (a b : SolanaM α) (f : α → SolanaM β) :
    ((if c then a else b) >>= f) = if c then a >>= f else b >>= f := by
  split
  all_goals rfl

theorem ite_storeU8_dsl (c : Prop) [Decidable c] (d o : UInt64) (a b : UInt8) :
    (if c then storeU8 d o a else storeU8 d o b) = storeU8 d o (if c then a else b) := by
  split
  all_goals rfl

theorem require_len_dsl (n e : UInt64) : SolanaM.require (decide (n ≥ 0)) e = pure () := by
  have h : n ≥ 0 := UInt64.le_iff_toNat_le.mpr (Nat.zero_le _)
  simp only [h, decide_true]
  rfl

theorem bind_done (m : SolanaM Unit) : (m >>= fun _ => pure ()) = m := by
  funext s
  change SolanaM.bind m (fun _ => SolanaM.pure ()) s = m s
  unfold SolanaM.bind SolanaM.pure
  cases m s
  all_goals rfl

theorem live_commit (d a b v : UInt64) (c : Prop) [Decidable c] :
    (if c then
        storeU64 d EwoOff.ewmaPrice a >>= fun _ => storeU64 d EwoOff.lastCrankSlot b >>= fun _ =>
        storeU64 d EwoOff.lastLivePrice v
      else storeU64 d EwoOff.ewmaPrice a >>= fun _ => storeU64 d EwoOff.lastCrankSlot b) =
    (storeU64 d EwoOff.ewmaPrice a >>= fun _ => storeU64 d EwoOff.lastCrankSlot b >>= fun _ =>
      if c then storeU64 d EwoOff.lastLivePrice v else pure ()) := by
  split
  all_goals simp only [bind_done]

theorem settle_commit (d x : UInt64) (c : Prop) [Decidable c] (u v : UInt8) :
    (loadU64 d >>= fun w =>
      if c then storeU64 d 0 (patchStateWord0 w u) >>= fun _ => storeU64 d EwoOff.settledPrice x
      else storeU64 d 0 (patchStateWord0 w v) >>= fun _ => storeU64 d EwoOff.settledPrice x) =
    (storeU64 d EwoOff.settledPrice x >>= fun _ =>
      if c then storeU8 d EwoOff.state u else storeU8 d EwoOff.state v) := by
  funext s
  have h0 : d + 0 = d := UInt64.add_zero d
  have h4 : d + EwoOff.state = d + 4 := rfl
  by_cases hc : c
  all_goals simp only [hc, ↓reduceIte, Bind.bind, SolanaM.bind, loadU64, rawLoadU64, storeU64,
    rawStoreU64, storeU8, rawStoreU8]
  all_goals rw [h0, h4, writeU64_patchStateWord0_eq_writeU8]
  all_goals unfold EwoOff.settledPrice
  all_goals generalize s = t
  all_goals refine congrArg (SvmStep.ok ()) ?_
  all_goals simp only [SvmState.writeU64, SvmState.writeU32, SvmState.writeU16, UInt64.add_assoc]
  all_goals repeat rw [writeU8_comm _ (d + 4) _ _ _ (state_ne d _ (by decide))]

theorem settling_commit (d a b : UInt64) (v : UInt8) (c : Prop) [Decidable c] :
    (loadU64 d >>= fun w =>
      if c then
        storeU64 d 0 (patchStateWord0 w v) >>= fun _ => storeU64 d EwoOff.ewmaPrice a >>= fun _ =>
        storeU64 d EwoOff.lastCrankSlot b
      else
        storeU64 d EwoOff.ewmaPrice a >>= fun _ => storeU64 d EwoOff.lastCrankSlot b) =
    (storeU64 d EwoOff.ewmaPrice a >>= fun _ => storeU64 d EwoOff.lastCrankSlot b >>= fun _ =>
      if c then storeU8 d EwoOff.state v else pure ()) := by
  funext s
  by_cases hc : c
  all_goals simp only [hc, ↓reduceIte, Bind.bind, SolanaM.bind, Pure.pure, SolanaM.pure, loadU64,
    rawLoadU64, storeU64, rawStoreU64, storeU8, rawStoreU8]
  have h0 : d + 0 = d := UInt64.add_zero d
  have h4 : d + EwoOff.state = d + 4 := rfl
  rw [h0, h4, writeU64_patchStateWord0_eq_writeU8]
  unfold EwoOff.ewmaPrice EwoOff.lastCrankSlot
  generalize s = t
  refine congrArg (SvmStep.ok ()) ?_
  simp only [SvmState.writeU64, SvmState.writeU32, SvmState.writeU16, UInt64.add_assoc]
  repeat rw [writeU8_comm _ (d + 4) _ _ _ (state_ne d _ (by decide))]

/-- Op 0 as straight-line loads and stores. -/
def initRef (input : Ptr) : SolanaM Unit := do
  let (n, cfg, ix, progId) ← parseIxOnly input
  SolanaM.require (n >= 5) Err.notEnoughAccountKeys
  SolanaM.require (ix.len >= 72) Err.invalidInstructionData
  let ewoPda   ← AccountView.nextCursor cfg
  let percProg ← AccountView.nextCursor ewoPda
  let mkt      ← AccountView.nextCursor percProg
  let liveFeed ← AccountView.nextCursor mkt

  SolanaM.require ((← rawLoadU8 cfg) == ABI.nonDupMarker &&
                   (← rawLoadU8 ewoPda) == ABI.nonDupMarker &&
                   (← rawLoadU8 percProg) == ABI.nonDupMarker &&
                   (← rawLoadU8 mkt) == ABI.nonDupMarker &&
                   (← rawLoadU8 liveFeed) == ABI.nonDupMarker) PErr.aliasedAccounts
  SolanaM.require (← AccountView.isSigner cfg) Err.missingRequiredSignature
  SolanaM.require (← AccountView.isWritable cfg) Err.invalidAccountData
  SolanaM.require (← pubkeyEq (AccountView.ownerPtr cfg) progId) Err.illegalOwner
  SolanaM.require ((← AccountView.lamports cfg) != 0) Err.accountNotRentExempt
  SolanaM.require ((← AccountView.lamports liveFeed) != 0) Err.accountNotRentExempt
  SolanaM.require ((← AccountView.dataLen cfg) == EwoOff.size) Err.invalidAccountData
  SolanaM.require ((← loadU32 (AccountView.dataPtr cfg) EwoOff.magic) == 0) Err.accountAlreadyInitialized

  SolanaM.require (← AccountView.isExecutable percProg) PErr.invalidParams
  SolanaM.require (!(← pubkeyEq (AccountView.keyPtr percProg) progId)) PErr.invalidParams

  let pdaBump          ← loadU8  ix.ptr 1
  let mode             ← loadU8  ix.ptr 2
  let feedKind         ← loadU8  ix.ptr 3
  let settleFeedKind   ← loadU8  ix.ptr 4
  let ahBandBps        ← loadU16 ix.ptr 5
  let maxFeedAge       ← loadU64 ix.ptr 8
  let maxConfBps       ← loadU64 ix.ptr 16
  let markHorizonSlots ← loadU64 ix.ptr 24
  let expirySlot       ← loadU64 ix.ptr 32
  let minSettlePrice   ← loadU64 ix.ptr 40
  let maxSettlePrice   ← loadU64 ix.ptr 48
  let settleMaxAge     ← loadU64 ix.ptr 56
  let settleMaxConfBps ← loadU64 ix.ptr 64
  -- Grok R18 M2: cap ages at `OracleAdapter`'s `MAX_ORACLE_STALENESS` (blocks `u64::MAX` forever-fresh).
  SolanaM.require (maxFeedAge <= 9000) PErr.invalidParams
  SolanaM.require (settleMaxAge <= 9000) PErr.invalidParams
  SolanaM.require (ahBandBps.toUInt64 <= BPS_DEN) PErr.invalidParams

  -- Verify `ewoPda` is non-signer SHA-256 PDA `["ewo", cfg.key, pdaBump]`!
  verifyEwoPda cfg ewoPda pdaBump progId

  -- Verify `mkt` is an active Percolator market owned by `percProg` with `mkt.oracleAuth == ewoPda`!
  SolanaM.require (← pubkeyEq (AccountView.ownerPtr mkt) (AccountView.keyPtr percProg)) Err.illegalOwner
  SolanaM.require ((← AccountView.dataLen mkt) == MktOff.size) Err.invalidAccountData
  let mData := AccountView.dataPtr mkt
  SolanaM.require ((← loadU32 mData MktOff.magic) == MAGIC_MARKET) PErr.invalidMagic
  SolanaM.require ((← loadU8  mData MktOff.status) == STATUS_ACTIVE) PErr.invalidStatus
  SolanaM.require (← pubkeyEq (mData + MktOff.oracleAuth) (AccountView.keyPtr ewoPda)) PErr.unauthorized

  -- Validate mode, feed kinds & bounds!
  SolanaM.require (mode == MODE_AFTER_HOURS || mode == MODE_TERMINAL) PErr.invalidParams
  SolanaM.require (feedKind <= FEED_SWITCHBOARD) OErr.badFeedFormat
  SolanaM.require (maxFeedAge >= 1 && maxConfBps <= BPS_DEN &&
                   markHorizonSlots >= 1 && markHorizonSlots <= MAX_MARK_HORIZON_SLOTS) PErr.invalidParams
  if mode == MODE_TERMINAL then
    SolanaM.require (settleFeedKind <= FEED_SWITCHBOARD) OErr.badFeedFormat
    SolanaM.require (settleMaxAge >= 1 && settleMaxConfBps <= BPS_DEN &&
                     minSettlePrice >= BPS_DEN && minSettlePrice <= maxSettlePrice &&
                     maxSettlePrice <= MAX_PRICE) PErr.invalidParams

  -- EV≤0 after-hours fee-budget enforcement directly from `Market`!
  let initMark    ← loadU64 mData MktOff.markPrice
  let rawMaxMove  ← loadU64 mData MktOff.maxMoveBps
  let tradeFeeBps ← loadU64 mData MktOff.tradeFeeBps
  let fundingCfg  ← loadU64 mData MktOff.fundingCfg
  SolanaM.require (initMark >= BPS_DEN && initMark <= MAX_PRICE &&
                   rawMaxMove >= 2 && rawMaxMove <= BPS_DEN &&
                   tradeFeeBps <= BPS_DEN &&
                   fundingCfg != 0) PErr.invalidParams
  let maxFundBps  := (fundingCfg >>> 32) &&& 0xFFFF
  let decaySlots  := (fundingCfg >>> 48) &&& 0xFFFF
  SolanaM.require (tradeFeeBps > 0 && decaySlots >= 1 && maxFundBps <= MAX_FUND_8H_BPS) EErr.badFeeBudget
  SolanaM.require (evBudgetOkU64 rawMaxMove maxFundBps decaySlots tradeFeeBps markHorizonSlots) EErr.badFeeBudget
  let imBps       ← loadU64 mData MktOff.imBps
  let mmBps       ← loadU64 mData MktOff.mmBps
  SolanaM.require (bandFits ahBandBps.toUInt64 imBps mmBps) PErr.invalidParams

  let settleFeed ← if n >= 6 then do
      let sf ← AccountView.nextCursor liveFeed
      SolanaM.require ((← rawLoadU8 sf) == ABI.nonDupMarker) PErr.aliasedAccounts
      SolanaM.require ((← AccountView.lamports sf) != 0) Err.accountNotRentExempt
      pure sf
    else pure liveFeed

  let (curSlot, _) ← getClockSlotAndTs
  let d := AccountView.dataPtr cfg
  zeroWords d 0 (EwoOff.size >>> 3)
  let mut flags : UInt8 := 0
  if ix.len >= 104 then
    let f0 ← loadU64 ix.ptr 72
    let f1 ← loadU64 ix.ptr 80
    let f2 ← loadU64 ix.ptr 88
    let f3 ← loadU64 ix.ptr 96
    if (f0 ||| f1 ||| f2 ||| f3) != 0 then
      pubkeyCopy (d + EwoOff.liveFeedId) (ix.ptr + 72)
      flags := flags ||| FLAG_PIN_LIVE_FID
  if ix.len >= 136 then
    let s0 ← loadU64 ix.ptr 104
    let s1 ← loadU64 ix.ptr 112
    let s2 ← loadU64 ix.ptr 120
    let s3 ← loadU64 ix.ptr 128
    if (s0 ||| s1 ||| s2 ||| s3) != 0 then
      pubkeyCopy (d + EwoOff.settleFeedId) (ix.ptr + 104)
      flags := flags ||| FLAG_PIN_SETTLE_FID

  storeU32 d EwoOff.magic            MAGIC_EWMA_ORACLE
  storeU8  d EwoOff.state            STATE_LIVE
  storeU8  d EwoOff.pdaBump          pdaBump
  storeU8  d EwoOff.feedKind         feedKind
  storeU8  d EwoOff.settleFeedKind   settleFeedKind
  storeU8  d EwoOff.flags            flags
  storeU8  d EwoOff.mode             mode
  storeU16 d EwoOff.ahBandBps        ahBandBps
  pubkeyCopy (d + EwoOff.percProg)        (AccountView.keyPtr percProg)
  pubkeyCopy (d + EwoOff.market)          (AccountView.keyPtr mkt)
  pubkeyCopy (d + EwoOff.liveFeed)        (AccountView.keyPtr liveFeed)
  pubkeyCopy (d + EwoOff.liveFeedOwner)   (AccountView.ownerPtr liveFeed)
  pubkeyCopy (d + EwoOff.settleFeed)      (AccountView.keyPtr settleFeed)
  pubkeyCopy (d + EwoOff.settleFeedOwner) (AccountView.ownerPtr settleFeed)
  storeU64 d EwoOff.maxFeedAge       maxFeedAge
  storeU64 d EwoOff.maxConfBps       maxConfBps
  storeU64 d EwoOff.markHorizonSlots markHorizonSlots
  storeU64 d EwoOff.expirySlot       expirySlot
  storeU64 d EwoOff.minSettlePrice   minSettlePrice
  storeU64 d EwoOff.maxSettlePrice   maxSettlePrice
  storeU64 d EwoOff.settleMaxAge     settleMaxAge
  storeU64 d EwoOff.settleMaxConfBps settleMaxConfBps
  storeU64 d EwoOff.ewmaPrice        initMark
  storeU64 d EwoOff.settledPrice     0
  storeU64 d EwoOff.lastCrankSlot    curSlot
  storeU64 d EwoOff.decaySlots       decaySlots
  storeU64 d EwoOff.lastLivePrice    initMark

/-- Op 1 as straight-line loads and stores. -/
def crankRef (input : Ptr) : SolanaM Unit := do
  let (n, cfg, _, progId) ← parseIxOnly input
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
    -- `STATE_LIVE (0)`: check live birth-pinned feed first, fall back to EV≤0 after-hours EWMA drift!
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
        -- After-hours EWMA takeover from `mkt.premiumEwma`!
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
    -- C-1 fix: a dead / wide-conf feed with a zero-drift step must NOT CPI a no-op `UpdateOracle`
    -- (it would refresh `lastOracleSlot` forever and permanently block `Op 14 StartWindDown`).
    if !(rawP > 0 && liveConfOk) && !isEmpty then
      SolanaM.require (nextMark != curMark) OErr.feedStale
    cpiUpdateOracle cfg mkt ewoPda percProg nextMark bump
    storeU64 d EwoOff.ewmaPrice     nextMark
    storeU64 d EwoOff.lastCrankSlot curSlot
    if rawP > 0 && liveConfOk then
      let flooredP := if rawP < BPS_DEN then BPS_DEN else rawP
      storeU64 d EwoOff.lastLivePrice flooredP

/-- Op 2 as straight-line loads and stores. -/
def settleRef (input : Ptr) : SolanaM Unit := do
  let (n, cfg, _, progId) ← parseIxOnly input
  SolanaM.require (n >= 4) Err.notEnoughAccountKeys
  let mkt        ← AccountView.nextCursor cfg
  let settleFeed ← AccountView.nextCursor mkt
  let percProg   ← AccountView.nextCursor settleFeed

  SolanaM.require ((← rawLoadU8 cfg) == ABI.nonDupMarker &&
                   (← rawLoadU8 mkt) == ABI.nonDupMarker &&
                   (← rawLoadU8 settleFeed) == ABI.nonDupMarker &&
                   (← rawLoadU8 percProg) == ABI.nonDupMarker) PErr.aliasedAccounts
  SolanaM.require (← AccountView.isWritable cfg) Err.invalidAccountData
  SolanaM.require (← pubkeyEq (AccountView.ownerPtr cfg) progId) Err.illegalOwner
  SolanaM.require ((← AccountView.dataLen cfg) == EwoOff.size) Err.invalidAccountData
  let d := AccountView.dataPtr cfg
  SolanaM.require ((← loadU32 d EwoOff.magic) == MAGIC_EWMA_ORACLE) PErr.invalidMagic
  SolanaM.require ((← loadU8  d EwoOff.mode) == MODE_TERMINAL) EErr.notTerminalMode
  SolanaM.require ((← loadU8  d EwoOff.state) == STATE_LIVE) EErr.alreadySettling

  SolanaM.require (← pubkeyEq (AccountView.keyPtr percProg) (d + EwoOff.percProg)) OErr.progMismatch
  SolanaM.require (← pubkeyEq (AccountView.keyPtr mkt) (d + EwoOff.market)) PErr.marketMismatch
  SolanaM.require (← pubkeyEq (AccountView.ownerPtr mkt) (AccountView.keyPtr percProg)) Err.illegalOwner
  SolanaM.require ((← AccountView.dataLen mkt) == MktOff.size) Err.invalidAccountData
  let mData := AccountView.dataPtr mkt
  SolanaM.require ((← loadU32 mData MktOff.magic) == MAGIC_MARKET) PErr.invalidMagic
  -- F2: only an ACTIVE market may latch settlement (blocks `WINDDOWN` / `RESOLVED`).
  SolanaM.require ((← loadU8 mData MktOff.status) == STATUS_ACTIVE) PErr.invalidStatus

  let (curSlot, curTs) ← getClockSlotAndTs
  let expirySlot ← loadU64 d EwoOff.expirySlot
  SolanaM.require (curSlot >= expirySlot) EErr.notExpired

  let sFeedKind  ← loadU8  d EwoOff.settleFeedKind
  let flags      ← loadU8  d EwoOff.flags
  let sMaxAgeCfg ← loadU64 d EwoOff.settleMaxAge
  let maxFeedAge ← loadU64 d EwoOff.maxFeedAge
  let liveKind   ← loadU8  d EwoOff.feedKind
  -- F1: when both feeds share a kind (same age unit) freshness is bounded by BOTH `settleMaxAge`
  -- and `maxFeedAge`, across kinds (Pyth seconds vs Chainlink/Switchboard slots) `min` would mix
  -- units, so the settle feed uses its own `settleMaxAge` only (#56 #17).
  let sMaxAge    := if sFeedKind != liveKind || sMaxAgeCfg < maxFeedAge then sMaxAgeCfg else maxFeedAge
  let sMaxConf   ← loadU64 d EwoOff.settleMaxConfBps
  let (sPrice, sConf) ← parseOracleFeed settleFeed
    (d + EwoOff.settleFeed) (d + EwoOff.settleFeedOwner) (d + EwoOff.settleFeedId)
    sFeedKind ((flags &&& FLAG_PIN_SETTLE_FID) != 0) false sMaxAge curSlot curTs
  -- Require the terminating feed's on-chain publish/posted slot to be `>= expirySlot`
  -- (prevents settling at `expirySlot` using a stale pre-expiry quote still inside `sMaxAge`!).
  let sfData := AccountView.dataPtr settleFeed
  let pubSlot ←
    if sFeedKind == FEED_CUSTOM then loadU64 sfData FeedOff.publishSlot
    else if sFeedKind == FEED_PYTH_V2 then loadU64 sfData PythOff.postedSlot
    else if sFeedKind == FEED_CHAINLINK then do
      let liveLen := (← loadU32 sfData ChainlinkOff.liveLength).toUInt64
      let liveCur := (← loadU32 sfData ChainlinkOff.liveCursor).toUInt64
      let idx := (liveCur + liveLen - 1) % liveLen
      let entryOff := ChainlinkOff.headerTotal + idx * ChainlinkOff.entrySize
      loadU64 sfData (entryOff + ChainlinkOff.entrySlot)
    else loadU64 sfData SwitchboardOff.resSlot
  SolanaM.require (pubSlot >= expirySlot) EErr.notExpired
  -- #50 #1: `postedSlot` is keeper-chosen, so also bound the Pyth `publishTime` age by the slots
  -- elapsed since expiry (<= 3 slots/s): the quote was published at/after `expirySlot`.
  -- (A future-dated `publishTime` within the parser's 30s tolerance is age 0.)
  if sFeedKind == FEED_PYTH_V2 then
    let pubTime ← loadU64 sfData PythOff.publishTime
    SolanaM.require (pubTime > curTs || curTs - pubTime <= (curSlot - expirySlot) / 3) EErr.notExpired
  let maxSC ← mulDiv64 sPrice sMaxConf BPS_DEN
  SolanaM.require (sConf <= maxSC) OErr.feedWideConf

  let minP ← loadU64 d EwoOff.minSettlePrice
  let maxP ← loadU64 d EwoOff.maxSettlePrice
  SolanaM.require (sPrice >= minP && sPrice <= maxP) EErr.badSettlePrice

  let curMark ← loadU64 mData MktOff.markPrice
  storeU64 d EwoOff.settledPrice sPrice
  if curMark == sPrice then
    storeU8 d EwoOff.state STATE_TERMINATED
  else
    storeU8 d EwoOff.state STATE_SETTLING

/-! ### Equalities -/

theorem handleTriggerSettle_eq_ref : handleTriggerSettle = settleRef := by
  funext input s
  unfold handleTriggerSettle settleRef
  simp only [settlePrefix, settleHead, feedPubSlot, requirePythPublishFresh,
    LeanSVM.Verify.DslEvent.verifiedBody, LeanSVM.Verify.DslEvent.slot4_0,
    LeanSVM.Verify.DslEvent.slot4_1, LeanSVM.Verify.DslEvent.slot4_2,
    LeanSVM.Verify.DslEvent.slot4_3, settle_commit, ite_bind_dsl, require_len_dsl, bind_done,
    bind_assoc, pure_bind]

theorem handleCrank_eq_ref : handleCrank = crankRef := by
  funext input s
  unfold handleCrank crankRef
  simp only [settlingPrefix, livePrefix, crankHead, LeanSVM.Verify.DslEvent.verifiedBody,
    LeanSVM.Verify.DslEvent.slot5_0, LeanSVM.Verify.DslEvent.slot5_1, LeanSVM.Verify.DslEvent.slot5_2,
    LeanSVM.Verify.DslEvent.slot5_3, LeanSVM.Verify.DslEvent.slot5_4, ite_bind_dsl, require_len_dsl,
    settling_commit, live_commit, bind_done, bind_assoc, pure_bind]

theorem handleInitEwmaOracle_eq_ref : handleInitEwmaOracle = initRef := by
  funext input
  unfold handleInitEwmaOracle initRef
  dsimp only [initPrefix, initCfgHead, initMarketGuards, LeanSVM.Verify.DslEvent.verifiedBody,
    LeanSVM.Verify.DslEvent.slot5_0, LeanSVM.Verify.DslEvent.slot5_1, LeanSVM.Verify.DslEvent.slot5_2,
    LeanSVM.Verify.DslEvent.slot5_3, LeanSVM.Verify.DslEvent.slot5_4]
  repeat' first
    | with_reducible rfl
    | rw [bind_assoc]
    | rw [pure_bind]
    | rw [require_len_dsl]
    | rw [bind_done]
    | rw [ite_bind_dsl]
    | with_reducible refine bind_congr (fun _ => ?_)
    | split
    | dsimp only
  all_goals simp only [ite_bind_dsl, bind_done, bind_assoc, pure_bind]

#eval LeanSVM.Verify.Hygiene.auditCurrentModule "Percolator.EwmaOracle."

end Percolator.EwmaOracle
