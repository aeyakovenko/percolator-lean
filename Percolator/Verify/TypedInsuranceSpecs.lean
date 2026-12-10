/- Compiled insurance-handler contracts and their refinement into insurance pool traces. -/
import Percolator.Layout
import LeanSVM.Verify
import Percolator.InsuranceModule
import LeanSVM.Verify.TypedArrayExt
import LeanSVM.Verify.TypedStruct
import LeanSVM.Verify.TypedAccounts
import LeanSVM.Verify.TypedCpi
import LeanSVM.Verify.ProRata
import LeanSVM.Verify.SharePool
import LeanSVM.Verify.MathSpecs
import LeanSVM.Verify.SvmPeel
import LeanSVM.Verify.CalleeLink

namespace Percolator.Verify.TypedInsuranceSpecs

open LeanSVM hiding addU64At subU64At requireNonDup requireSigner requireWritable requireKeyEq requireKeyNe getClockSlot
open LeanSVM.Verify LeanSVM.Verify.DoStep LeanSVM.Verify.MathSpecs LeanSVM.Input
open Percolator Percolator.InsuranceModule Percolator.Verify

/-! ### Handler execution lemmas -/

private theorem rqD_of_kind {input : Ptr} {k : UInt8} {g : UInt8 → Ptr → SolanaM Unit} {s s' : SvmState}
    (hK : peekPoolKind input s = .ok k s) (h : (peekPoolKind input >>= fun k' => g k' input) s = .ok () s') :
    g k input s = .ok () s' := by
  obtain ⟨k', s1, hp, h'⟩ := (do_bind_ok_iff ..).mp h
  obtain ⟨rfl, rfl⟩ := SvmStep.ok.inj (hK.symm.trans hp)
  exact h'

/-- When the peeked `poolKind` is `k` the dispatching wrapper behaves exactly like the `k`-specialised handler. -/
theorem handleDeposit_of_kind {input : Ptr} {k : UInt8} {s s' : SvmState}
    (hK : peekPoolKind input s = .ok k s) (h : handleDeposit input s = .ok () s') :
    handleDepositK k input s = .ok () s' := rqD_of_kind hK h

theorem handleWithdraw_of_kind {input : Ptr} {k : UInt8} {s s' : SvmState}
    (hK : peekPoolKind input s = .ok k s) (h : handleWithdraw input s = .ok () s') :
    handleWithdrawK k input s = .ok () s' := rqD_of_kind hK h

theorem handleRequestWithdraw_of_kind {input : Ptr} {k : UInt8} {s s' : SvmState}
    (hK : peekPoolKind input s = .ok k s) (h : handleRequestWithdraw input s = .ok () s') :
    handleRequestWithdrawK k input s = .ok () s' := rqD_of_kind hK h

theorem poolCashOff_zero : poolCashOff 0 = MktOff.insurance := by simp [poolCashOff]
theorem poolDepositOp_zero : poolDepositOp 0 = IxOp.depositInsurance := by simp [poolDepositOp]
theorem poolWithdrawOp_zero : poolWithdrawOp 0 = IxOp.withdrawInsurance := by simp [poolWithdrawOp]
theorem poolTag_zero : poolTag 0 = TAG_INS_POOL := by simp [poolTag]

theorem requestNav_zero (mData : Ptr) : requestNav 0 mData = (do
    checkedAdd64 (← loadU64 mData MktOff.insurance) (← loadU64 mData MktOff.insFronted)) := by
  simp [requestNav]

/-- The reincarnation guard only reads: success leaves the state unchanged and proves `pool.marketId = mkt.marketId`. -/
theorem requireMarketId_ok {p m : Ptr} {s t : SvmState} (h : requireMarketId p m s = .ok () t) :
    t = s ∧ s.readU64 (p + InsPoolOff.marketId) = s.readU64 (m + MktOff.marketId) := by
  unfold requireMarketId at h
  obtain ⟨_, _, h1, h⟩ := (do_bind_ok_iff ..).mp h
  obtain ⟨rfl, rfl⟩ := (loadU64_ok_iff ..).mp h1
  obtain ⟨_, _, h2, h⟩ := (do_bind_ok_iff ..).mp h
  obtain ⟨rfl, rfl⟩ := (loadU64_ok_iff ..).mp h2
  obtain ⟨hr, rfl⟩ := (do_require_ok_iff ..).mp h
  exact ⟨rfl, beq_iff_eq.mp hr⟩

/-- For an insurance pool the outlined NAV helper is exactly the original inline `I + F` / `maxFrontBps` prefix. -/
theorem depositNav_zero_bind {β : Type} (mData : Ptr) (f : UInt64 → SolanaM β) :
    (depositNav 0 mData >>= f) = (do
      let ins ← loadU64 mData MktOff.insurance
      let fronted ← loadU64 mData MktOff.insFronted
      let nav ← checkedAdd64 ins fronted
      let maxFrontBps ← loadU16 mData MktOff.maxFrontBps
      let maxF ← Math.mulDiv64 nav maxFrontBps.toUInt64 BPS_DEN
      SolanaM.require (fronted <= maxF) PErr.invalidParams
      f nav) := by
  simp [depositNav, bind_assoc]

/-- Pointer range `[p, p + len)` resides in Agave account/input memory (`≥ STACK_MEM_HI`) without 64-bit wrap. -/
def inAccMem (p : Ptr) (len : Nat) : Prop :=
  STACK_MEM_HI.toNat ≤ p.toNat ∧ p.toNat + len < 2 ^ 64

theorem inAccMem_sub {p off : UInt64} {len w : Nat}
    (hM : inAccMem p len) (hFit : off.toNat + w ≤ len) : inAccMem (p + off) w := by
  obtain ⟨h1, h2⟩ := hM
  have hAdd := u64_add_toNat_noWrap (a := p) (b := off) (by omega)
  exact ⟨by omega, by omega⟩

private theorem stack_frame_readU64 {s t : SvmState} {p : Ptr}
    (hm : inAccMem p 8) (h : memEqOutside t.mem s.mem (fun x => x.toNat < STACK_MEM_HI.toNat)) :
    t.readU64 p = s.readU64 p :=
  readU64_eq_of_mem_eq_outside (Nat.le_of_lt hm.2) h fun _ hx => Nat.not_lt.mpr (Nat.le_trans hm.1 hx.1)

private theorem stack_frame_readU32 {s t : SvmState} {p : Ptr}
    (hm : inAccMem p 4) (h : memEqOutside t.mem s.mem (fun x => x.toNat < STACK_MEM_HI.toNat)) :
    t.readU32 p = s.readU32 p :=
  readU32_eq_of_mem_eq_outside (Nat.le_of_lt hm.2) h fun _ hx => Nat.not_lt.mpr (Nat.le_trans hm.1 hx.1)

private theorem stack_frame_readPubkey {s t : SvmState} {p : Ptr}
    (hm : inAccMem p 32) (h : memEqOutside t.mem s.mem (fun x => x.toNat < STACK_MEM_HI.toNat)) :
    readPubkey t p = readPubkey s p :=
  readPubkey_eq_of_mem_eq_outside (Nat.le_of_lt hm.2) h fun _ hx => Nat.not_lt.mpr (Nat.le_trans hm.1 hx.1)

private theorem ins_getClockSlot_eq (r : UInt64) (s s' : SvmState)
    (h : InsuranceModule.getClockSlot s = .ok r s') : LeanSVM.getClockSlot s = .ok r s' := by
  unfold InsuranceModule.getClockSlot at h
  unfold LeanSVM.getClockSlot LeanSVM.getClock
  simpa only [bind_ok_iff, require_ok_iff, loadU64_ok_iff, rawLoadU64_ok_iff, u64_add_0] using h

private theorem pubkeyCopy_meta {dst src : Ptr} {s s' : SvmState}
    (h : pubkeyCopy dst src s = .ok () s') :
    s'.cpiHandler = s.cpiHandler ∧ s'.callerProgramId = s.callerProgramId ∧ s'.slot = s.slot := by
  unfold pubkeyCopy at h
  simp only [bind_ok_iff, rawLoadU64_ok_iff, rawStoreU64_ok_iff] at h
  rcases h with ⟨_, _, ⟨rfl, rfl⟩, _, _, rfl, _, _, ⟨rfl, rfl⟩, _, _, rfl, _, _, ⟨rfl, rfl⟩, _, _, rfl, _, _,
    ⟨rfl, rfl⟩, rfl⟩
  exact ⟨rfl, rfl, rfl⟩

private theorem cpiA_nz {p : UInt64} (h : 0 < p.toNat) : (p == 0) = false :=
  beq_eq_false_iff_ne.mpr fun e => by simp [e] at h

private theorem cpiA_byte (m : UInt64 → UInt8) (a : UInt64) : memReadBytes m a 1 = [m a] := rfl

/-- Reads and writes at distinct 8-byte fields of a seed buffer `[b, b + 176)` commute. -/
private theorem cpiA_rr {st : SvmState} {b k j v : UInt64} (hb : b.toNat + 176 ≤ 2 ^ 64)
    (hk : k.toNat + 8 ≤ 176) (hj : j.toNat + 8 ≤ 176) (hd : k.toNat + 8 ≤ j.toNat ∨ j.toNat + 8 ≤ k.toNat) :
    (st.writeU64 (b + k) v).readU64 (b + j) = st.readU64 (b + j) := by
  have ek : (b + k).toNat = b.toNat + k.toNat := u64_add_toNat_noWrap (by omega)
  have ej : (b + j).toNat = b.toNat + j.toNat := u64_add_toNat_noWrap (by omega)
  refine readU64_writeU64_disjoint_span st _ _ v (by omega) (by omega) ?_
  unfold spansDisjoint
  rw [ek, ej, show (8 : UInt64).toNat = 8 from rfl]
  omega

/-- `writeInsPoolPdaSeedsD` writes the legacy 4-seed group or, for a nonzero delay, the 5-seed group: the
signer group at `sbuf + 80` decodes to those seeds and only `[sbuf, sbuf + 176)` changes. -/
private theorem cpiA_seeds {sbuf mk cd dl : Ptr} {bump : UInt8} {tag : UInt64} {s s' : SvmState}
    (hNe : sbuf ≠ 0) (hB : sbuf.toNat + 176 ≤ STACK_MEM_HI.toNat) (hMk : inAccMem mk 32)
    (hCd : inAccMem cd 8) (hDl : sbuf.toNat + 176 ≤ dl.toNat ∧ dl.toNat + 8 < 2 ^ 64)
    (h : writeInsPoolPdaSeedsD sbuf mk cd dl bump tag s = .ok () s') :
    s'.cpiHandler = s.cpiHandler ∧ s'.callerProgramId = s.callerProgramId ∧
      memEqOutside s'.mem s.mem (inSpanNat sbuf 176) ∧
      decodeSignerSeedGroup s'.mem (s'.readU64 (sbuf + 80)) (s'.readU64 (sbuf + 88)).toNat =
        some (u64ToLeBytes tag ++ pubkeyToBytes (readPubkey s mk) ++ u64ToLeBytes (s.readU64 cd) ++
          (if s.readU64 dl = 0 then [] else u64ToLeBytes (s.readU64 dl)) ++ [bump]) := by
  obtain ⟨hMk1, hMk2⟩ := hMk
  obtain ⟨hCd1, hCd2⟩ := hCd
  obtain ⟨hDl1, hDl2⟩ := hDl
  have hb : sbuf.toNat + 176 ≤ 2 ^ 64 := by omega
  have n8 : 0 < (sbuf + 8).toNat := by
    simp only [UInt64.toNat_add, UInt64.reduceToNat]
    omega
  unfold writeInsPoolPdaSeedsD writeInsPoolPdaSeeds writeInsPoolPdaSeeds5 at h
  svm_symexec +split h
  all_goals
    simp only [u64_add_assoc, u64_add_0, UInt64.reduceAdd] at *
    have fr : memEqOutside s'.mem s.mem (inSpanNat sbuf 176) := by svm_frame_close
    have r0 : s'.readU64 sbuf = tag := by svm_frame_close
    have rb : s'.mem (sbuf + 8) = bump := (by svm_frame_close : s'.readU8 (sbuf + 8) = bump)
    have rk : readPubkey s' mk = readPubkey s mk := by svm_frame_close
    have rc : s'.readU64 cd = s.readU64 cd := by svm_frame_close
    have rd : s'.readU64 dl = s.readU64 dl := by svm_frame_close
    first
      | subst hs₁₄ hs₁₃ hs₁₂ hs₁₁ hs₁₀ hs₉ hs₈ hs₇ hs₆ hs₅ hs₄ hs₃ hs₂ hs₁
      | subst hs₁₂ hs₁₁ hs₁₀ hs₉ hs₈ hs₇ hs₆ hs₅ hs₄ hs₃ hs₂ hs₁
    refine ⟨rfl, rfl, fr, ?_⟩
    simp (disch := first | assumption | decide) only [cpiA_rr, SvmState.readU64_writeU64_same,
      decodeSignerSeedGroup, memReadU64_eq_readU64, u64_add_assoc, UInt64.reduceAdd, UInt64.reduceToNat,
      memReadBytes_8_eq_u64ToLeBytes, cpiA_byte, rb, memReadBytes_32_eq_pubkeyToBytes, r0, rk, rc, rd,
      beq_eq_false_iff_ne.mpr hNe, cpiA_nz (p := mk) (by omega), cpiA_nz (p := cd) (by omega),
      cpiA_nz (p := dl) (by omega), cpiA_nz n8]
    simp [hc, MAX_PDA_SEED_LEN]

/-- Separate receipt initialization from pricing so both proofs use the same fresh-account frame. -/
private theorem depB_receipt {s s' : SvmState} {pool receipt owner : AccountView} {f : Unit → SolanaM Unit}
    (h : (if s.readU32 (AccountView.dataPtr receipt + InsRecOff.magic) == 0 then do
        SolanaM.require (← AccountView.isSigner receipt) Err.missingRequiredSignature
        CPI.zeroWords (AccountView.dataPtr receipt) 0 (InsRecOff.size >>> 3)
        storeU32 (AccountView.dataPtr receipt) InsRecOff.magic MAGIC_INS_RECPT
        pubkeyCopy (AccountView.dataPtr receipt + InsRecOff.pool) (AccountView.keyPtr pool)
        pubkeyCopy (AccountView.dataPtr receipt + InsRecOff.owner) (AccountView.keyPtr owner) >>= f
      else do
        SolanaM.require (s.readU32 (AccountView.dataPtr receipt + InsRecOff.magic) == MAGIC_INS_RECPT)
          PErr.invalidMagic
        SolanaM.require (← pubkeyEq (AccountView.dataPtr receipt + InsRecOff.pool)
          (AccountView.keyPtr pool)) IErr.poolMismatch
        SolanaM.require (← pubkeyEq (AccountView.dataPtr receipt + InsRecOff.owner)
          (AccountView.keyPtr owner)) PErr.ownerMismatch >>= f) s = .ok () s') :
    let r := AccountView.dataPtr receipt
    ∃ sm, sm.stackSp = s.stackSp ∧ sm.cpiHandler = s.cpiHandler ∧
      (s.readU32 (r + InsRecOff.magic) = 0 → s.readU8 (receipt + ABI.accIsSignerOffset) ≠ 0) ∧
      (inAccMem r InsRecOff.size.toNat →
        SymExec.SymFrame (inSpan r InsRecOff.size) s sm ∧
        sm.readU64 (r + InsRecOff.shares) =
          (if s.readU32 (r + InsRecOff.magic) = 0 then 0 else s.readU64 (r + InsRecOff.shares)) ∧
        sm.readU64 (r + InsRecOff.minShares) =
          (if s.readU32 (r + InsRecOff.magic) = 0 then 0 else s.readU64 (r + InsRecOff.minShares))) ∧
      f () sm = .ok () s' := by
  dsimp only
  svm_symexec +split h
  · have hz : s₂.cpiHandler = s.cpiHandler := hs₂ ▸ (zeroWords_metaPres _ _ _).cpiHandler (s' := s₁) hzero
    have hsp : s₄.stackSp.toNat = s.stackSp.toNat := by
      unfold StackStep at hstack
      omega
    refine ⟨s₄, UInt64.toNat_inj.mp hsp, (pubkeyCopy_meta hcopy_1).1.trans ((pubkeyCopy_meta hcopy).1.trans hz),
      fun _ => hreq, fun hv => ?_, h⟩
    have v : SpanValid (AccountView.dataPtr receipt) InsRecOff.size := hv
    have hz := (zeroWords_spec _ _ s s₁ hv.2 hzero).2.2.2.2.2.2.2.2.1
    simp only [hc, ↓reduceIte]
    refine ⟨by svm_frame_close, ?_, ?_⟩
    · rw [← hz InsRecOff.shares (by decide)]
      svm_frame_close
    · rw [← hz InsRecOff.minShares (by decide)]
      svm_frame_close
  · exact ⟨s, rfl, rfl, fun h0 => absurd h0 hc, fun _ => ⟨SymExec.SymFrame.refl _ _, by simp [hc]⟩, h⟩

private def DepositPricing (amount total nav minted newTotal : Nat) : Prop :=
  (total = 0 ∧ DEAD_INS_SHARES.toNat < amount ∧ minted = amount - DEAD_INS_SHARES.toNat ∧
    newTotal = nav + amount ∧ DEAD_INS_SHARES.toNat + minted ≤ newTotal) ∨
  (0 < total ∧ 0 < nav ∧ 0 < minted ∧ minted = (amount * total) / nav ∧ newTotal = total + minted)

private theorem peel_mint {amount total nav : UInt64} {s s' : SvmState}
    {f : UInt64 × UInt64 → SolanaM Unit} (hs : StackRoom s 8)
    (h : (do
      let mint ← if total == 0 then do
        SolanaM.require (amount > DEAD_INS_SHARES) PErr.invalidParams
        let m := amount - DEAD_INS_SHARES
        let n ← checkedAdd64 nav amount
        pure (m, n)
      else do
        SolanaM.require (nav > 0) IErr.poolWipedOut
        let m ← Math.mulDiv64 amount total nav
        SolanaM.require (m > 0) PErr.invalidParams
        let n ← checkedAdd64 total m
        pure (m, n)
      f mint) s = .ok () s') :
    ∃ minted newTotal sm,
      StackStep s sm 8 ∧ sm.cpiHandler = s.cpiHandler ∧ sm.slot = s.slot ∧
      memEqOutside sm.mem s.mem (fun x => x.toNat < STACK_MEM_HI.toNat) ∧
      DepositPricing amount.toNat total.toNat nav.toNat minted.toNat newTotal.toNat ∧
      f (minted, newTotal) sm = .ok () s' := by
  svm_symexec +split h
  · have ha := UInt64.lt_iff_toNat_lt.mp hreq
    have hm := u64_sub_toNat_noWrap (Nat.le_of_lt ha)
    refine ⟨_, _, s, StackStep.refl _ _, rfl, rfl, memEqOutside_refl _ _,
      Or.inl ⟨congrArg UInt64.toNat hc, ha, hm, u64_add_toNat_noWrap hadd, ?_⟩, h⟩
    rw [u64_add_toNat_noWrap hadd, hm]
    omega
  · refine ⟨m, total + m, s₁, hstack, (mulDiv64_preservesMeta _ _ _ _ _ _ hmulDiv).2.2.2.2.2.2.2, hframe.slotEq,
      by svm_frame_close, Or.inr ⟨Nat.pos_of_ne_zero fun hz => hc (UInt64.toNat_inj.mp hz), hmulDiv_1,
        UInt64.lt_iff_toNat_lt.mp hreq_1, hmulDiv_2, u64_add_toNat_noWrap hadd⟩, h⟩

/-- The outlined deposit CPI invokes Core without a PDA signer group. -/
private theorem deposit_cpi_trace {core : AccountView} {accs amount : UInt64} {op : UInt8} {s s' : SvmState}
    (h : cpiDepositInsurance core accs amount op s = .ok () s') :
    ∃ inv, s'.cpiTrace.getLast? = some inv ∧ inv.seedsLen = 0 ∧ inv.infos.length = 7 := by
  unfold cpiDepositInsurance at h
  -- Seven account loads, the buffer, instruction bytes, seven metas and infos, and the descriptor.
  iterate 25 obtain ⟨_, _, _, h⟩ := (do_bind_ok_iff ..).mp h
  obtain ⟨rc, post, hCall, hRequire⟩ := (do_bind_ok_iff ..).mp h
  obtain ⟨hRc, rfl⟩ := (do_require_ok_iff ..).mp hRequire
  rw [(sysInvokeSignedC_cpiTrace_spec _ _ _ _ _ _ _ _ hCall).1 (beq_iff_eq.mp hRc)]
  simp only [List.getLast?_append, List.getLast?_singleton, Option.some_or]
  exact ⟨_, rfl, rfl, rfl⟩

private theorem depB_alloc {β : Type} {n : UInt64} {f : Ptr → SolanaM β} {r : β} {s t : SvmState}
    (h : (stackAlloc n >>= f) s = .ok r t) : ∃ p u, f p u = .ok r t := by
  obtain ⟨p, u, -, h⟩ := (bind_ok_iff ..).mp h
  exact ⟨p, u, h⟩

/-- An optional trailing `u64` instruction field (`len ≥ n`, else `0`) is only read; state unchanged. -/
theorem peel_optLoad {β : Type} {len n : UInt64} {p off : Ptr} {f : UInt64 → SolanaM β} {r : β}
    {s s' : SvmState}
    (h : (if len ≥ n then loadU64 p off >>= f else pure 0 >>= f) s = .ok r s') :
    f (if len ≥ n then s.readU64 (p + off) else 0) s = .ok r s' := by
  by_cases hc : len ≥ n
  · simp only [hc, ↓reduceIte] at h ⊢
    exact SvmPeel.bind_loadU64_ok h
  · simp only [hc, ↓reduceIte] at h ⊢
    exact h

/-- An optional trailing `u8` instruction field (`len ≥ n`, else `0`) is only read; state unchanged. -/
theorem peel_optLoadU8 {β : Type} {len n : UInt64} {p off : Ptr} {f : UInt8 → SolanaM β} {r : β}
    {s s' : SvmState}
    (h : (if len ≥ n then loadU8 p off >>= f else pure 0 >>= f) s = .ok r s') :
    f (if len ≥ n then s.readU8 (p + off) else 0) s = .ok r s' := by
  by_cases hc : len ≥ n
  · simp only [hc, ↓reduceIte] at h ⊢
    exact SvmPeel.bind_loadU8_ok h
  · simp only [hc, ↓reduceIte] at h ⊢
    exact h

/-- Successful deposit checks the live NAV and fronting cap, requires a fresh
receipt's signature, and records a successful unsigned seven-account CPI. -/
theorem compiled_deposit_pricing_and_cpi {input : Ptr} {s s' : SvmState} (hSp : MathSpecs.StackRoom s 16)
    (hK : peekPoolKind input s = .ok 0 s) (h : InsuranceModule.handleDeposit input s = .ok () s') :
    ∃ (n : UInt64) (pool receipt owner dex mkt srcTok mint vaultPda tokProg percProg : AccountView)
      (ix : LeanSVM.ByteSlice) (progId : Ptr),
      parseIxOnly input s = .ok (n, pool, ix, progId) s ∧ 10 ≤ n.toNat ∧ 9 ≤ ix.len.toNat ∧
      AccountView.nextCursor pool s = .ok receipt s ∧ AccountView.nextCursor receipt s = .ok owner s ∧
      AccountView.nextCursor owner s = .ok dex s ∧ AccountView.nextCursor dex s = .ok mkt s ∧
      AccountView.nextCursor mkt s = .ok srcTok s ∧ AccountView.nextCursor srcTok s = .ok mint s ∧
      AccountView.nextCursor mint s = .ok vaultPda s ∧ AccountView.nextCursor vaultPda s = .ok tokProg s ∧
      AccountView.nextCursor tokProg s = .ok percProg s ∧ s.readU8 (owner + ABI.accIsSignerOffset) ≠ 0 ∧
      accOwner s pool = readPubkey s progId ∧ s.readU32 (AccountView.dataPtr pool + InsPoolOff.magic) = MAGIC_INS_POOL ∧
      accKey s percProg = readPubkey s (AccountView.dataPtr pool + InsPoolOff.percolatorProg) ∧
      accKey s mkt = readPubkey s (AccountView.dataPtr pool + InsPoolOff.market) ∧
      accOwner s mkt = accKey s percProg ∧ s.readU32 (AccountView.dataPtr mkt + MktOff.magic) = MAGIC_MARKET ∧
       s.readU8 (AccountView.dataPtr mkt + MktOff.status) = STATUS_ACTIVE ∧
       (inAccMem receipt 88 → inAccMem (AccountView.dataPtr receipt) InsRecOff.size.toNat →
        s.readU32 (AccountView.dataPtr receipt + InsRecOff.magic) = 0 → AccountView.isSigner receipt s = .ok true s) ∧
       0 < (s.readU64 (ix.ptr + 1)).toNat ∧ (let amount := s.readU64 (ix.ptr + 1)
        let ins := s.readU64 (AccountView.dataPtr mkt + MktOff.insurance)
        let fronted := s.readU64 (AccountView.dataPtr mkt + MktOff.insFronted)
        let maxFrontBps := s.readU16 (AccountView.dataPtr mkt + MktOff.maxFrontBps)
        ins.toNat + fronted.toNat < 2 ^ 64 ∧ fronted.toNat * 10_000 ≤ (ins.toNat + fronted.toNat) * maxFrontBps.toNat ∧
        (inAccMem (AccountView.dataPtr pool + InsPoolOff.totalShares) 8 →
         let totSh := s.readU64 (AccountView.dataPtr pool + InsPoolOff.totalShares)
         let nav := ins.toNat + fronted.toNat
         ∃ minted newTotSh : UInt64,
           ((totSh = 0 ∧ DEAD_INS_SHARES.toNat < amount.toNat ∧ minted.toNat = amount.toNat - DEAD_INS_SHARES.toNat ∧
             newTotSh.toNat = nav + amount.toNat ∧ DEAD_INS_SHARES.toNat + minted.toNat ≤ newTotSh.toNat) ∨
           (0 < totSh.toNat ∧ 0 < nav ∧ 0 < minted.toNat ∧
             minted.toNat = (amount.toNat * totSh.toNat) / nav ∧ newTotSh.toNat = totSh.toNat + minted.toNat)) ∧
           (17 ≤ ix.len.toNat → (s.readU64 (ix.ptr + 9)).toNat ≤ minted.toNat)) ∧
        ∃ inv, s'.cpiTrace.getLast? = some inv ∧ inv.seedsLen = 0 ∧ inv.infos.length = 7) := by
  replace h := handleDeposit_of_kind hK h
  unfold InsuranceModule.handleDepositK at h
  svm_symexec h using [InsuranceModule.requireNonDup, checkInsPool]
  replace h := peel_optLoad h
  svm_symexec h using [depositNav, requireMarketId]
  obtain ⟨minted, newTotSh, s2, -, -, -, hF2, hMRes, h⟩ := peel_mint (hstack.room_after (need := 8) hSp) h
  svm_symexec h
  obtain ⟨sm, -, -, hSig, -, h⟩ := depB_receipt h
  svm_symexec h using [InsuranceModule.getClockSlot, depB_alloc]
  obtain ⟨⟨⟩, sCpi, hCpi, hLog⟩ := (bind_ok_iff ..).mp h
  obtain ⟨-, rfl⟩ := SvmStep.ok.inj hLog
  have hNav := u64_add_toNat_noWrap hadd
  have f1 : memEqOutside s₁.mem s.mem (fun x => x.toNat < STACK_MEM_HI.toNat) := by
    svm_frame_close
  have f2 := memEqOutside_trans hF2 f1
  refine ⟨n, pool, receipt, owner, dex, mkt, srcTok, mint, vaultPda, tokProg, percProg, ix, progId, hparse,
    UInt64.le_iff_toNat_le.mp hreq.1, UInt64.le_iff_toNat_le.mp hreq.2, hcursor, hcursor_1, hcursor_2, hcursor_3,
    hcursor_4, hcursor_5, hcursor_6, hcursor_7, hcursor_8, hreq_3, hreq_8, hreq_10, hreq_12, hreq_14, hreq_16,
    hreq_18, hreq_20, fun hRM hRD hR0 => ?_, UInt64.lt_iff_toNat_lt.mp hreq_11, hadd, ?_, fun hTot => ?_,
    deposit_cpi_trace (s' := sCpi) hCpi⟩
  · rw [← stack_frame_readU32 (inAccMem_sub hRD (by decide)) f2] at hR0
    change SvmStep.ok (s.mem (receipt + ABI.accIsSignerOffset) != 0) s = _
    rw [← f2 _ (Nat.not_lt.mpr (inAccMem_sub hRM (off := ABI.accIsSignerOffset) (w := 1) (by decide)).1)]
    exact congrArg (SvmStep.ok · s) (bne_iff_ne.mpr (hSig hR0))
  · have e := Nat.mul_le_mul_right 10_000 (UInt64.le_iff_toNat_le.mp hreq_21)
    rw [hmulDiv_2, hNav] at e
    exact Nat.le_trans e (Nat.div_mul_le_self _ _)
  · rw [stack_frame_readU64 hTot f1, hNav] at hMRes
    refine ⟨minted, newTotSh, ?_, fun hLen => ?_⟩
    · rcases hMRes with ⟨hz, hr⟩ | hr
      · exact Or.inl ⟨UInt64.toNat_inj.mp hz, hr⟩
      · exact Or.inr hr
    · have hc : ix.len ≥ 17 := UInt64.le_iff_toNat_le.mpr (show (17 : UInt64).toNat ≤ _ from hLen)
      simp only [hc, ↓reduceIte] at hreq_24
      exact UInt64.le_iff_toNat_le.mp hreq_24

theorem compiled_closeReceipt_auth {input : Ptr} {s s' : SvmState}
    (h : InsuranceModule.handleCloseReceipt input s = .ok () s') :
    ∃ (receipt owner : AccountView) (ix : LeanSVM.ByteSlice) (progId : Ptr),
      parseStrict2 input PErr.aliasedAccounts s = .ok (receipt, owner, ix, progId) s ∧
      s.readU8 (owner + ABI.accIsSignerOffset) ≠ 0 ∧ accOwner s receipt = readPubkey s progId ∧
      s.readU32 (AccountView.dataPtr receipt + InsRecOff.magic) = MAGIC_INS_RECPT ∧
      readPubkey s (AccountView.dataPtr receipt + InsRecOff.owner) = accKey s owner ∧
      s.readU64 (AccountView.dataPtr receipt + InsRecOff.shares) = 0 ∧
      ((AccountView.dataPtr receipt).toNat + InsRecOff.size.toNat ≤ 2 ^ 64 →
       (owner + ABI.accLamportsOffset).toNat + 8 ≤ 2 ^ 64 → (receipt + ABI.accLamportsOffset).toNat + 8 ≤ 2 ^ 64 →
       spansDisjoint (owner + ABI.accLamportsOffset) 8 (AccountView.dataPtr receipt + InsRecOff.magic) 4 →
       spansDisjoint (receipt + ABI.accLamportsOffset) 8 (AccountView.dataPtr receipt + InsRecOff.magic) 4 →
       s'.readU32 (AccountView.dataPtr receipt + InsRecOff.magic) = MAGIC_CLOSED) := by
  unfold InsuranceModule.handleCloseReceipt at h
  svm_symexec h
  exact ⟨receipt, owner, _, progId, hparse, hreq_2, hreq_3, hreq_5, hreq_6, hreq_7, fun _ _ _ _ _ => by
    svm_frame_close⟩

theorem deposit_at_combined_nav_preserves_both (I F S amt : Nat) (hNav : 0 < I + F) (hS : 0 < S) :
    let minted := (amt * S) / (I + F)
    (I + F) * (S + minted) ≤ (I + F + amt) * S ∧ I * (S + minted) ≤ (I + amt) * S := by
  dsimp only
  have hMul : (amt * S) / (I + F) * (I + F) ≤ amt * S := SharePool.sharesOf_mul_le amt S (I + F)
  have hLe := Nat.mul_le_mul_right ((amt * S) / (I + F)) (Nat.le_add_right I F)
  rw [Nat.mul_comm (I + F)] at hLe
  refine ⟨SharePool.mint_nav_monotone amt S (I + F) hS hNav, ?_⟩
  rw [Nat.mul_add, Nat.add_mul]
  omega

theorem withdraw_cash_only_preserves_both (I F S b : Nat) (hS : 0 < S) (hLe : b ≤ S) :
    let payout := (b * I) / S
    payout ≤ I ∧ I * (S - b) ≤ (I - payout) * S ∧
    (I + F) * (S - b) ≤ (I - payout + F) * S ∧ (0 < F → 0 < b → (I + F) * (S - b) < (I - payout + F) * S) := by
  dsimp only
  have hCash : I * (S - b) ≤ (I - (b * I) / S) * S := SharePool.burn_nav_monotone b S I hLe hS
  have hFLe : F * (S - b) ≤ F * S := Nat.mul_le_mul_left F (Nat.sub_le S b)
  simp only [Nat.add_mul]
  refine ⟨SharePool.redemptionOf_le_nav b S I hS hLe, hCash, by omega, fun hF hB => ?_⟩
  have := Nat.mul_lt_mul_of_pos_left (show S - b < S by omega) hF
  omega

/-- A capped (never larger than pro-rata) cash payout keeps both staying-LP backing invariants. -/
theorem withdraw_capped_preserves_both (I F S b p : Nat) (hS : 0 < S) (hLe : b ≤ S)
    (hp : p ≤ (b * I) / S) :
    p ≤ I ∧ I * (S - b) ≤ (I - p) * S ∧ (I + F) * (S - b) ≤ (I - p + F) * S := by
  have ⟨hPayLe, hCash, hComb, _⟩ := withdraw_cash_only_preserves_both I F S b hS hLe
  have hM : I - (b * I) / S ≤ I - p := by omega
  exact ⟨Nat.le_trans hp hPayLe, Nat.le_trans hCash (Nat.mul_le_mul_right _ hM),
    Nat.le_trans hComb (Nat.mul_le_mul_right _ (by omega))⟩

inductive InsPoolStep (maxFrontBps : Nat) : (Nat × Nat × Nat × Bool) → (Nat × Nat × Nat × Bool) → Prop
  | deposit (I F S amt : Nat) (res : Bool) (hNav : 0 < I + F) :
      InsPoolStep maxFrontBps (I, F, S, res) (I + amt, F, S + (amt * S) / (I + F), res)
  | donate (I F S amt : Nat) (res : Bool) : InsPoolStep maxFrontBps (I, F, S, res) (I + amt, F, S, res)
  | withdraw (I F S b p : Nat) (res : Bool) (hLt : b < S) (hP : p ≤ (b * I) / S) :
      InsPoolStep maxFrontBps (I, F, S, res) (I - p, F, S - b, res)
  | fronting (I F S fromIns : Nat) (hLe : fromIns ≤ I) (hCap : (F + fromIns) * 10_000 ≤ (I + F) * maxFrontBps) :
      InsPoolStep maxFrontBps (I, F, S, false) (I - fromIns, F + fromIns, S, false)
  | repay (I F S rep : Nat) (res : Bool) (hLe : rep ≤ F) :
      InsPoolStep maxFrontBps (I, F, S, res) (I + rep, F - rep, S, res)
  | resolveSweep (I F S : Nat) (res : Bool) : InsPoolStep maxFrontBps (I, F, S, res) (I, 0, S, true)

/-- Reflexive-transitive trace of coupled Core + `InsuranceModule` transitions. -/
inductive InsPoolTrace (maxFrontBps : Nat) : (Nat × Nat × Nat × Bool) → (Nat × Nat × Nat × Bool) → Prop
  | refl (st : Nat × Nat × Nat × Bool) : InsPoolTrace maxFrontBps st st
  | step {st0 st1 st2 : Nat × Nat × Nat × Bool} :
      InsPoolTrace maxFrontBps st0 st1 → InsPoolStep maxFrontBps st1 st2 → InsPoolTrace maxFrontBps st0 st2

theorem InsPoolTrace.single {maxFrontBps : Nat} {st1 st2 : Nat × Nat × Nat × Bool}
    (h : InsPoolStep maxFrontBps st1 st2) : InsPoolTrace maxFrontBps st1 st2 :=
  .step (.refl st1) h

/-- Transitive composition of two `InsPoolTrace` derivations. -/
theorem InsPoolTrace.trans {maxFrontBps : Nat} {st0 st1 st2 : Nat × Nat × Nat × Bool}
    (h1 : InsPoolTrace maxFrontBps st0 st1) (h2 : InsPoolTrace maxFrontBps st1 st2) :
    InsPoolTrace maxFrontBps st0 st2 := by
  induction h2 with
  | refl => exact h1
  | step _ hSt ih => exact .step ih hSt

/-- Agave key resolution of CPI account meta `i` (Issue #55 #1): the FIRST caller `AccountInfo` whose pubkey
    equals the pubkey of `SolAccountMeta` `i` (`LeanSVM.Verify.resolveCpiInfo`), as in Agave's
    `translate_accounts_common`. Unlike positional `inv.infos[i]?` it ignores reordered and extra unreferenced
    `inv.infos`, so a faithful callee-linked Core handler cannot refute a contract stated over it by padding
    `inv.infos` with a dummy account. -/
def cpiMetaInfo (mem : UInt64 → UInt8) (inv : CpiInvocation) (i : Nat) : Option CpiAccountInfo :=
  ((decodeCpiMetas mem inv.metasPtr inv.metasLen.toNat)[i]?).bind fun m => resolveCpiInfo mem inv m.pubkeyPtr

/-- Core `Op 8 DepositInsurance` CPI semantics contract for `s.cpiHandler`:
    whenever a CPI targets `percProgId` with 9-byte instruction `[IxOp.depositInsurance, amt]`
    and `mktInfo` is the caller info Agave resolves (by pubkey) for account meta 1 (`dataLen ≥ MktOff.size`),
    Core `Op 8` increments `mkt.insurance` by `amt` without overflow and preserves `mkt.insFronted` and
    `mkt.status`. -/
def CoreInsDepositCpiContract (percProgId : Pubkey) (hCpi : VerifyCpiHandler) : Prop :=
  ∀ (mem proposedMem : UInt64 → UInt8) (inv : CpiInvocation) (mktInfo : CpiAccountInfo),
    hCpi mem inv = (0, proposedMem) →
    isProgInv percProgId mem inv →
    inv.dataLen = 9 →
    mem inv.dataPtr = IxOp.depositInsurance →
    cpiMetaInfo mem inv 1 = some mktInfo →
    MktOff.size.toNat ≤ mktInfo.dataLen.toNat →
    let amt := memReadU64 mem (inv.dataPtr + 1)
    let ins := memReadU64 mem (mktInfo.dataPtr + MktOff.insurance)
    ins.toNat + amt.toNat < 2 ^ 64 ∧
    memReadU64 proposedMem (mktInfo.dataPtr + MktOff.insurance) = ins + amt ∧
    memReadU64 proposedMem (mktInfo.dataPtr + MktOff.insFronted) =
      memReadU64 mem (mktInfo.dataPtr + MktOff.insFronted) ∧
    proposedMem (mktInfo.dataPtr + MktOff.status) = mem (mktInfo.dataPtr + MktOff.status)

/-- Core `Op 9 WithdrawInsurance` CPI semantics contract for `s.cpiHandler`:
    whenever a CPI targets `percProgId` with 9-byte instruction `[IxOp.withdrawInsurance, amt]`
    and `mktInfo` is the caller info Agave resolves (by pubkey) for account meta 1 (`dataLen ≥ MktOff.size`),
    Core `Op 9` requires `amt ≤ mkt.insurance`, decrements `mkt.insurance` by `amt`, and preserves
    `mkt.insFronted` and `mkt.status`. -/
def CoreWithdrawCpiContract (percProgId : Pubkey) (hCpi : VerifyCpiHandler) (op : UInt8) (off : UInt64) : Prop :=
  ∀ (mem proposedMem : UInt64 → UInt8) (inv : CpiInvocation) (mktInfo : CpiAccountInfo),
    hCpi mem inv = (0, proposedMem) →
    isProgInv percProgId mem inv →
    inv.dataLen = 9 →
    mem inv.dataPtr = op →
    cpiMetaInfo mem inv 1 = some mktInfo →
    MktOff.size.toNat ≤ mktInfo.dataLen.toNat →
    let amt := memReadU64 mem (inv.dataPtr + 1)
    let cash := memReadU64 mem (mktInfo.dataPtr + off)
    amt.toNat ≤ cash.toNat ∧
    memReadU64 proposedMem (mktInfo.dataPtr + off) = cash - amt ∧
    memReadU64 proposedMem (mktInfo.dataPtr + MktOff.insFronted) =
      memReadU64 mem (mktInfo.dataPtr + MktOff.insFronted) ∧
    proposedMem (mktInfo.dataPtr + MktOff.status) = mem (mktInfo.dataPtr + MktOff.status)

/-- Insurance (`Op 9`) instance of `CoreWithdrawCpiContract` (cash bucket `mkt.insurance`). -/
abbrev CoreInsWithdrawCpiContract (percProgId : Pubkey) (hCpi : VerifyCpiHandler) : Prop :=
  CoreWithdrawCpiContract percProgId hCpi IxOp.withdrawInsurance MktOff.insurance

/-- Buffer (`Op 25`) instance of `CoreWithdrawCpiContract` (cash bucket `mkt.buffer`). -/
abbrev CoreBufWithdrawCpiContract (percProgId : Pubkey) (hCpi : VerifyCpiHandler) : Prop :=
  CoreWithdrawCpiContract percProgId hCpi IxOp.withdrawBuffer MktOff.buffer

/-- Agave account slot `[acc, acc + 88 + dataLen + MAX_PERMITTED_DATA_INCREASE)` resides in
    account memory (`≥ STACK_MEM_HI`, no 64-bit wrap) and is disjoint from `[p, p + w)`. -/
def accSlotDisjointFrom (s : SvmState) (acc : AccountView) (p : UInt64) (w : Nat) : Prop :=
  let dl := s.readU64 (acc + ABI.accDataLenOffset)
  STACK_MEM_HI.toNat ≤ acc.toNat ∧
  dl.toNat + MAX_PERMITTED_DATA_INCREASE.toNat < 2 ^ 64 ∧
  acc.toNat + 88 + dl.toNat + MAX_PERMITTED_DATA_INCREASE.toNat < 2 ^ 64 ∧
  (acc.toNat + 88 + dl.toNat + MAX_PERMITTED_DATA_INCREASE.toNat ≤ p.toNat ∨
   p.toNat + w ≤ acc.toNat)

/-- Agave non-overlapping account layout for `InsuranceModule.handleDeposit`'s 10 accounts
    (automatically satisfied by `ValidSerializedInput` / `serializeTx`). -/
structure InsDepositLayoutOk (s : SvmState)
    (pool receipt owner dex mkt srcTok mint vaultPda tokProg percProg : AccountView) : Prop where
  poolMem : inAccMem pool (88 + InsPoolOff.size.toNat)
  recMem  : inAccMem receipt (88 + InsRecOff.size.toNat)
  mktMem  : inAccMem mkt (88 + MktOff.size.toNat)
  percMem : inAccMem percProg 88
  mktDlNW : (s.readU64 (mkt + ABI.accDataLenOffset)).toNat + MAX_PERMITTED_DATA_INCREASE.toNat < 2 ^ 64
  poolRecDisj : spansDisjoint (AccountView.dataPtr receipt) InsRecOff.size (AccountView.dataPtr pool) InsPoolOff.size
  recMktDisj  : spansDisjoint (AccountView.dataPtr receipt) InsRecOff.size (AccountView.dataPtr mkt) MktOff.size
  poolMktDisj : spansDisjoint (AccountView.dataPtr pool) InsPoolOff.size (AccountView.dataPtr mkt) MktOff.size
  percPoolDisj : spansDisjoint percProg 88 (AccountView.dataPtr pool) InsPoolOff.size
  percRecDisj  : spansDisjoint percProg 88 (AccountView.dataPtr receipt) InsRecOff.size
  cpiDisjPool : ∀ a ∈ [dex, mkt, owner, srcTok, mint, vaultPda, tokProg],
    accSlotDisjointFrom s a (AccountView.dataPtr pool + InsPoolOff.totalShares) 8
  cpiDisjRec  : ∀ a ∈ [dex, mkt, owner, srcTok, mint, vaultPda, tokProg],
    accSlotDisjointFrom s a (AccountView.dataPtr receipt) InsRecOff.size.toNat
  /-- Distinct non-duplicate accounts carry distinct keys, so Agave resolves Core meta 1 to `mkt`, not `dex`. -/
  dexMktKeyNe : accKey s dex ≠ accKey s mkt

/-- Agave non-overlapping account layout for `InsuranceModule.handleWithdraw`'s 10 accounts
    (automatically satisfied by `ValidSerializedInput` / `serializeTx` with distinct module/core programs). -/
structure InsWithdrawLayoutOk (s : SvmState)
    (pool receipt owner dex mkt destTok mint vaultPda tokProg percProg : AccountView) : Prop where
  poolMem : inAccMem pool (88 + InsPoolOff.size.toNat)
  recMem  : inAccMem receipt (88 + InsRecOff.size.toNat)
  mktMem  : inAccMem mkt (88 + MktOff.size.toNat)
  percMem : inAccMem percProg 88
  mktDlNW : (s.readU64 (mkt + ABI.accDataLenOffset)).toNat + MAX_PERMITTED_DATA_INCREASE.toNat < 2 ^ 64
  poolRecDisj : spansDisjoint (AccountView.dataPtr receipt) InsRecOff.size (AccountView.dataPtr pool) InsPoolOff.size
  recMktDisj  : spansDisjoint (AccountView.dataPtr receipt) InsRecOff.size (AccountView.dataPtr mkt) MktOff.size
  poolMktDisj : spansDisjoint (AccountView.dataPtr pool) InsPoolOff.size (AccountView.dataPtr mkt) MktOff.size
  percPoolDisj : spansDisjoint percProg 88 (AccountView.dataPtr pool) InsPoolOff.size
  percRecDisj  : spansDisjoint percProg 88 (AccountView.dataPtr receipt) InsRecOff.size
  poolNotCoreOwned : accOwner s pool ≠ accKey s percProg
  cpiDisjPool : ∀ a ∈ [dex, mkt, destTok, mint, vaultPda, tokProg],
    accSlotDisjointFrom s a (AccountView.dataPtr pool + InsPoolOff.totalShares) 8
  cpiDisjRec  : ∀ a ∈ [dex, mkt, pool, destTok, mint, vaultPda, tokProg],
    accSlotDisjointFrom s a (AccountView.dataPtr receipt) InsRecOff.size.toNat
  /-- Distinct non-duplicate accounts carry distinct keys, so Agave resolves Core meta 1 to `mkt`, not `dex`. -/
  dexMktKeyNe : accKey s dex ≠ accKey s mkt

private theorem peel_accs7_alloc {β : Type} {a0 a1 a2 a3 a4 a5 a6 : AccountView}
    {f : Ptr → SolanaM β} {r : β} {s s' : SvmState}
    (hSpLo : 56 < s.stackSp.toNat) (hSpHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (h : (do
      let accs7 ← stackAlloc 56
      storeU64 accs7 0  a0
      storeU64 accs7 8  a1
      storeU64 accs7 16 a2
      storeU64 accs7 24 a3
      storeU64 accs7 32 a4
      storeU64 accs7 40 a5
      storeU64 accs7 48 a6
      f accs7) s = .ok r s') :
    ∃ (accs7 : Ptr) (s1 : SvmState),
      accs7 = s.stackSp - 56 ∧ s1.stackSp = accs7 ∧ s1.stackSp.toNat = s.stackSp.toNat - 56 ∧
      s1.cpiHandler = s.cpiHandler ∧ s1.callerProgramId = s.callerProgramId ∧
      (∀ x : UInt64, STACK_MEM_HI.toNat ≤ x.toNat → s1.mem x = s.mem x) ∧
      s1.readU64 (accs7 + 0) = a0 ∧ s1.readU64 (accs7 + 8) = a1 ∧
      s1.readU64 (accs7 + 16) = a2 ∧ s1.readU64 (accs7 + 24) = a3 ∧
      s1.readU64 (accs7 + 32) = a4 ∧ s1.readU64 (accs7 + 40) = a5 ∧
      s1.readU64 (accs7 + 48) = a6 ∧ f accs7 s1 = .ok r s' := by
  svm_symexec h 8
  have hsp : s₈.stackSp = accs7 ∧ s₈.cpiHandler = s.cpiHandler ∧ s₈.callerProgramId = s.callerProgramId := by
    subst hs₈ hs₇ hs₆ hs₅ hs₄ hs₃ hs₂ hs₁
    exact ⟨rfl, rfl, rfl⟩
  have hspN : s₈.stackSp.toNat = s.stackSp.toNat - 56 := by
    rw [hsp.1]
    omega
  have hfr : memEqOutside s₈.mem s.mem (fun x => x.toNat < STACK_MEM_HI.toNat) := by
    svm_frame_close
  refine ⟨accs7, s₈, haccs7, hsp.1, hspN, hsp.2.1, hsp.2.2, fun x hx => hfr x (Nat.not_lt.mpr hx), ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, h⟩
  all_goals svm_frame_close

private theorem inAccMem_of_slotDisj {s : SvmState} {acc : AccountView} {p : UInt64} {w : Nat}
    (h : accSlotDisjointFrom s acc p w) : inAccMem acc 88 :=
  ⟨h.1, by
    have := h.2.2.1
    omega⟩

/-- Pointer arithmetic: unfold spans, offsets and `toNat` to `Nat` facts and close by `omega`. -/
local macro "cpiA_omega" : tactic => `(tactic| (
  simp only [UInt64.toNat_add, UInt64.reduceToNat, UInt64.lt_iff_toNat_lt, UInt64.toNat_sub, STACK_MEM_HI,
    ABI.accKeyOffset, ABI.accOwnerOffset, ABI.accLamportsOffset, ABI.accDataOffset, AccountView.keyPtr,
    AccountView.ownerPtr, AccountView.dataPtr, inSpan, inSpanNat, inAccMem, accSlotDisjointFrom,
    List.length_cons, List.length_nil] at *
  omega))

/-- The seven-account Core CPI buffer shared by `cpiDepositInsurance` and `cpiWithdrawInsurance`. -/
private def cpiA_core (buf : Ptr) (pp a0 a1 a2 a3 a4 a5 a6 : AccountView) (op : UInt8) (amt : UInt64) :
    SolanaM Unit := do
  storeU8 (buf + 544) 0 op
  storeU64 (buf + 544) 1 amt
  CPI.writeMeta (buf + 40) a0 1 0
  CPI.writeMeta (buf + 56) a1 1 0
  writeMetasList (buf + 72) [(a2, 0, 1), (a3, 1, 0), (a4, 0, 0), (a5, 1, 0), (a6, 0, 0)]
  writeInfosList (buf + 152) [a0, a1, a2, a3, a4, a5, a6]
  CPI.writeInstruction buf (AccountView.keyPtr pp) (buf + 40) 7 (buf + 544) 9

/-- Serializing account infos on the stack decodes them from the account memory of `s0`. -/
private theorem cpiA_infos {s0 : SvmState} : ∀ (accs : List AccountView) (p : Ptr) (s t : SvmState),
    p.toNat + 56 * accs.length ≤ STACK_MEM_HI.toNat → (∀ a ∈ accs, inAccMem a 88) →
    MemStackOr s0 s (fun _ => False) → writeInfosList p accs s = .ok () t →
    t.cpiHandler = s.cpiHandler ∧ memEqOutside t.mem s.mem (inSpanNat p (56 * accs.length)) ∧
      decodeCpiInfos t.mem p accs.length = expectedCpiInfosList s0 p accs
  | [], _, _, _, _, _, _, h => by
    obtain ⟨_, rfl⟩ := (pure_ok_iff ..).mp h
    exact ⟨rfl, fun _ _ => rfl, rfl⟩
  | a :: rest, p, s, t, hB, hA, hS, h => by
    simp only [List.length_cons, Nat.mul_succ, List.mem_cons, forall_eq_or_imp] at hB hA ⊢
    obtain ⟨⟨ha1, ha2⟩, hA⟩ := hA
    obtain ⟨⟨⟩, m, h1, h2⟩ := (bind_ok_iff ..).mp h
    obtain ⟨-, cp1, -, -, -, -, -, -, -, -, -, fr1⟩ := writeAccountInfo_ok_spec p a s m (by omega) h1
    replace fr1 : memEqOutside m.mem s.mem (inSpanNat p 51) := fr1
    have dec1 := (LeanSVM.Verify.AgaveAuto.CpiFrame.writeAccountInfo (by omega) h1).1
    have e56 : (p + 56).toNat = p.toNat + 56 := u64_add_toNat_noWrap (by simpa using (by omega : p.toNat + 56 < _))
    obtain ⟨cp2, fr2, dec2⟩ := cpiA_infos (s0 := s0) rest (p + 56) m t (by omega) hA (by svm_frame_close) h2
    have ⟨e1, e2, e3⟩ : s.readU64 (a + ABI.accDataLenOffset) = s0.readU64 (a + ABI.accDataLenOffset) ∧
        s.readU8 (a + ABI.accIsSignerOffset) = s0.readU8 (a + ABI.accIsSignerOffset) ∧
        s.readU8 (a + ABI.accIsWritableOffset) = s0.readU8 (a + ABI.accIsWritableOffset) := by
      refine ⟨?_, ?_, ?_⟩ <;> svm_frame_close
    refine ⟨cp2.trans cp1, by svm_frame_close, ?_⟩
    rw [show decodeCpiInfos t.mem p (rest.length + 1) = decodeCpiInfos t.mem p 1 ++
      decodeCpiInfos t.mem (p + 56) rest.length from rfl, dec2,
      decodeCpiInfos_congr p 1 (by omega) fun x hx => fr2 x (by cpiA_omega), dec1]
    simp only [SvmState.readU8] at e2 e3
    simp only [LeanSVM.Verify.Harness.readAccDataLen, expectedCpiInfosList, expectedCpiInfo, e1, e2, e3,
      List.singleton_append]

/-- `x - P` is at least `W` (mod `2 ^ 64`) whenever `x` lies outside the non-wrapping window `[P, P + W)`. -/
private theorem cpiA_sub {x P W : UInt64} (h : P.toNat + W.toNat ≤ 2 ^ 64)
    (hx : x.toNat < P.toNat ∨ P.toNat + W.toNat ≤ x.toNat) : decide (x - P < W) = false := by
  have := x.toNat_lt
  rw [decide_eq_false_iff_not, UInt64.lt_iff_toNat_lt, UInt64.toNat_sub]
  omega

private theorem cpiA_ml {own : Bool} {v dl : UInt64}
    (h : dl.toNat + MAX_PERMITTED_DATA_INCREASE.toNat < 2 ^ 64) :
    (if (!own) = true then 0 else if v > dl then if v ≤ dl + MAX_PERMITTED_DATA_INCREASE then v
      else dl + MAX_PERMITTED_DATA_INCREASE else dl).toNat ≤ dl.toNat + MAX_PERMITTED_DATA_INCREASE.toNat := by
  have e := u64_add_toNat_noWrap h
  split
  · exact Nat.zero_le _
  split
  · split
    · exact e ▸ UInt64.le_iff_toNat_le.mp ‹_›
    · omega
  · omega

/-- No callee write window of a caller-serialized info meets account byte `x` outside that account's
slot, or outside its lamports when the callee does not own it. -/
private theorem cpiA_nw {o q : UInt64 → UInt8} {inv : CpiInvocation} {s : SvmState} {a : AccountView}
    {ip x : UInt64} (hip : ip.toNat + 24 ≤ STACK_MEM_HI.toNat) (hx : STACK_MEM_HI.toNat ≤ x.toNat)
    (h : accSlotDisjointFrom s a x 1 ∨
      (memEq32 o a.ownerPtr inv.progKeyPtr = false ∧ a.toNat + 80 ≤ x.toNat ∧ a.toNat + 80 < 2 ^ 64)) :
    cpiAccountWritable o q inv (expectedCpiInfo s ip a) x = false := by
  unfold cpiAccountWritable cpiWriteWindowOf
  cases cpiMetaAllowsWrite o inv (expectedCpiInfo s ip a)
  · rfl
  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, CpiWriteWindow.contains, expectedCpiInfo,
    AccountView.ownerPtr, AccountView.dataPtr]
  have d1 : ∀ P W : UInt64, P.toNat + W.toNat ≤ 2 ^ 64 → (x.toNat < P.toNat ∨ P.toNat + W.toNat ≤ x.toNat) →
      decide (x - P < W) = false := fun _ _ => cpiA_sub
  rcases h with ⟨h1, h2, h3, h4⟩ | ⟨hown, h5, h6⟩
  · have dML : ∀ W : UInt64, W.toNat ≤ (s.readU64 (a + ABI.accDataLenOffset)).toNat +
        MAX_PERMITTED_DATA_INCREASE.toNat → decide (x - (a + ABI.accDataOffset) < W) = false :=
      fun W hW => d1 _ _ (by cpiA_omega) (by cpiA_omega)
    rw [d1 (a + ABI.accLamportsOffset) 8 (by cpiA_omega) (by cpiA_omega),
      d1 (a + ABI.accOwnerOffset) 32 (by cpiA_omega) (by cpiA_omega), d1 (ip + 16) 8 (by cpiA_omega) (by cpiA_omega),
      d1 (a + ABI.accLamportsOffset + 8) 8 (by cpiA_omega) (by cpiA_omega)]
    simp only [Bool.and_false, Bool.false_or]
    exact Bool.and_eq_false_iff.mpr (Or.inr (dML _ (cpiA_ml h2)))
  · simp only [AccountView.ownerPtr] at hown
    simp only [hown, d1 (a + ABI.accLamportsOffset) 8 (by cpiA_omega) (by cpiA_omega), Bool.false_and,
      Bool.and_false, Bool.or_false]

/-- The decoded Core CPI buffer at `t`: the instruction, its `[op, amt]` data, the writable market meta at
index 1 and the seven caller infos (decoded from `s`); account memory is unchanged since `s`. -/
private abbrev cpiA_Pre (s t : SvmState) (buf : Ptr) (pp mkt : AccountView) (accs : List AccountView)
    (op : UInt8) (amt : UInt64) : Prop :=
  t.cpiHandler = s.cpiHandler ∧ MemStackOr s t (fun _ => False) ∧ t.readU64 buf = pp.keyPtr ∧
    t.readU64 (buf + 8) = buf + 40 ∧ t.readU64 (buf + 16) = 7 ∧ t.readU64 (buf + 24) = buf + 544 ∧
    t.readU64 (buf + 32) = 9 ∧ t.mem (buf + 544) = op ∧ t.readU64 (buf + 545) = amt ∧
    t.readU64 (buf + 56) = mkt.keyPtr ∧ t.mem (buf + 64) = 1 ∧
    decodeCpiInfos t.mem (buf + 152) 7 = expectedCpiInfosList s (buf + 152) accs

private theorem cpiA_setup {β : Type} {buf : Ptr} {pp a0 mkt a2 a3 a4 a5 a6 : AccountView} {op : UInt8}
    {amt : UInt64} {f : Unit → SolanaM β} {r : β} {s s' : SvmState}
    (hB : buf.toNat + 560 ≤ STACK_MEM_HI.toNat) (hS : s.stackSp.toNat ≤ buf.toNat)
    (hA : ∀ a ∈ [a0, mkt, a2, a3, a4, a5, a6], inAccMem a 88)
    (h : (cpiA_core buf pp a0 mkt a2 a3 a4 a5 a6 op amt >>= f) s = .ok r s') :
    ∃ t, cpiA_Pre s t buf pp mkt [a0, mkt, a2, a3, a4, a5, a6] op amt ∧ f () t = .ok r s' := by
  unfold cpiA_core at h
  simp only [bind_assoc] at h
  svm_symexec h
  clear hframe
  obtain ⟨⟨⟩, s5, h5, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨⟨⟩, s6, h6, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨⟨⟩, t, h7, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨-, c3, -⟩ := writeMeta_ok_spec _ _ _ _ _ _ (by cpiA_omega) hwriteMeta
  obtain ⟨-, c4, -, -, m1, w1, -⟩ := writeMeta_ok_spec _ _ _ _ _ _ (by cpiA_omega) hwriteMeta_1
  obtain ⟨-, c5, -, -, -, -, f5⟩ := writeMetasList_ok_spec _ _ _ _ (by cpiA_omega) h5
  replace f5 : memEqOutside s5.mem s₄.mem (inSpanNat (buf + 72) 80) := f5
  obtain ⟨c6, f6, d6⟩ := cpiA_infos (s0 := s) _ _ _ _ (by cpiA_omega) hA (by svm_frame_close) h6
  replace f6 : memEqOutside s6.mem s5.mem (inSpanNat (buf + 152) 392) := f6
  obtain ⟨-, c7, -, -, k0, k8, k16, k24, k32, f7⟩ := writeInstruction_ok_spec _ _ _ _ _ _ _ _ (by cpiA_omega) h7
  replace f7 : memEqOutside t.mem s6.mem (inSpanNat buf 40) := f7
  simp only [u64_add_0, u64_add_assoc, UInt64.reduceAdd] at hs₁ hs₂ w1
  have fD : memEqOutside t.mem s₂.mem (fun x => x.toNat < buf.toNat + 544) := by svm_frame_close
  have fM : memEqOutside t.mem s₄.mem (fun x => x.toNat < buf.toNat + 40 ∨ buf.toNat + 72 ≤ x.toNat) := by
    svm_frame_close
  have c2 : s₂.cpiHandler = s.cpiHandler := by
    rw [hs₂, hs₁]
    rfl
  refine ⟨t, ⟨c7.trans (c6.trans (c5.trans (c4.trans (c3.trans c2)))), by svm_frame_close, k0, k8, k16, k24, k32,
    ?_, ?_, ?_, ?_, (decodeCpiInfos_congr (buf + 152) 7 (by cpiA_omega) fun x hx => f7 x (by cpiA_omega)).trans d6⟩,
    h⟩
  · rw [fD _ (by cpiA_omega), hs₂, mem_writeU64_outside_span _ _ _ _ (by cpiA_omega) (by cpiA_omega), hs₁,
      mem_writeU8_same]
  · rw [readU64_eq_of_mem_eq_outside (by cpiA_omega) fD fun x hx => by cpiA_omega, hs₂,
      SvmState.readU64_writeU64_same]
  · rw [readU64_eq_of_mem_eq_outside (by cpiA_omega) fM fun x hx => by cpiA_omega, m1]
  · rw [fM _ (by cpiA_omega), w1]

private theorem cpiA_anyF {o q : UInt64 → UInt8} {inv : CpiInvocation} {s : SvmState} {x : UInt64}
    (hx : STACK_MEM_HI.toNat ≤ x.toNat) : ∀ (accs : List AccountView) (ip : Ptr),
    ip.toNat + 56 * accs.length ≤ STACK_MEM_HI.toNat →
    (∀ a ∈ accs, accSlotDisjointFrom s a x 1 ∨
      (memEq32 o a.ownerPtr inv.progKeyPtr = false ∧ a.toNat + 80 ≤ x.toNat ∧ a.toNat + 80 < 2 ^ 64)) →
    (expectedCpiInfosList s ip accs).any (fun i => cpiAccountWritable o q inv i x) = false
  | [], _, _, _ => rfl
  | a :: rest, ip, hb, h => by
    simp only [List.length_cons, List.mem_cons, forall_eq_or_imp] at hb h
    simp only [expectedCpiInfosList, List.any_cons]
    rw [cpiA_nw (ip := ip) (by omega) hx h.1, cpiA_anyF hx rest (ip + 56) (by cpiA_omega) h.2]
    rfl

/-- After a successful invoke of the Core CPI buffer (`u`; afterwards only stack above `buf + 560` changes up
to `t`), a contract-shaped callee spec yields `P` at the decoded invocation, the callee's proposal lands on the
market fields, and an 8-byte account span is kept when every account is slot-disjoint from it or is not owned
by the callee below it. -/
private theorem cpiA_post {s u t s' : SvmState} {buf sp sl : Ptr} {pp a0 mkt a2 a3 a4 a5 a6 : AccountView}
    {op : UInt8} {amt : UInt64} {P : (UInt64 → UInt8) → (UInt64 → UInt8) → CpiInvocation → CpiAccountInfo → Prop}
    (hB : buf.toNat + 560 ≤ STACK_MEM_HI.toNat) (hu : cpiA_Pre s u buf pp mkt [a0, mkt, a2, a3, a4, a5, a6] op amt)
    (hcp : t.cpiHandler = u.cpiHandler)
    (hfr : memEqOutside t.mem u.mem fun x => buf.toNat + 560 ≤ x.toNat ∧ x.toNat < STACK_MEM_HI.toNat)
    (hW : s.readU8 (mkt + ABI.accIsWritableOffset) ≠ 0) (hO : accOwner s mkt = accKey s pp)
    (hL : MktOff.size.toNat ≤ (s.readU64 (mkt + ABI.accDataLenOffset)).toNat)
    (hM : inAccMem mkt (88 + MktOff.size.toNat)) (hP : inAccMem pp 88)
    (hD : (s.readU64 (mkt + ABI.accDataLenOffset)).toNat + MAX_PERMITTED_DATA_INCREASE.toNat < 2 ^ 64)
    (hK0 : accKey s a0 ≠ accKey s mkt) (hA0 : inAccMem a0 88)
    (hC : ∀ mem prop inv mi, s.cpiHandler mem inv = (0, prop) → isProgInv (accKey s pp) mem inv →
      inv.dataLen = 9 → mem inv.dataPtr = op → cpiMetaInfo mem inv 1 = some mi →
      MktOff.size.toNat ≤ mi.dataLen.toNat → P mem prop inv mi)
    (hI : sysInvokeSignedC buf (buf + 152) 7 sp sl t = .ok 0 s') :
    let inv := decodeCpiInvocation t.mem buf (buf + 152) 7 sp sl t.callerProgramId t.txDataAllocated
    ∃ prop, isProgInv (accKey s pp) t.mem inv ∧ inv.dataLen = 9 ∧ t.mem inv.dataPtr = op ∧
      memReadU64 t.mem (inv.dataPtr + 1) = amt ∧ P t.mem prop inv (expectedCpiInfo s (buf + 152 + 56) mkt) ∧
      (∀ off : UInt64, off.toNat + 8 ≤ MktOff.size.toNat →
        s'.readU64 (mkt.dataPtr + off) = memReadU64 prop (mkt.dataPtr + off) ∧
        memReadU64 t.mem (mkt.dataPtr + off) = s.readU64 (mkt.dataPtr + off)) ∧
      s'.mem (mkt.dataPtr + MktOff.status) = prop (mkt.dataPtr + MktOff.status) ∧
      t.mem (mkt.dataPtr + MktOff.status) = s.mem (mkt.dataPtr + MktOff.status) ∧
      ∀ p, inAccMem p 8 → (∀ a ∈ [a0, mkt, a2, a3, a4, a5, a6], accSlotDisjointFrom s a p 8 ∨
        (accOwner s a ≠ accKey s pp ∧ inAccMem a 88 ∧ a.toNat + 80 ≤ p.toNat)) → s'.readU64 p = s.readU64 p := by
  intro inv
  obtain ⟨c0, fr0, k0, k8, k16, k24, k32, kop, kamt, km, kw, kinf⟩ := hu
  obtain ⟨hM1, hM2⟩ := hM
  obtain ⟨hP1, hP2⟩ := hP
  obtain ⟨hA01, hA02⟩ := hA0
  have rd (p : UInt64) (h1 : buf.toNat ≤ p.toNat) (h2 : p.toNat + 8 ≤ buf.toNat + 560) :
      t.readU64 p = u.readU64 p := readU64_eq_of_mem_eq_outside (by cpiA_omega) hfr fun x hx => by cpiA_omega
  have hInf : inv.infos = expectedCpiInfosList s (buf + 152) [a0, mkt, a2, a3, a4, a5, a6] :=
    (decodeCpiInfos_congr (buf + 152) 7 (by cpiA_omega) fun x hx => hfr x (by cpiA_omega)).trans kinf
  have hk : accKey t pp = accKey s pp := by svm_frame_close
  have ho : accOwner t mkt = accOwner s mkt := by svm_frame_close
  obtain ⟨-, -, -, prop, hcall, -, -, -, -, hcommit⟩ := sysInvokeSignedC_ok0_elim _ _ _ _ _ _ _ hI
  have hPg : inv.progKeyPtr = pp.keyPtr := (rd buf (by omega) (by omega)).trans k0
  have hPI : isProgInv (accKey s pp) t.mem inv := (isProgInv_iff_readPubkey _ t inv).mpr (hPg ▸ hk)
  have hDl : inv.dataLen = 9 := (rd (buf + 32) (by cpiA_omega) (by cpiA_omega)).trans k32
  have hDp : inv.dataPtr = buf + 544 := (rd (buf + 24) (by cpiA_omega) (by cpiA_omega)).trans k24
  have hOp : t.mem inv.dataPtr = op := by rw [hDp, hfr _ (by cpiA_omega), kop]
  have e8 := (rd (buf + 8) (by cpiA_omega) (by cpiA_omega)).trans k8
  have e16 := (rd (buf + 16) (by cpiA_omega) (by cpiA_omega)).trans k16
  have e56 := (rd (buf + 56) (by cpiA_omega) (by cpiA_omega)).trans km
  have hMw : cpiMetaAllowsWrite t.mem inv (expectedCpiInfo s (buf + 152 + 56) mkt) = true := by
    have e64 : t.mem (buf + 64) = 1 := (hfr _ (by cpiA_omega)).trans kw
    have hz : (buf + 40 == 0) = false := cpiA_nz (by cpiA_omega)
    simp only [SvmState.readU8] at hW
    simp [cpiMetaAllowsWrite, inv, decodeCpiInvocation, memReadU64_eq_readU64, e8, e16, expectedCpiInfo,
      decodeCpiMetas, u64_add_assoc, e56, e64, memEq32_self, hW, hz]
  have hOwn : memEq32 t.mem (expectedCpiInfo s (buf + 152 + 56) mkt).ownerPtr inv.progKeyPtr = true :=
    (memEq32_iff_readPubkey t _ _).mpr (hPg ▸ ho.trans (hO.trans hk.symm))
  have hmem : expectedCpiInfo s (buf + 152 + 56) mkt ∈ inv.infos := by
    rw [hInf]
    simp [expectedCpiInfosList]
  have hWr (x : UInt64) (hx : x - mkt.dataPtr < s.readU64 (mkt + ABI.accDataLenOffset)) : s'.mem x = prop x := by
    rw [hcommit x, cpiAddrWritable_of_owned_data _ _ _ _ x hmem hMw hOwn hD hx]
    rfl
  have hMi : cpiMetaInfo t.mem inv 1 = some (expectedCpiInfo s (buf + 152 + 56) mkt) := by
    have hk0 : accKey t a0 = accKey s a0 := by svm_frame_close
    have hkm : accKey t mkt = accKey s mkt := by svm_frame_close
    have hne : memEq32 t.mem a0.keyPtr mkt.keyPtr = false :=
      Bool.eq_false_iff.mpr fun q => hK0 (hk0.symm.trans (((memEq32_iff_readPubkey t _ _).mp q).trans hkm))
    simp only [cpiMetaInfo, resolveCpiInfo_eq_find?, hInf]
    simp [inv, decodeCpiInvocation, memReadU64_eq_readU64, e8, e16, decodeCpiMetas, u64_add_assoc, e56,
      expectedCpiInfosList, expectedCpiInfo, memEq32_self, hne]
  have hAmt : memReadU64 t.mem (inv.dataPtr + 1) = amt := by
    rw [hDp, memReadU64_eq_readU64, rd _ (by cpiA_omega) (by cpiA_omega)]
    simpa only [u64_add_assoc, UInt64.reduceAdd] using kamt
  have hSt : MktOff.status.toNat < MktOff.size.toNat := by decide
  refine ⟨prop, hPI, hDl, hOp, hAmt, hC _ _ _ _ ((hcp.trans c0) ▸ hcall) hPI hDl hOp hMi hL, fun off hoff =>
    ⟨readU64_eq_of_memEqRange (s2 := { s' with mem := prop }) (by cpiA_omega) fun x hx => hWr x (by cpiA_omega),
      (memReadU64_eq_readU64 t _).trans (by svm_frame_close)⟩, hWr _ (by cpiA_omega),
    (by svm_frame_close : t.readU8 _ = s.readU8 _), fun p hp hall => ?_⟩
  obtain ⟨hp1, hp2⟩ := hp
  refine readU64_eq_of_memEqRange (Nat.le_of_lt hp2) fun x hx => ?_
  have hx1 : STACK_MEM_HI.toNat ≤ x.toNat := by cpiA_omega
  have hF : cpiAddrWritable t.mem prop inv x = false := by
    unfold cpiAddrWritable
    rw [hInf]
    refine cpiA_anyF hx1 _ _ (by cpiA_omega) fun a ha => ?_
    rcases hall a ha with h | ⟨h1, ⟨h2, h3⟩, h4⟩
    · exact Or.inl (by cpiA_omega)
    · have e : accOwner t a = accOwner s a := by svm_frame_close
      refine Or.inr ⟨Bool.eq_false_iff.mpr fun q => h1 ?_, by cpiA_omega, by omega⟩
      exact e.symm.trans (((memEq32_iff_readPubkey t _ _).mp q).trans (hPg ▸ hk))
  rw [hcommit x, hF]
  exact (hfr x (by omega)).trans (fr0 x fun h => h.elim (by omega) id)

private theorem cpiDepositInsurance_ok
    {pool receipt owner dex mkt srcTok mint vaultPda tokProg percProg : AccountView}
    {accs7 : Ptr} {amount : UInt64} {s s' : SvmState}
    (hSpLo : 560 < s.stackSp.toNat) (hSpHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hA0 : s.readU64 (accs7 + 0) = dex) (hA1 : s.readU64 (accs7 + 8) = mkt)
    (hA2 : s.readU64 (accs7 + 16) = owner) (hA3 : s.readU64 (accs7 + 24) = srcTok)
    (hA4 : s.readU64 (accs7 + 32) = mint) (hA5 : s.readU64 (accs7 + 40) = vaultPda)
    (hA6 : s.readU64 (accs7 + 48) = tokProg)
    (hMktWrt : s.readU8 (mkt + ABI.accIsWritableOffset) ≠ 0)
    (hMktOwn : accOwner s mkt = accKey s percProg)
    (hMktLen : MktOff.size.toNat ≤ (s.readU64 (mkt + ABI.accDataLenOffset)).toNat)
    (hLayout : InsDepositLayoutOk s pool receipt owner dex mkt srcTok mint vaultPda tokProg percProg)
    (hCore : CoreInsDepositCpiContract (accKey s percProg) s.cpiHandler)
    (h : cpiDepositInsurance percProg accs7 amount IxOp.depositInsurance s = .ok () s') :
    (s.readU64 (AccountView.dataPtr mkt + MktOff.insurance)).toNat + amount.toNat < 2 ^ 64 ∧
    s'.readU64 (AccountView.dataPtr mkt + MktOff.insurance) =
      s.readU64 (AccountView.dataPtr mkt + MktOff.insurance) + amount ∧
    s'.readU64 (AccountView.dataPtr mkt + MktOff.insFronted) =
      s.readU64 (AccountView.dataPtr mkt + MktOff.insFronted) ∧
    s'.readU8 (AccountView.dataPtr mkt + MktOff.status) =
      s.readU8 (AccountView.dataPtr mkt + MktOff.status) ∧
    s'.readU64 (AccountView.dataPtr pool + InsPoolOff.totalShares) =
      s.readU64 (AccountView.dataPtr pool + InsPoolOff.totalShares) ∧
    s'.readU64 (AccountView.dataPtr receipt + InsRecOff.shares) =
      s.readU64 (AccountView.dataPtr receipt + InsRecOff.shares) ∧
    (∀ off : UInt64, off.toNat + 8 ≤ InsRecOff.size.toNat →
      s'.readU64 (AccountView.dataPtr receipt + off) = s.readU64 (AccountView.dataPtr receipt + off)) := by
  unfold cpiDepositInsurance at h
  svm_symexec h 8
  rw [hA0, hA1, hA2, hA3, hA4, hA5, hA6] at h
  subst hs₁
  replace h : (cpiA_core buf percProg dex mkt owner srcTok mint vaultPda tokProg IxOp.depositInsurance amount >>=
      fun _ => sysInvokeSignedC buf (buf + 152) 7 0 0 >>= fun rc => SolanaM.require (rc == 0) rc)
      (SymExec.withStackSp s buf) = .ok () s' := by
    simpa only [cpiA_core, writeMetasList, writeInfosList, bind_assoc, pure_bind, u64_add_assoc,
      UInt64.reduceAdd] using h
  have hA7 : ∀ a ∈ [dex, mkt, owner, srcTok, mint, vaultPda, tokProg], inAccMem a 88 :=
    fun a ha => inAccMem_of_slotDisj (hLayout.cpiDisjPool a ha)
  obtain ⟨u, hu, h⟩ := cpiA_setup (by omega) (SymExec.withStackSp_stackSp s buf ▸ Nat.le_refl _) hA7 h
  obtain ⟨rc, t, hI, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨hrc, rfl⟩ := (do_require_ok_iff ..).mp h
  rw [beq_iff_eq.mp hrc] at hI
  obtain ⟨prop, -, -, -, ha, ⟨hNW, hIns, hFr, hSt⟩, hm, hs, hts, hk⟩ := cpiA_post (by omega) hu rfl
    (fun _ _ => rfl) hMktWrt hMktOwn hMktLen hLayout.mktMem hLayout.percMem hLayout.mktDlNW hLayout.dexMktKeyNe
    (hA7 dex (by simp)) hCore hI
  dsimp only [expectedCpiInfo] at hNW hIns hFr hSt
  rw [ha, (hm _ (by decide)).2] at hNW hIns
  rw [(hm _ (by decide)).2] at hFr
  have hRm := hLayout.recMem
  have hPm := hLayout.poolMem
  have hR (off : UInt64) (ho : off.toNat + 8 ≤ InsRecOff.size.toNat) :
      s'.readU64 (AccountView.dataPtr receipt + off) = s.readU64 (AccountView.dataPtr receipt + off) := by
    refine hk _ (by cpiA_omega) fun a ha => Or.inl (?_ : accSlotDisjointFrom s a _ 8)
    have := hLayout.cpiDisjRec a ha
    cpiA_omega
  have hT : InsPoolOff.totalShares.toNat + 8 ≤ InsPoolOff.size.toNat := by decide
  exact ⟨hNW, (hm _ (by decide)).1.trans hIns, (hm _ (by decide)).1.trans hFr, hs.trans (hSt.trans hts),
    hk _ (by cpiA_omega) fun a ha => Or.inl (hLayout.cpiDisjPool a ha), hR _ (by decide), hR⟩

private theorem cpiWithdrawInsurance_ok
    {pool receipt owner dex mkt destTok mint vaultPda tokProg percProg : AccountView}
    {accs7 : Ptr} {payout : UInt64} {cooldownPtr delayPtr : Ptr} {bump : UInt8} {op : UInt8} {tag : UInt64}
    {off : UInt64}
    {s s' : SvmState} (hOff : off = MktOff.insurance ∨ off = MktOff.buffer)
    (hSpLo : 736 < s.stackSp.toNat) (hSpHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hA0 : s.readU64 (accs7 + 0) = dex) (hA1 : s.readU64 (accs7 + 8) = mkt)
    (hA2 : s.readU64 (accs7 + 16) = pool) (hA3 : s.readU64 (accs7 + 24) = destTok)
    (hA4 : s.readU64 (accs7 + 32) = mint) (hA5 : s.readU64 (accs7 + 40) = vaultPda)
    (hA6 : s.readU64 (accs7 + 48) = tokProg)
    (hMktWrt : s.readU8 (mkt + ABI.accIsWritableOffset) ≠ 0)
    (hMktOwn : accOwner s mkt = accKey s percProg)
    (hMktLen : MktOff.size.toNat ≤ (s.readU64 (mkt + ABI.accDataLenOffset)).toNat)
    (hCdMem : inAccMem cooldownPtr 8) (hDelMem : inAccMem delayPtr 8)
    (hLayout : InsWithdrawLayoutOk s pool receipt owner dex mkt destTok mint vaultPda tokProg percProg)
    (hCore : CoreWithdrawCpiContract (accKey s percProg) s.cpiHandler op off)
    (h : cpiWithdrawInsurance percProg accs7 payout (AccountView.keyPtr mkt) cooldownPtr delayPtr bump op tag s =
      .ok () s') :
    payout.toNat ≤ (s.readU64 (AccountView.dataPtr mkt + off)).toNat ∧
    s'.readU64 (AccountView.dataPtr mkt + off) =
      s.readU64 (AccountView.dataPtr mkt + off) - payout ∧
    s'.readU64 (AccountView.dataPtr mkt + MktOff.insFronted) =
      s.readU64 (AccountView.dataPtr mkt + MktOff.insFronted) ∧
    s'.readU8 (AccountView.dataPtr mkt + MktOff.status) =
      s.readU8 (AccountView.dataPtr mkt + MktOff.status) ∧
    s'.readU64 (AccountView.dataPtr pool + InsPoolOff.totalShares) =
      s.readU64 (AccountView.dataPtr pool + InsPoolOff.totalShares) ∧
    s'.readU64 (AccountView.dataPtr receipt + InsRecOff.shares) =
      s.readU64 (AccountView.dataPtr receipt + InsRecOff.shares) ∧
    (∀ off : UInt64, off.toNat + 8 ≤ InsRecOff.size.toNat →
      s'.readU64 (AccountView.dataPtr receipt + off) = s.readU64 (AccountView.dataPtr receipt + off)) ∧
    (∃ (sCpi : SvmState) (inv : CpiInvocation),
      isProgInv (accKey s percProg) sCpi.mem inv ∧
      inv.dataLen = 9 ∧ sCpi.mem inv.dataPtr = op ∧
      memReadU64 sCpi.mem (inv.dataPtr + 1) = payout ∧
      inv.seedsLen = 1 ∧
      decodeSignerSeedGroup sCpi.mem (memReadU64 sCpi.mem inv.seedsPtr)
        (memReadU64 sCpi.mem (inv.seedsPtr + 8)).toNat =
        some (u64ToLeBytes tag ++ pubkeyToBytes (accKey s mkt) ++
          u64ToLeBytes (s.readU64 cooldownPtr) ++
          (if s.readU64 delayPtr = 0 then [] else u64ToLeBytes (s.readU64 delayPtr)) ++ [bump])) := by
  have hOffFit : off.toNat + 8 ≤ MktOff.size.toNat := by
    rcases hOff with rfl | rfl <;> decide
  unfold cpiWithdrawInsurance at h
  svm_symexec h 8
  rw [hA0, hA1, hA2, hA3, hA4, hA5, hA6] at h
  subst hs₁
  replace h : (cpiA_core buf percProg dex mkt pool destTok mint vaultPda tokProg op payout >>= fun _ =>
      writeInsPoolPdaSeedsD (buf + 560) (AccountView.keyPtr mkt) cooldownPtr delayPtr bump tag >>= fun _ =>
      sysInvokeSignedC buf (buf + 152) 7 (buf + 640) 1 >>= fun rc => SolanaM.require (rc == 0) rc)
      (SymExec.withStackSp s buf) = .ok () s' := by
    simpa only [cpiA_core, writeMetasList, writeInfosList, bind_assoc, pure_bind, u64_add_assoc,
      UInt64.reduceAdd] using h
  have hA7 : ∀ a ∈ [dex, mkt, pool, destTok, mint, vaultPda, tokProg], inAccMem a 88 :=
    fun a ha => inAccMem_of_slotDisj (hLayout.cpiDisjRec a ha)
  obtain ⟨u, hu, h⟩ := cpiA_setup (by omega) (SymExec.withStackSp_stackSp s buf ▸ Nat.le_refl _) hA7 h
  obtain ⟨⟨⟩, t, hS, h⟩ := (bind_ok_iff ..).mp h
  have hMm := hLayout.mktMem
  obtain ⟨sc, -, sf, sd⟩ := cpiA_seeds (fun e => absurd (congrArg UInt64.toNat e) (by cpiA_omega))
    (by cpiA_omega) (by cpiA_omega) hCdMem ⟨by cpiA_omega, by cpiA_omega⟩ hS
  obtain ⟨rc, s2, hI, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨hrc, rfl⟩ := (do_require_ok_iff ..).mp h
  rw [beq_iff_eq.mp hrc] at hI
  have hu' := hu
  obtain ⟨-, fr0, -⟩ := hu'
  obtain ⟨prop, hPI, hDl, hOp, ha, ⟨hLe, hCash, hFr, hSt⟩, hm, hs, hts, hk⟩ := cpiA_post (by omega) hu sc
    (fun x hx => sf x (by cpiA_omega)) hMktWrt hMktOwn hMktLen hLayout.mktMem hLayout.percMem hLayout.mktDlNW
    hLayout.dexMktKeyNe (hA7 dex (by simp)) hCore hI
  dsimp only [expectedCpiInfo] at hLe hCash hFr hSt
  rw [ha, (hm _ hOffFit).2] at hLe hCash
  rw [(hm _ (by decide)).2] at hFr
  have hRm := hLayout.recMem
  have hPm := hLayout.poolMem
  have hT : InsPoolOff.totalShares.toNat + 8 ≤ InsPoolOff.size.toNat := by decide
  have hRs : InsRecOff.shares.toNat + 8 ≤ InsRecOff.size.toNat := by decide
  have hk1 : readPubkey u mkt.keyPtr = accKey s mkt :=
    readPubkey_eq_of_mem_eq_outside (by cpiA_omega) fr0 fun x hx h => Or.elim h (by cpiA_omega) id
  have hk2 : u.readU64 cooldownPtr = s.readU64 cooldownPtr :=
    readU64_eq_of_mem_eq_outside (by cpiA_omega) fr0 fun x hx h => Or.elim h (by cpiA_omega) id
  have hk3 : u.readU64 delayPtr = s.readU64 delayPtr :=
    readU64_eq_of_mem_eq_outside (by cpiA_omega) fr0 fun x hx h => Or.elim h (by cpiA_omega) id
  simp only [u64_add_assoc, UInt64.reduceAdd] at sd
  have hR (off : UInt64) (ho : off.toNat + 8 ≤ InsRecOff.size.toNat) :
      s'.readU64 (AccountView.dataPtr receipt + off) = s.readU64 (AccountView.dataPtr receipt + off) := by
    refine hk _ (by cpiA_omega) fun a ha => Or.inl (?_ : accSlotDisjointFrom s a _ 8)
    have := hLayout.cpiDisjRec a ha
    cpiA_omega
  refine ⟨hLe, (hm _ hOffFit).1.trans hCash, (hm _ (by decide)).1.trans hFr, hs.trans (hSt.trans hts),
    hk _ (by cpiA_omega) fun a ha => ?_, hR _ (by decide), hR, t, _, hPI, hDl, hOp, ha, rfl, ?_⟩
  · by_cases e : a = pool
    · subst e
      exact Or.inr ⟨hLayout.poolNotCoreOwned, ⟨hPm.1, by cpiA_omega⟩, by cpiA_omega⟩
    · exact Or.inl (hLayout.cpiDisjPool a (by simp_all))
  · rw [← hk1, ← hk2, ← hk3]
    simpa only [decodeCpiInvocation, memReadU64_eq_readU64, u64_add_assoc, UInt64.reduceAdd] using sd

/-- One signer-seed group that signs `keyPtr` proves the key is that group's PDA. -/
private theorem signedBySeeds_one_derive {mem : UInt64 → UInt8} {cp : List UInt8} {keyPtr sp : UInt64}
    {seeds : List UInt8} (hNz : sp ≠ 0)
    (hDec : decodeSignerSeedGroup mem (memReadU64 mem sp) (memReadU64 mem (sp + 8)).toNat = some seeds)
    (h : cpiSignedBySeeds mem cp keyPtr sp 1 = true) :
    pdaDerive seeds cp = memReadBytes mem keyPtr 32 := by
  simp [cpiSignedBySeeds, cpiSignedBySeedsLoop, hNz, hDec, MAX_CPI_SIGNERS] at h
  rw [pdaDerive, List.append_assoc]
  exact h.2.1

/-- **`InitPool` PDA derivation at the System `Allocate` CPI.** If the outlined PDA-signed `Allocate` succeeds for a
`pool` that is not a transaction signer, Agave's privilege check (`cpiPrivilegesValid`) forces the pool key to be the
exact PDA of the seed group `[tag, mkt, cooldown, (delay if ≠ 0), bump]` under the calling program. -/
theorem systemAllocateInsPoolSigned_pda {sysProg pool : AccountView} {space : UInt64} {mk cd : Ptr}
    {delay : UInt64} {bump : UInt8} {tag : UInt64} {s s' : SvmState}
    (hSpLo : 312 < s.stackSp.toNat) (hSpHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hPool : inAccMem pool 88) (hMk : inAccMem mk 32) (hCd : inAccMem cd 8)
    (hNS : s.readU8 (pool + ABI.accIsSignerOffset) = 0)
    (h : systemAllocateInsPoolSigned sysProg pool space mk cd delay bump tag s = .ok () s') :
    pdaDerive (u64ToLeBytes tag ++ pubkeyToBytes (readPubkey s mk) ++ u64ToLeBytes (s.readU64 cd) ++
      (if delay = 0 then [] else u64ToLeBytes delay) ++ [bump]) s.callerProgramId =
      pubkeyToBytes (accKey s pool) := by
  unfold systemAllocateInsPoolSigned at h
  svm_symexec h 4
  obtain ⟨⟨⟩, s5, h5, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨⟨⟩, s6, h6, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨⟨⟩, s7, h7, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨⟨⟩, s8, h8, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨rc, t, hI, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨hrc, -⟩ := (do_require_ok_iff ..).mp h
  rw [beq_iff_eq.mp hrc] at hI
  obtain ⟨-, -, hPriv, -⟩ := sysInvokeSignedC_ok0_elim _ _ _ _ _ _ _ hI
  obtain ⟨-, -, cp5, -, m0, mw, ms, f5⟩ := writeMeta_ok_spec _ _ _ _ _ _ (by cpiA_omega) h5
  replace f5 : memEqOutside s5.mem s₄.mem (inSpanNat (buf + 40) 10) := f5
  obtain ⟨-, f6, d6⟩ := cpiA_infos (s0 := s) [pool] (buf + 56) s5 s6 (by cpiA_omega)
    (fun a ha => (List.mem_singleton.mp ha) ▸ hPool) (by svm_frame_close)
    ((bind_ok_iff ..).mpr ⟨(), s6, h6, rfl⟩)
  replace f6 : memEqOutside s6.mem s5.mem (inSpanNat (buf + 56) 56) := f6
  obtain ⟨-, -, cp7, -, -, k8, k16, -, -, f7⟩ := writeInstruction_ok_spec _ _ _ _ _ _ _ _ (by cpiA_omega) h7
  replace f7 : memEqOutside s7.mem s6.mem (inSpanNat buf 40) := f7
  obtain ⟨-, cp8, f8, sd⟩ := cpiA_seeds (sbuf := buf + 128) (fun e => absurd (congrArg UInt64.toNat e)
    (by cpiA_omega)) (by cpiA_omega) hMk hCd ⟨by cpiA_omega, by cpiA_omega⟩ h8
  have hMP : memReadU64 s8.mem (buf + 8) = buf + 40 := by
    rw [memReadU64_eq_readU64, ← k8]
    svm_frame_close
  have hML : memReadU64 s8.mem (buf + 16) = 1 := by
    rw [memReadU64_eq_readU64, ← k16]
    svm_frame_close
  have hK0 : memReadU64 s8.mem (buf + 40) = pool.keyPtr := by
    rw [memReadU64_eq_readU64, ← m0]
    svm_frame_close
  have hW0 : s8.mem (buf + 40 + 8) = 1 := by
    rw [← mw]
    exact (by svm_frame_close : s8.readU8 (buf + 40 + 8) = s5.readU8 (buf + 40 + 8))
  have hS0 : s8.mem (buf + 40 + 9) = 1 := by
    rw [← ms]
    exact (by svm_frame_close : s8.readU8 (buf + 40 + 9) = s5.readU8 (buf + 40 + 9))
  have hInf : decodeCpiInfos s8.mem (buf + 56) 1 = [expectedCpiInfo s (buf + 56) pool] :=
    (decodeCpiInfos_congr (buf + 56) 1 (by cpiA_omega) fun x hx => (f8 x (by cpiA_omega)).trans
      (f7 x (by cpiA_omega))).trans d6
  have hNot : (expectedCpiInfo s (buf + 56) pool).isSigner = false := by
    simp only [expectedCpiInfo]
    simp only [SvmState.readU8] at hNS
    simp [hNS]
  obtain ⟨hSig, -⟩ := nonSigner_cpi_requires_pda_and_offCurve hPriv
    (m := { pubkeyPtr := pool.keyPtr, isWritable := true, isSigner := true }) (by
      simp [decodeCpiInvocation, hMP, hML, decodeCpiMetas, hK0, hW0, hS0]) rfl (by
      simp [decodeCpiInvocation, hInf, expectedCpiInfo, memEq32_self]) hNot
  simp only [decodeCpiInvocation, expectedCpiInfo] at hSig
  rw [← memReadU64_eq_readU64, ← memReadU64_eq_readU64,
    show buf + 128 + 88 = buf + 128 + 80 + 8 by simp only [u64_add_assoc, UInt64.reduceAdd]] at sd
  have hD := signedBySeeds_one_derive (fun e => absurd (congrArg UInt64.toNat e) (by cpiA_omega)) sd hSig
  simp only [u64_add_0] at hs₂ hs₃ hs₄
  have ⟨hMk1, hMk2⟩ := hMk
  have ⟨hCd1, hCd2⟩ := hCd
  have ⟨hP1, hP2⟩ := hPool
  have eMk : readPubkey s7 mk = readPubkey s mk := by svm_frame_close
  have eCd : s7.readU64 cd = s.readU64 cd := by svm_frame_close
  have eDl : s7.readU64 (buf + 304) = delay := by svm_frame_close
  have cp6 : s6.callerProgramId = s5.callerProgramId := (writeAccountInfo_ok_spec _ _ _ _ (by cpiA_omega) h6).2.2.1
  have cp4 : s₄.callerProgramId = s.callerProgramId := by
    subst hs₄ hs₃ hs₂ hs₁
    rfl
  have eKey : memReadBytes s8.mem pool.keyPtr 32 = pubkeyToBytes (accKey s pool) := by
    rw [memReadBytes_32_eq_pubkeyToBytes]
    exact congrArg pubkeyToBytes (show readPubkey s8 pool.keyPtr = readPubkey s pool.keyPtr by svm_frame_close)
  rw [eMk, eCd, eDl, cp8, cp7, cp6, cp5, cp4, eKey] at hD
  exact hD

/-- The `minShares` update on a deposit: the first size, else the smaller of the old minimum and the new size. -/
private theorem minShares_deposit_nat (oRS oMin newRec : UInt64) :
    (if oRS == 0 then newRec else if oMin <= newRec then oMin else newRec).toNat =
      if oRS.toNat = 0 then newRec.toNat else min oMin.toNat newRec.toNat := by
  by_cases h0 : oRS = 0
  · simp [h0]
  · have hn : oRS.toNat ≠ 0 := fun h => h0 (UInt64.toNat_inj.mp h)
    by_cases hle : oMin ≤ newRec
    · simp [h0, hn, hle, Nat.min_eq_left (UInt64.le_iff_toNat_le.mp hle)]
    · simp [h0, hn, hle, Nat.min_eq_right (Nat.le_of_lt (UInt64.lt_iff_toNat_lt.mp (Std.not_le.mp hle)))]

private theorem depB_clock {β : Type} {f : UInt64 → SolanaM β} {r : β} {s t : SvmState}
    (room : 41 ≤ s.stackSp.toNat) (run : (InsuranceModule.getClockSlot >>= f) s = .ok r t) :
    ∃ u, u.cpiHandler = s.cpiHandler ∧ SymExec.SymFrame (fun _ => False) s u ∧ StackStep s u 40 ∧
      f s.slot u = .ok r t := by
  obtain ⟨v, u, hc, hf⟩ := (bind_ok_iff ..).mp run
  obtain ⟨w, hw, hF, hS, hn⟩ := AgaveAuto.step_getClockSlot room
    ((bind_ok_iff ..).mpr ⟨v, u, ins_getClockSlot_eq v s u hc, hf⟩)
  exact ⟨w, SvmMetaPres.getClockSlot.cpiHandler hw, hF, hS, hn⟩

private theorem depB_pres {s t : SvmState}
    {pool receipt owner dex mkt srcTok mint vaultPda tokProg percProg : AccountView}
    (hL : InsDepositLayoutOk s pool receipt owner dex mkt srcTok mint vaultPda tokProg percProg)
    (hF : MemStackOr s t (fun x => inSpan (AccountView.dataPtr receipt) InsRecOff.size x ∨
      inSpan (pool.dataPtr + InsPoolOff.totalShares) 8 x)) :
    InsDepositLayoutOk t pool receipt owner dex mkt srcTok mint vaultPda tokProg percProg ∧
    accKey t percProg = accKey s percProg ∧ accOwner t mkt = accOwner s mkt ∧
    t.readU8 (mkt + ABI.accIsWritableOffset) = s.readU8 (mkt + ABI.accIsWritableOffset) ∧
    t.readU64 (mkt + ABI.accDataLenOffset) = s.readU64 (mkt + ABI.accDataLenOffset) ∧
    t.readU64 (AccountView.dataPtr mkt + MktOff.insurance) = s.readU64 (AccountView.dataPtr mkt + MktOff.insurance) ∧
    t.readU64 (AccountView.dataPtr mkt + MktOff.insFronted) =
      s.readU64 (AccountView.dataPtr mkt + MktOff.insFronted) ∧
    t.readU8 (AccountView.dataPtr mkt + MktOff.status) = s.readU8 (AccountView.dataPtr mkt + MktOff.status) := by
  have v1 : SpanValid (AccountView.dataPtr receipt) InsRecOff.size := inAccMem_sub hL.recMem (by decide)
  have v2 : SpanValid (AccountView.dataPtr pool) InsPoolOff.size := inAccMem_sub hL.poolMem (by decide)
  have v3 : SpanValid (AccountView.dataPtr mkt) MktOff.size := inAccMem_sub hL.mktMem (by decide)
  have v4 : SpanValid percProg 88 := hL.percMem
  have ⟨_, _, _, _, _, _, d3, d4, d2, d1, _, _, _⟩ := hL
  have dl : ∀ a ∈ [dex, mkt, owner, srcTok, mint, vaultPda, tokProg],
      t.readU64 (a + ABI.accDataLenOffset) = s.readU64 (a + ABI.accDataLenOffset) := fun a ha => by
    obtain ⟨h1, h2, h3, h4⟩ := hL.cpiDisjRec a ha
    obtain ⟨-, -, -, h5⟩ := hL.cpiDisjPool a ha
    svm_frame_close
  have mk : ∀ off : UInt64, off.toNat + 8 ≤ MktOff.size.toNat →
      t.readU64 (AccountView.dataPtr mkt + off) = s.readU64 (AccountView.dataPtr mkt + off) := fun off ho => by
    svm_frame_close
  have kd : accKey t dex = accKey s dex := by
    obtain ⟨h1, h2, h3, h4⟩ := hL.cpiDisjRec dex (by simp)
    obtain ⟨-, -, -, h5⟩ := hL.cpiDisjPool dex (by simp)
    svm_frame_close
  obtain ⟨h1, h2, h3, h4⟩ := hL.cpiDisjRec mkt (by simp)
  obtain ⟨-, -, -, h5⟩ := hL.cpiDisjPool mkt (by simp)
  have km : accKey t mkt = accKey s mkt := by svm_frame_close
  refine ⟨{ hL with
    dexMktKeyNe := kd ▸ km ▸ hL.dexMktKeyNe
    mktDlNW := dl mkt (by simp) ▸ hL.mktDlNW
    cpiDisjPool := fun a ha => by simpa only [accSlotDisjointFrom, dl a ha] using hL.cpiDisjPool a ha
    cpiDisjRec := fun a ha => by simpa only [accSlotDisjointFrom, dl a ha] using hL.cpiDisjRec a ha },
    ?_, ?_, ?_, dl mkt (by simp), mk _ (by decide), mk _ (by decide), ?_⟩
  all_goals svm_frame_close

/-- The deposit handler credits cash and writes the exact priced shares. An initialized pool takes a deposit step. -/
theorem compiled_insDeposit_refines_insPoolStep {input : Ptr} {s s' : SvmState}
    (hSpLo : 672 < s.stackSp.toNat) (hSpHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hK : peekPoolKind input s = .ok 0 s) (h : InsuranceModule.handleDeposit input s = .ok () s') :
    ∃ (n : UInt64) (pool receipt owner dex mkt srcTok mint vaultPda tokProg percProg : AccountView)
      (ix : LeanSVM.ByteSlice) (progId : Ptr),
      parseIxOnly input s = .ok (n, pool, ix, progId) s ∧ 10 ≤ n.toNat ∧ 9 ≤ ix.len.toNat ∧
      AccountView.nextCursor pool s = .ok receipt s ∧ AccountView.nextCursor receipt s = .ok owner s ∧
      AccountView.nextCursor owner s = .ok dex s ∧ AccountView.nextCursor dex s = .ok mkt s ∧
      AccountView.nextCursor mkt s = .ok srcTok s ∧ AccountView.nextCursor srcTok s = .ok mint s ∧
      AccountView.nextCursor mint s = .ok vaultPda s ∧ AccountView.nextCursor vaultPda s = .ok tokProg s ∧
      AccountView.nextCursor tokProg s = .ok percProg s ∧ s.readU8 (owner + ABI.accIsSignerOffset) ≠ 0 ∧
      accOwner s pool = readPubkey s progId ∧ s.readU32 (AccountView.dataPtr pool + InsPoolOff.magic) = MAGIC_INS_POOL ∧
      accKey s percProg = readPubkey s (AccountView.dataPtr pool + InsPoolOff.percolatorProg) ∧
      accKey s mkt = readPubkey s (AccountView.dataPtr pool + InsPoolOff.market) ∧ accOwner s mkt = accKey s percProg ∧
      s.readU32 (AccountView.dataPtr mkt + MktOff.magic) = MAGIC_MARKET ∧
      (InsDepositLayoutOk s pool receipt owner dex mkt srcTok mint vaultPda tokProg percProg →
       CoreInsDepositCpiContract (accKey s percProg) s.cpiHandler → ∃ minted newTotSh : UInt64,
       let amt  := (s.readU64 (ix.ptr + 1)).toNat
       let I    := (s.readU64 (AccountView.dataPtr mkt + MktOff.insurance)).toNat
       let F    := (s.readU64 (AccountView.dataPtr mkt + MktOff.insFronted)).toNat
       let S    := (s.readU64 (AccountView.dataPtr pool + InsPoolOff.totalShares)).toNat
       let res  := decide (s.readU8 (AccountView.dataPtr mkt + MktOff.status) = STATUS_RESOLVED)
       let I'   := (s'.readU64 (AccountView.dataPtr mkt + MktOff.insurance)).toNat
       let F'   := (s'.readU64 (AccountView.dataPtr mkt + MktOff.insFronted)).toNat
       let S'   := (s'.readU64 (AccountView.dataPtr pool + InsPoolOff.totalShares)).toNat
       let res' := decide (s'.readU8 (AccountView.dataPtr mkt + MktOff.status) = STATUS_RESOLVED)
       0 < amt ∧ I' = I + amt ∧ F' = F ∧ res' = res ∧ S' = newTotSh.toNat ∧
       (s'.readU64 (AccountView.dataPtr receipt + InsRecOff.shares)).toNat =
         (if s.readU32 (AccountView.dataPtr receipt + InsRecOff.magic) = 0 then 0
          else (s.readU64 (AccountView.dataPtr receipt + InsRecOff.shares)).toNat) + minted.toNat ∧
       s'.readU64 (AccountView.dataPtr receipt + InsRecOff.startSlot) = s.slot ∧
       (s'.readU64 (AccountView.dataPtr receipt + InsRecOff.minShares)).toNat =
         (if (if s.readU32 (AccountView.dataPtr receipt + InsRecOff.magic) = 0 then 0
              else (s.readU64 (AccountView.dataPtr receipt + InsRecOff.shares)).toNat) = 0
          then (if s.readU32 (AccountView.dataPtr receipt + InsRecOff.magic) = 0 then 0
              else (s.readU64 (AccountView.dataPtr receipt + InsRecOff.shares)).toNat) + minted.toNat
          else min (s.readU64 (AccountView.dataPtr receipt + InsRecOff.minShares)).toNat
            ((if s.readU32 (AccountView.dataPtr receipt + InsRecOff.magic) = 0 then 0
              else (s.readU64 (AccountView.dataPtr receipt + InsRecOff.shares)).toNat) + minted.toNat)) ∧
       ((S = 0 ∧ DEAD_INS_SHARES.toNat < amt ∧ minted.toNat = amt - DEAD_INS_SHARES.toNat ∧
          S' = I + F + amt ∧ DEAD_INS_SHARES.toNat + minted.toNat ≤ S' ∧ 0 < S') ∨
        (0 < S ∧ 0 < I + F ∧ 0 < minted.toNat ∧ minted.toNat = (amt * S) / (I + F) ∧ S' = S + minted.toNat ∧
          (∀ maxFrontBps : Nat, InsPoolStep maxFrontBps (I, F, S, res) (I', F', S', res')) ∧
          (I + F) * S' ≤ (I' + F') * S ∧ I * S' ≤ I' * S))) := by
  have hSp : StackRoom s 672 := ⟨by omega, hSpHi⟩
  replace h := handleDeposit_of_kind hK h
  unfold InsuranceModule.handleDepositK at h
  svm_symexec h using [InsuranceModule.requireNonDup, checkInsPool]
  replace h := peel_optLoad h
  svm_symexec h using [depositNav, requireMarketId]
  obtain ⟨minted, newTotSh, s2, hst2, hcp2, hsl2, hF2, hMRes, h⟩ :=
    peel_mint (hstack.room_after (need := 8) (hSp.mono (by omega))) h
  svm_symexec h
  obtain ⟨sm, hsm, hcpm, -, hRec, h⟩ := depB_receipt h
  have hSpm : StackRoom sm 657 := by
    rw [StackRoom, hsm]
    unfold StackStep at hstack hst2
    omega
  refine ⟨n, pool, receipt, owner, dex, mkt, srcTok, mint, vaultPda, tokProg, percProg, ix, progId, hparse,
    UInt64.le_iff_toNat_le.mp hreq.1, UInt64.le_iff_toNat_le.mp hreq.2, hcursor, hcursor_1, hcursor_2, hcursor_3,
    hcursor_4, hcursor_5, hcursor_6, hcursor_7, hcursor_8, hreq_3, hreq_8, hreq_10, hreq_12, hreq_14, hreq_16,
    hreq_18, fun hL hCore => ?_⟩
  have vR : SpanValid (AccountView.dataPtr receipt) InsRecOff.size := inAccMem_sub hL.recMem (by decide)
  have vP : SpanValid (AccountView.dataPtr pool) InsPoolOff.size := inAccMem_sub hL.poolMem (by decide)
  obtain ⟨hF3, hRsh, hRmin⟩ := hRec vR
  have hMeta := mulDiv64_preservesMeta _ _ _ _ _ _ hmulDiv
  have f1 : memEqOutside s₁.mem s.mem (fun x => x.toNat < STACK_MEM_HI.toNat) := by
    svm_frame_close
  have f2 := memEqOutside_trans hF2 f1
  have hMS : MemStackOr s sm (fun x => inSpan (AccountView.dataPtr receipt) InsRecOff.size x ∨
      inSpan (pool.dataPtr + InsPoolOff.totalShares) 8 x) := by
    svm_frame_close
  svm_symexec h using [depB_clock, peel_accs7_alloc]
  obtain ⟨⟨⟩, sCpi, hCpi, hLog⟩ := (bind_ok_iff ..).mp h
  obtain ⟨-, hs'⟩ := SvmStep.ok.inj hLog
  have r64 (p : Ptr) : s'.readU64 p = sCpi.readU64 p := by
    rw [← hs']
    rfl
  have f8 : memEqOutside sm₈.mem sm₇.mem (fun x => x.toNat < STACK_MEM_HI.toNat) :=
    fun x hx => hstackAlloc_4 x (Nat.le_of_not_lt hx)
  have hMS8 : MemStackOr s sm₈ (fun x => inSpan (AccountView.dataPtr receipt) InsRecOff.size x ∨
      inSpan (pool.dataPtr + InsPoolOff.totalShares) 8 x) := by
    svm_frame_close
  obtain ⟨hL', e1, e2, e3, e4, e5, e6, e7⟩ := depB_pres hL hMS8
  have hSz : StackRoom sm₈ 561 := by
    unfold StackStep at hstack
    unfold StackRoom at hSpm ⊢
    omega
  have ecp : sm₇.cpiHandler = s.cpiHandler := by
    subst_vars
    exact hgetClockSlot.trans (hcpm.trans (hcp2.trans hMeta.2.2.2.2.2.2.2))
  rw [poolDepositOp_zero] at hCpi
  obtain ⟨hNW2, hI, hFr, hSt, hP, hR, hRany⟩ := cpiDepositInsurance_ok hSz.1 hSz.2 hstackAlloc_5 hstackAlloc_6
    hstackAlloc_7 hstackAlloc_8 hstackAlloc_9 hstackAlloc_10 hstackAlloc_11 (e3 ▸ hreq_5)
    (e2.trans (hreq_16.trans e1.symm)) (e4 ▸ hreq_17) hL' (by
      rw [e1, hstackAlloc_2, ecp]
      exact hCore) hCpi
  have rd : ∀ off : UInt64, off.toNat + 8 ≤ InsRecOff.size.toNat →
      sm₈.readU64 (AccountView.dataPtr receipt + off) = sm₇.readU64 (AccountView.dataPtr receipt + off) :=
    fun off ho => stack_frame_readU64 (inAccMem_sub vR ho) f8
  have hI' : (s'.readU64 (AccountView.dataPtr mkt + MktOff.insurance)).toNat =
      (s.readU64 (AccountView.dataPtr mkt + MktOff.insurance)).toNat + (s.readU64 (ix.ptr + 1)).toNat := by
    rw [r64, ← e5, ← u64_add_toNat_noWrap hNW2]
    exact congrArg UInt64.toNat hI
  have d := hL.poolRecDisj
  have hS0 : sm₇.readU64 (pool.dataPtr + InsPoolOff.totalShares) = newTotSh := by
    svm_frame_close
  have hS' : (s'.readU64 (pool.dataPtr + InsPoolOff.totalShares)).toNat = newTotSh.toNat := by
    rw [r64, hP, stack_frame_readU64 (inAccMem_sub vP (by decide)) f8, hS0]
  have hR' := (r64 _).trans (hR.trans ((rd _ (by decide)).trans
    (show sm₇.readU64 (AccountView.dataPtr receipt + InsRecOff.shares) = _ by svm_frame_close)))
  have hStart := (r64 _).trans ((hRany InsRecOff.startSlot (by decide)).trans ((rd _ (by decide)).trans
    (show sm₇.readU64 (AccountView.dataPtr receipt + InsRecOff.startSlot) = _ by svm_frame_close)))
  have hMin := (r64 _).trans ((hRany InsRecOff.minShares (by decide)).trans ((rd _ (by decide)).trans
    (show sm₇.readU64 (AccountView.dataPtr receipt + InsRecOff.minShares) = _ by svm_frame_close)))
  have g1 := stack_frame_readU32 (inAccMem_sub vR (off := InsRecOff.magic) (by decide)) f2
  have g2 := stack_frame_readU64 (inAccMem_sub vR (off := InsRecOff.shares) (by decide)) f2
  have g3 := stack_frame_readU64 (inAccMem_sub vR (off := InsRecOff.minShares) (by decide)) f2
  rw [g1, g2] at hRsh
  rw [g1, g3] at hRmin
  have hNav := u64_add_toNat_noWrap hadd
  rw [stack_frame_readU64 (inAccMem_sub vP (by decide)) f1, hNav] at hMRes
  have hF' := congrArg UInt64.toNat ((r64 _).trans (hFr.trans e6))
  have hSt' : s'.readU8 (AccountView.dataPtr mkt + MktOff.status) =
      s.readU8 (AccountView.dataPtr mkt + MktOff.status) := by
    rw [← hs']
    exact hSt.trans e7
  refine ⟨minted, newTotSh, UInt64.lt_iff_toNat_lt.mp hreq_11, hI', hF', by rw [hSt'], hS', ?_,
    by rw [hStart, hF3.slotEq, hsl2, hMeta.1], ?_, ?_⟩
  · rw [hR', u64_add_toNat_noWrap hadd_1, hRsh]
    split <;> rfl
  · rw [hMin, minShares_deposit_nat _ _ _, u64_add_toNat_noWrap hadd_1, hRsh, hRmin]
    by_cases hM0 : s.readU32 (AccountView.dataPtr receipt + InsRecOff.magic) = 0
    · simp [hM0]
    · simp [hM0]
  · have hD : DEAD_INS_SHARES.toNat = 1_000 := rfl
    rcases hMRes with ⟨hS0, hGtD, hMEq, hNTEq, hDead⟩ | ⟨hSPos, hNavPos, hMPos, hMEq, hNTEq⟩
    · refine Or.inl ⟨hS0, hGtD, hMEq, hS'.trans hNTEq, hS' ▸ hDead, ?_⟩
      rw [hS']
      omega
    · have ⟨hComb, hCash⟩ := deposit_at_combined_nav_preserves_both _ _ _ (s.readU64 (ix.ptr + 1)).toNat hNavPos hSPos
      refine Or.inr ⟨hSPos, hNavPos, hMPos, hMEq, hS'.trans hNTEq, fun mfb => ?_, ?_, ?_⟩
      all_goals simp only [hI', hF', hS', hNTEq, hMEq]
      · rw [hSt']
        exact InsPoolStep.deposit _ _ _ _ _ hNavPos
      · simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hComb
      · exact hCash

/-- Every successful deposit (fresh receipt or top-up) stamps `startSlot` with the LATEST clock slot and
keeps `minShares` at the smallest size held: the first deposit sets it to the new balance, later ones keep
`min oldMin newBalance` (so `minShares ≤ shares`). -/
theorem compiled_deposit_minShares_and_latest_startSlot {input : Ptr} {s s' : SvmState}
    (hSpLo : 672 < s.stackSp.toNat) (hSpHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hK : peekPoolKind input s = .ok 0 s) (h : InsuranceModule.handleDeposit input s = .ok () s') :
    ∃ (n : UInt64) (pool receipt owner dex mkt srcTok mint vaultPda tokProg percProg : AccountView)
      (ix : LeanSVM.ByteSlice) (progId : Ptr),
      parseIxOnly input s = .ok (n, pool, ix, progId) s ∧
      AccountView.nextCursor pool s = .ok receipt s ∧ AccountView.nextCursor receipt s = .ok owner s ∧
      AccountView.nextCursor owner s = .ok dex s ∧ AccountView.nextCursor dex s = .ok mkt s ∧
      AccountView.nextCursor mkt s = .ok srcTok s ∧ AccountView.nextCursor srcTok s = .ok mint s ∧
      AccountView.nextCursor mint s = .ok vaultPda s ∧ AccountView.nextCursor vaultPda s = .ok tokProg s ∧
      AccountView.nextCursor tokProg s = .ok percProg s ∧
      (InsDepositLayoutOk s pool receipt owner dex mkt srcTok mint vaultPda tokProg percProg →
      CoreInsDepositCpiContract (accKey s percProg) s.cpiHandler → ∃ minted : UInt64,
        let prior := if s.readU32 (AccountView.dataPtr receipt + InsRecOff.magic) = 0 then 0
          else (s.readU64 (AccountView.dataPtr receipt + InsRecOff.shares)).toNat
        let oldMin := (s.readU64 (AccountView.dataPtr receipt + InsRecOff.minShares)).toNat
        let newBal := prior + minted.toNat
        s'.readU64 (AccountView.dataPtr receipt + InsRecOff.startSlot) = s.slot ∧
        (s'.readU64 (AccountView.dataPtr receipt + InsRecOff.shares)).toNat = newBal ∧
        (s'.readU64 (AccountView.dataPtr receipt + InsRecOff.minShares)).toNat =
          (if prior = 0 then newBal else min oldMin newBal) ∧
        (s'.readU64 (AccountView.dataPtr receipt + InsRecOff.minShares)).toNat ≤ newBal) := by
  obtain ⟨n, pool, receipt, owner, dex, mkt, srcTok, mint, vaultPda, tokProg, percProg, ix, progId,
    hP, _, _, hC1, hC2, hC3, hC4, hC5, hC6, hC7, hC8, hC9, _, _, _, _, _, _, _, hRef⟩ :=
    compiled_insDeposit_refines_insPoolStep hSpLo hSpHi hK h
  refine ⟨n, pool, receipt, owner, dex, mkt, srcTok, mint, vaultPda, tokProg, percProg, ix, progId, hP,
    hC1, hC2, hC3, hC4, hC5, hC6, hC7, hC8, hC9, fun hLay hCore => ?_⟩
  obtain ⟨minted, _, _, _, _, _, _, hRec, hStart, hMin, _⟩ := hRef hLay hCore
  refine ⟨minted, hStart, hRec, hMin, ?_⟩
  rw [hMin]
  generalize (if s.readU32 (AccountView.dataPtr receipt + InsRecOff.magic) = 0 then 0
    else (s.readU64 (AccountView.dataPtr receipt + InsRecOff.shares)).toNat) = p
  split <;> omega

theorem poolCashOff_cases (k : UInt8) : poolCashOff k = MktOff.insurance ∨ poolCashOff k = MktOff.buffer := by
  by_cases h : k = 0 <;> simp [poolCashOff, h]

theorem poolCashOff_fit (k : UInt8) : (poolCashOff k).toNat + 8 ≤ MktOff.size.toNat := by
  rcases poolCashOff_cases k with h | h <;> rw [h] <;> decide

private theorem wdC_clock {β : Type} {f : UInt64 → SolanaM β} {r : β} {s t : SvmState}
    (room : 41 ≤ s.stackSp.toNat) (run : (InsuranceModule.getClockSlot >>= f) s = .ok r t) :
    ∃ u, SymExec.SymFrame (fun _ => False) s u ∧ StackStep s u 40 ∧ u.cpiHandler = s.cpiHandler ∧
      f s.slot u = .ok r t := by
  obtain ⟨v, u, hc, hn⟩ := (bind_ok_iff ..).mp run
  have hc' := ins_getClockSlot_eq v s u hc
  obtain ⟨w, hw, hF, hS, -⟩ := AgaveAuto.step_getClockSlot (f := pure) room (by rwa [bind_pure])
  obtain ⟨rfl, rfl⟩ := SvmStep.ok.inj (hc'.symm.trans hw)
  exact ⟨_, hF, hS, SvmMetaPres.getClockSlot.cpiHandler hc', hn⟩

private theorem wdC_exitCap {β : Type} {rData : Ptr} {delay burn : UInt64} {f : UInt64 → SolanaM β} {r : β}
    {s t : SvmState} (room : StackRoom s 49) (run : (exitCapLimit rData delay burn >>= f) s = .ok r t) :
    ∃ c u, SymExec.SymFrame (fun _ => False) s u ∧ StackStep s u 48 ∧ u.cpiHandler = s.cpiHandler ∧
      (delay = 0 → c = 0xFFFFFFFFFFFFFFFF) ∧ (inAccMem rData InsRecOff.size.toNat → 0 < delay.toNat →
        0 < (s.readU64 (rData + InsRecOff.pendingWithdrawShares)).toNat ∧
        burn.toNat ≤ (s.readU64 (rData + InsRecOff.pendingWithdrawShares)).toNat ∧
        (s.readU64 (rData + InsRecOff.withdrawUnlockSlot)).toNat ≤ s.slot.toNat ∧
        c.toNat = MathSpecs.floorMulDiv burn.toNat (s.readU64 (rData + InsRecOff.exitCapPayout)).toNat
          (s.readU64 (rData + InsRecOff.pendingWithdrawShares)).toNat) ∧ f c u = .ok r t := by
  obtain ⟨c, u, hc, hn⟩ := (bind_ok_iff ..).mp run
  refine ⟨c, u, ?_⟩
  unfold exitCapLimit at hc
  by_cases hD : delay > 0
  · simp only [hD, ↓reduceIte] at hc
    svm_symexec hc using [wdC_clock]
    subst hret
    refine ⟨hframe, hstack, (mulDiv64_preservesMeta _ _ _ _ _ _ hmulDiv).2.2.2.2.2.2.2.trans hgetClockSlot,
      fun h0 => absurd (h0 ▸ hD) (by decide), fun hM _ => ?_, hn⟩
    have hv : SpanValid rData InsRecOff.size := hM
    have e : s₁.readU64 (rData + InsRecOff.exitCapPayout) = s.readU64 (rData + InsRecOff.exitCapPayout) := by
      svm_frame_close
    rw [e] at hmulDiv_2
    exact ⟨hmulDiv_1, UInt64.le_iff_toNat_le.mp hreq_1, UInt64.le_iff_toNat_le.mp hreq_2, hmulDiv_2⟩
  · simp only [hD, ↓reduceIte] at hc
    obtain ⟨rfl, rfl⟩ := (do_pure_ok_iff ..).mp hc
    refine ⟨SymExec.SymFrame.refl _ _, StackStep.refl _ _, rfl, fun _ => rfl, fun _ hGt => ?_, hn⟩
    exact absurd ((UInt64.lt_iff_toNat_lt (a := 0)).mpr hGt) hD

private theorem wdC_commit {β : Type} {rData : Ptr} {delay burn cap : UInt64} {f : Unit → SolanaM β} {r : β}
    {s t : SvmState} (run : (commitExitQueue rData delay burn cap >>= f) s = .ok r t) :
    ∃ u, SymExec.SymFrame (SymExec.WSpan (rData + InsRecOff.pendingWithdrawShares) 40) s u ∧
      StackStep s u 0 ∧ u.cpiHandler = s.cpiHandler ∧
      (SpanValid rData InsRecOff.size → 0 < delay.toNat →
        u.readU64 (rData + InsRecOff.pendingWithdrawShares) =
          s.readU64 (rData + InsRecOff.pendingWithdrawShares) - burn ∧
        (s.readU64 (rData + InsRecOff.pendingWithdrawShares) - burn = 0 →
          u.readU64 (rData + InsRecOff.withdrawRequestSlot) = 0 ∧
          u.readU64 (rData + InsRecOff.withdrawUnlockSlot) = 0 ∧ u.readU64 (rData + InsRecOff.exitCapPayout) = 0) ∧
        (s.readU64 (rData + InsRecOff.pendingWithdrawShares) - burn ≠ 0 →
          u.readU64 (rData + InsRecOff.withdrawRequestSlot) = s.readU64 (rData + InsRecOff.withdrawRequestSlot) ∧
          u.readU64 (rData + InsRecOff.withdrawUnlockSlot) = s.readU64 (rData + InsRecOff.withdrawUnlockSlot) ∧
          u.readU64 (rData + InsRecOff.exitCapPayout) = s.readU64 (rData + InsRecOff.exitCapPayout) - cap)) ∧
      f () u = .ok r t := by
  obtain ⟨⟨⟩, u, hc, hn⟩ := (bind_ok_iff ..).mp run
  refine ⟨u, ?_, ?_, ?_, fun hv hD => ?_, hn⟩
  rotate_left 3
  · unfold commitExitQueue at hc
    have hD' : delay > 0 := UInt64.lt_iff_toNat_lt.mpr hD
    simp only [hD', ↓reduceIte] at hc
    svm_symexec +split hc
    · exact ⟨by svm_frame_close, fun _ => ⟨by svm_frame_close, by svm_frame_close, by svm_frame_close⟩,
        fun h => absurd hc_1 h⟩
    · refine ⟨by svm_frame_close, fun h => absurd h hc_1, fun _ => ⟨by svm_frame_close, by svm_frame_close, ?_⟩⟩
      have e : s₁.readU64 (rData + InsRecOff.exitCapPayout) = s.readU64 (rData + InsRecOff.exitCapPayout) := by
        svm_frame_close
      rw [hs₂, SvmState.readU64_writeU64_same, e]
  all_goals
    unfold commitExitQueue at hc
    svm_symexec +split hc
  all_goals first
    | exact hstack
    | svm_frame_close
    | subst_vars
      first
      | rfl
      | exact StackStep.refl _ _

private theorem wdC_opt {β : Type} {c : Bool} {p m off : Ptr} {f : UInt64 → SolanaM β} {r : β} {s s' : SvmState}
    (h : (if c = true then requireMarketId p m >>= fun _ => loadU64 m off >>= f else pure 0 >>= f) s = .ok r s') :
    (c = true → s.readU64 (p + InsPoolOff.marketId) = s.readU64 (m + MktOff.marketId)) ∧
      f (if c = true then s.readU64 (m + off) else 0) s = .ok r s' := by
  cases c
  · exact ⟨nofun, by simpa using h⟩
  · simp only [↓reduceIte] at h ⊢
    obtain ⟨⟨⟩, t, hm, h2⟩ := (bind_ok_iff ..).mp h
    obtain ⟨rfl, hId⟩ := requireMarketId_ok hm
    exact ⟨fun _ => hId, SvmPeel.bind_loadU64_ok h2⟩

private theorem wdC_cd {s s' : SvmState} {rData : Ptr} {cd : UInt64} {f : SolanaM Unit}
    (room : 41 ≤ s.stackSp.toNat)
    (h : (do
      if cd > 0 then
        let curSlot ← InsuranceModule.getClockSlot
        let depSlot ← loadU64 rData InsRecOff.lastDepositSlot
        let unlockSlot ← checkedAdd64 depSlot cd
        SolanaM.require (curSlot >= unlockSlot) IErr.cooldownActive
      f) s = .ok () s') :
    ∃ u, SymExec.SymFrame (fun _ => False) s u ∧ StackStep s u 40 ∧ u.cpiHandler = s.cpiHandler ∧
      (0 < cd.toNat → (u.readU64 (rData + InsRecOff.lastDepositSlot)).toNat + cd.toNat ≤ s.slot.toNat) ∧
      f u = .ok () s' := by
  by_cases hc : cd > 0
  · simp only [hc, ↓reduceIte] at h
    svm_symexec h using [wdC_clock]
    refine ⟨s₁, hframe, hstack, hgetClockSlot, fun _ => ?_, h⟩
    have := UInt64.le_iff_toNat_le.mp hreq
    rwa [u64_add_toNat_noWrap hadd] at this
  · simp only [hc, ↓reduceIte] at h
    exact ⟨s, SymExec.SymFrame.refl _ _, StackStep.refl _ _, rfl,
      fun hp => absurd ((UInt64.lt_iff_toNat_lt (a := 0)).mpr hp) hc, h⟩

private theorem wdC_sd {s : SvmState} {a q w : UInt64} (h : accSlotDisjointFrom s a q w.toNat) :
    SpanValid a 88 ∧ spansDisjoint a 88 q w := by
  obtain ⟨h1, -, h3, h4⟩ := h
  refine ⟨⟨h1, ?_⟩, ?_⟩ <;> simp only [spansDisjoint, UInt64.reduceToNat] <;> omega

private theorem wdC_fin {I F S b p I' F' S' r r' : Nat} {res res' : Bool} {W : Prop} (hS : 0 < S)
    (hp : p ≤ b * I / S) (hI : I' = I - p) (hF : F' = F) (hS' : S' = S - b) (hr : res' = res) (hR : r' = r - b)
    (hW : W) : I' = I - p ∧ F' = F ∧ S' = S - b ∧ res' = res ∧ r' = r - b ∧ W ∧
      (b < S → (∀ m : Nat, InsPoolStep m (I, F, S, res) (I', F', S', res')) ∧
        I * S' ≤ I' * S ∧ (I + F) * S' ≤ (I' + F') * S) := by
  refine ⟨hI, hF, hS', hr, hR, hW, fun hb => ?_⟩
  subst I' F' S' res'
  obtain ⟨-, h1, h2⟩ := withdraw_capped_preserves_both I F S b p hS (Nat.le_of_lt hb) hp
  exact ⟨fun m => .withdraw _ _ _ _ _ _ hb hp, h1, h2⟩

private theorem wdC_rd {s t : SvmState} (h : t.mem = s.mem) (p : Ptr) :
    t.readU64 p = s.readU64 p ∧ t.readU8 p = s.readU8 p := by
  simp only [SvmState.readU64, SvmState.readU32, SvmState.readU8, h, and_self]

private theorem wdC_min {a b c : UInt64} (h : (if a ≤ b then a else b) = c) :
    c.toNat ≤ a.toNat ∧ c.toNat ≤ b.toNat ∧ (b = 0xFFFFFFFFFFFFFFFF → c = a) := by
  subst h
  split
  · rename_i hab
    exact ⟨Nat.le_refl _, UInt64.le_iff_toNat_le.mp hab, fun _ => rfl⟩
  · rename_i hab
    refine ⟨Nat.le_of_lt (UInt64.lt_iff_toNat_lt.mp (UInt64.not_le.mp hab)), Nat.le_refl _, fun hb => (hab ?_).elim⟩
    rw [hb, UInt64.le_iff_toNat_le]
    exact Nat.le_of_lt_succ a.toNat_lt

private theorem wdC_xfer {s t : SvmState}
    {pool receipt owner dex mkt destTok mint vaultPda tokProg percProg : AccountView}
    (hL : InsWithdrawLayoutOk s pool receipt owner dex mkt destTok mint vaultPda tokProg percProg)
    (hF : MemStackOr s t (fun x => inSpan (AccountView.dataPtr receipt) InsRecOff.size x ∨
      inSpan (AccountView.dataPtr pool + InsPoolOff.totalShares) 8 x)) :
    InsWithdrawLayoutOk t pool receipt owner dex mkt destTok mint vaultPda tokProg percProg ∧
      accKey t percProg = accKey s percProg ∧ WireAuto.CpiBufAuto.HdrEq s t mkt ∧
      AccMemUnchanged s t (AccountView.dataPtr mkt) MktOff.size := by
  have hvPP : SpanValid pool (88 + InsPoolOff.size) := hL.poolMem
  have hvP : SpanValid (AccountView.dataPtr pool) InsPoolOff.size := inAccMem_sub hL.poolMem (by decide)
  have hvR : SpanValid (AccountView.dataPtr receipt) InsRecOff.size := inAccMem_sub hL.recMem (by decide)
  have hvM : SpanValid (AccountView.dataPtr mkt) MktOff.size := inAccMem_sub hL.mktMem (by decide)
  have hD3 := hL.recMktDisj
  have hD4 := hL.poolMktDisj
  have hU : AccMemUnchanged s t (AccountView.dataPtr mkt) MktOff.size := by svm_frame_close
  have hH : ∀ a ∈ [dex, mkt, pool, destTok, mint, vaultPda, tokProg], WireAuto.CpiBufAuto.HdrEq s t a := by
    intro a ha
    obtain ⟨hv, hd⟩ := wdC_sd (w := InsRecOff.size) (hL.cpiDisjRec a ha)
    by_cases hp : a = pool
    · subst hp
      svm_frame_close
    · have := (wdC_sd (w := 8) (hL.cpiDisjPool a (by simp_all))).2
      svm_frame_close
  have hvPc : SpanValid percProg 88 := hL.percMem
  have hD1 := hL.percRecDisj
  have hD2 := hL.percPoolDisj
  have hKc : accKey t percProg = accKey s percProg := by svm_frame_close
  refine ⟨{ hL with
      dexMktKeyNe := (hH dex (by simp)).key ▸ (hH mkt (by simp)).key ▸ hL.dexMktKeyNe
      mktDlNW := (hH mkt (by simp)).dataLen ▸ hL.mktDlNW
      poolNotCoreOwned := fun e => hL.poolNotCoreOwned ((hH pool (by simp)).owner.symm.trans (e.trans hKc))
      cpiDisjPool := fun a ha => ?_
      cpiDisjRec := fun a ha => ?_ }, hKc, hH mkt (by simp), hU⟩
  · have hs := (List.Sublist.refl _).cons pool |>.cons_cons mkt |>.cons_cons dex |>.subset ha
    simpa only [accSlotDisjointFrom, (hH a hs).dataLen] using hL.cpiDisjPool a ha
  · simpa only [accSlotDisjointFrom, (hH a ha).dataLen] using hL.cpiDisjRec a ha

private theorem wdC_cpi {s t u : SvmState} {k : UInt8}
    {pool receipt owner dex mkt destTok mint vaultPda tokProg percProg : AccountView} {accs7 payout : UInt64}
    (hL : InsWithdrawLayoutOk s pool receipt owner dex mkt destTok mint vaultPda tokProg percProg)
    (hF : MemStackOr s t (fun x => inSpan (AccountView.dataPtr receipt) InsRecOff.size x ∨
      inSpan (AccountView.dataPtr pool + InsPoolOff.totalShares) 8 x))
    (hSp : 736 < t.stackSp.toNat) (hSp' : t.stackSp.toNat ≤ STACK_MEM_HI.toNat) (hCp : t.cpiHandler = s.cpiHandler)
    (hA : t.readU64 (accs7 + 0) = dex ∧ t.readU64 (accs7 + 8) = mkt ∧ t.readU64 (accs7 + 16) = pool ∧
      t.readU64 (accs7 + 24) = destTok ∧ t.readU64 (accs7 + 32) = mint ∧ t.readU64 (accs7 + 40) = vaultPda ∧
      t.readU64 (accs7 + 48) = tokProg)
    (hW : t.readU8 (mkt + ABI.accIsWritableOffset) ≠ 0) (hMktOwn : accOwner s mkt = accKey s percProg)
    (hMktLen : MktOff.size.toNat ≤ (s.readU64 (mkt + ABI.accDataLenOffset)).toNat)
    (hCore : CoreWithdrawCpiContract (accKey s percProg) s.cpiHandler (poolWithdrawOp k) (poolCashOff k))
    (h : cpiWithdrawInsurance percProg accs7 payout (AccountView.keyPtr mkt)
      (AccountView.dataPtr pool + InsPoolOff.cooldownSlots) (AccountView.dataPtr pool + InsPoolOff.withdrawDelaySlots)
      (t.readU8 (AccountView.dataPtr pool + InsPoolOff.bump)) (poolWithdrawOp k) (poolTag k) t = .ok () u) :
    payout.toNat ≤ (s.readU64 (AccountView.dataPtr mkt + poolCashOff k)).toNat ∧
    u.readU64 (AccountView.dataPtr mkt + poolCashOff k) = s.readU64 (AccountView.dataPtr mkt + poolCashOff k) - payout ∧
    u.readU64 (AccountView.dataPtr mkt + MktOff.insFronted) = s.readU64 (AccountView.dataPtr mkt + MktOff.insFronted) ∧
    u.readU8 (AccountView.dataPtr mkt + MktOff.status) = s.readU8 (AccountView.dataPtr mkt + MktOff.status) ∧
    u.readU64 (AccountView.dataPtr pool + InsPoolOff.totalShares) =
      t.readU64 (AccountView.dataPtr pool + InsPoolOff.totalShares) ∧
    u.readU64 (AccountView.dataPtr receipt + InsRecOff.shares) =
      t.readU64 (AccountView.dataPtr receipt + InsRecOff.shares) ∧
    (∀ off : UInt64, off.toNat + 8 ≤ InsRecOff.size.toNat →
      u.readU64 (AccountView.dataPtr receipt + off) = t.readU64 (AccountView.dataPtr receipt + off)) ∧
    ∃ (sCpi : SvmState) (inv : CpiInvocation),
      isProgInv (accKey s percProg) sCpi.mem inv ∧ inv.dataLen = 9 ∧ sCpi.mem inv.dataPtr = poolWithdrawOp k ∧
      memReadU64 sCpi.mem (inv.dataPtr + 1) = payout ∧ inv.seedsLen = 1 ∧
      decodeSignerSeedGroup sCpi.mem (memReadU64 sCpi.mem inv.seedsPtr) (memReadU64 sCpi.mem (inv.seedsPtr + 8)).toNat =
        some (u64ToLeBytes (poolTag k) ++ pubkeyToBytes (accKey s mkt) ++
          u64ToLeBytes (s.readU64 (AccountView.dataPtr pool + InsPoolOff.cooldownSlots)) ++
          (if s.readU64 (AccountView.dataPtr pool + InsPoolOff.withdrawDelaySlots) = 0 then []
           else u64ToLeBytes (s.readU64 (AccountView.dataPtr pool + InsPoolOff.withdrawDelaySlots))) ++
          [s.readU8 (AccountView.dataPtr pool + InsPoolOff.bump)]) := by
  have hvP : SpanValid (AccountView.dataPtr pool) InsPoolOff.size := inAccMem_sub hL.poolMem (by decide)
  have hvR : SpanValid (AccountView.dataPtr receipt) InsRecOff.size := inAccMem_sub hL.recMem (by decide)
  have hvM : SpanValid (AccountView.dataPtr mkt) MktOff.size := inAccMem_sub hL.mktMem (by decide)
  have hD5 := hL.poolRecDisj
  have hE : t.readU64 (AccountView.dataPtr pool + InsPoolOff.cooldownSlots) =
        s.readU64 (AccountView.dataPtr pool + InsPoolOff.cooldownSlots) ∧
      t.readU64 (AccountView.dataPtr pool + InsPoolOff.withdrawDelaySlots) =
        s.readU64 (AccountView.dataPtr pool + InsPoolOff.withdrawDelaySlots) ∧
      t.readU8 (AccountView.dataPtr pool + InsPoolOff.bump) =
        s.readU8 (AccountView.dataPtr pool + InsPoolOff.bump) := by
    refine ⟨?_, ?_, ?_⟩ <;> svm_frame_close
  obtain ⟨e4, e5, e6⟩ := hE
  obtain ⟨hL', hKc, hHm, hU⟩ := wdC_xfer hL hF
  obtain ⟨hLe, hI, hFr, hSt, hPo, hRe, hRany, sCpi, inv, hW1, hW2, hW3, hW4, hW5, hW6⟩ :=
    cpiWithdrawInsurance_ok (poolCashOff_cases k) hSp hSp' hA.1 hA.2.1 hA.2.2.1 hA.2.2.2.1 hA.2.2.2.2.1
      hA.2.2.2.2.2.1 hA.2.2.2.2.2.2 hW
      (hHm.owner.trans (hMktOwn.trans hKc.symm)) (by rwa [hHm.dataLen]) (inAccMem_sub hvP (by decide))
      (inAccMem_sub hvP (by decide)) hL' (by rwa [hKc, hCp]) h
  rw [hKc] at hW1
  rw [hHm.key, e4, e5, e6] at hW6
  rw [← hU.readU64 hvM (poolCashOff_fit k)] at hLe hI
  rw [← hU.readU64 hvM (by decide)] at hFr
  rw [← hU.readU8 hvM (by decide)] at hSt
  exact ⟨hLe, hI, hFr, hSt, hPo, hRe, hRany, sCpi, inv, hW1, hW2, hW3, hW4, hW5, hW6⟩

/-- Kind-generic withdraw refinement: cash bucket `poolCashOff k`, Core opcode `poolWithdrawOp k`,
PDA tag `poolTag k`. -/
theorem compiled_insWithdraw_refines_gen {input : Ptr} {k : UInt8} {s s' : SvmState}
    (hSpLo : 888 < s.stackSp.toNat) (hSpHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hK : peekPoolKind input s = .ok k s) (h : InsuranceModule.handleWithdraw input s = .ok () s') :
    ∃ (n : UInt64) (pool receipt owner dex mkt destTok mint vaultPda tokProg percProg : AccountView)
      (ix : LeanSVM.ByteSlice) (progId : Ptr),
      parseIxOnly input s = .ok (n, pool, ix, progId) s ∧ 10 ≤ n.toNat ∧ 9 ≤ ix.len.toNat ∧
      AccountView.nextCursor pool s = .ok receipt s ∧ AccountView.nextCursor receipt s = .ok owner s ∧
      AccountView.nextCursor owner s = .ok dex s ∧ AccountView.nextCursor dex s = .ok mkt s ∧
      AccountView.nextCursor mkt s = .ok destTok s ∧ AccountView.nextCursor destTok s = .ok mint s ∧
      AccountView.nextCursor mint s = .ok vaultPda s ∧ AccountView.nextCursor vaultPda s = .ok tokProg s ∧
      AccountView.nextCursor tokProg s = .ok percProg s ∧ s.readU8 (owner + ABI.accIsSignerOffset) ≠ 0 ∧
      accOwner s pool = readPubkey s progId ∧ s.readU32 (AccountView.dataPtr pool + InsPoolOff.magic) = MAGIC_INS_POOL ∧
      accKey s percProg = readPubkey s (AccountView.dataPtr pool + InsPoolOff.percolatorProg) ∧
      accKey s mkt = readPubkey s (AccountView.dataPtr pool + InsPoolOff.market) ∧
      accOwner s receipt = readPubkey s progId ∧
      s.readU32 (AccountView.dataPtr receipt + InsRecOff.magic) = MAGIC_INS_RECPT ∧
      readPubkey s (AccountView.dataPtr receipt + InsRecOff.pool) = accKey s pool ∧
      readPubkey s (AccountView.dataPtr receipt + InsRecOff.owner) = accKey s owner ∧
      (accOwner s mkt = accKey s percProg → MktOff.size.toNat ≤ (s.readU64 (mkt + ABI.accDataLenOffset)).toNat →
       s.readU32 (AccountView.dataPtr mkt + MktOff.magic) = MAGIC_MARKET →
       InsWithdrawLayoutOk s pool receipt owner dex mkt destTok mint vaultPda tokProg percProg →
       CoreWithdrawCpiContract (accKey s percProg) s.cpiHandler (poolWithdrawOp k) (poolCashOff k) → ∃ payout : UInt64,
       let burn := (s.readU64 (ix.ptr + 1)).toNat
       let rSh  := (s.readU64 (AccountView.dataPtr receipt + InsRecOff.shares)).toNat
       let cd   := (s.readU64 (AccountView.dataPtr pool + InsPoolOff.cooldownSlots)).toNat
       let dly  := (s.readU64 (AccountView.dataPtr pool + InsPoolOff.withdrawDelaySlots)).toNat
       let xCap := (s.readU64 (AccountView.dataPtr receipt + InsRecOff.exitCapPayout)).toNat
       let pend := (s.readU64 (AccountView.dataPtr receipt + InsRecOff.pendingWithdrawShares)).toNat
       let I    := (s.readU64 (AccountView.dataPtr mkt + poolCashOff k)).toNat
       let F    := (s.readU64 (AccountView.dataPtr mkt + MktOff.insFronted)).toNat
       let S    := (s.readU64 (AccountView.dataPtr pool + InsPoolOff.totalShares)).toNat
       let res  := decide (s.readU8 (AccountView.dataPtr mkt + MktOff.status) = STATUS_RESOLVED)
       let I'   := (s'.readU64 (AccountView.dataPtr mkt + poolCashOff k)).toNat
       let F'   := (s'.readU64 (AccountView.dataPtr mkt + MktOff.insFronted)).toNat
       let S'   := (s'.readU64 (AccountView.dataPtr pool + InsPoolOff.totalShares)).toNat
       let res' := decide (s'.readU8 (AccountView.dataPtr mkt + MktOff.status) = STATUS_RESOLVED)
       0 < burn ∧ burn ≤ rSh ∧ rSh ≤ S ∧ 0 < S ∧
       (0 < cd → (s.readU64 (AccountView.dataPtr receipt + InsRecOff.lastDepositSlot)).toNat + cd ≤ s.slot.toNat) ∧
       (payout.toNat ≤ mulDivNat burn I S ∧ (dly = 0 → payout.toNat = mulDivNat burn I S) ∧
        (0 < dly → payout.toNat ≤ mulDivNat burn xCap pend)) ∧ payout.toNat ≤ I ∧
       I' = I - payout.toNat ∧ F' = F ∧ S' = S - burn ∧ res' = res ∧
       (s'.readU64 (AccountView.dataPtr receipt + InsRecOff.shares)).toNat = rSh - burn ∧ (0 < payout.toNat →
         ∃ (sCpi : SvmState) (inv : CpiInvocation),
           isProgInv (accKey s percProg) sCpi.mem inv ∧ inv.dataLen = 9 ∧ sCpi.mem inv.dataPtr = poolWithdrawOp k ∧
           memReadU64 sCpi.mem (inv.dataPtr + 1) = payout ∧ inv.seedsLen = 1 ∧
           decodeSignerSeedGroup sCpi.mem (memReadU64 sCpi.mem inv.seedsPtr)
             (memReadU64 sCpi.mem (inv.seedsPtr + 8)).toNat =
             some (u64ToLeBytes (poolTag k) ++ pubkeyToBytes (accKey s mkt) ++
               u64ToLeBytes (s.readU64 (AccountView.dataPtr pool + InsPoolOff.cooldownSlots)) ++
               (if s.readU64 (AccountView.dataPtr pool + InsPoolOff.withdrawDelaySlots) = 0 then []
                else u64ToLeBytes (s.readU64 (AccountView.dataPtr pool + InsPoolOff.withdrawDelaySlots))) ++
               [s.readU8 (AccountView.dataPtr pool + InsPoolOff.bump)])) ∧ (burn < S →
         (∀ maxFrontBps : Nat, InsPoolStep maxFrontBps (I, F, S, res) (I', F', S', res')) ∧
         I * S' ≤ I' * S ∧ (I + F) * S' ≤ (I' + F') * S)) := by
  replace h := handleWithdraw_of_kind hK h
  unfold InsuranceModule.handleWithdrawK at h
  svm_symexec h using [InsuranceModule.requireNonDup, checkInsPool]
  obtain ⟨sA, hFA, hStA, hCpA, hCdOk, h⟩ := wdC_cd (Nat.le_trans (by decide) (Nat.le_of_lt hSpLo)) h
  svm_symexec h using [wdC_exitCap]
  replace h := (wdC_opt h).2
  svm_symexec h using [wdC_commit]
  refine ⟨n, pool, receipt, owner, dex, mkt, destTok, mint, vaultPda, tokProg, percProg, ix, progId, hparse,
    UInt64.le_iff_toNat_le.mp hreq.1, UInt64.le_iff_toNat_le.mp hreq.2, hcursor, hcursor_1, hcursor_2, hcursor_3,
    hcursor_4, hcursor_5, hcursor_6, hcursor_7, hcursor_8, hreq_3, hreq_4, hreq_6, hreq_7, hreq_9, hreq_11, hreq_13,
    hreq_14, hreq_15, fun hMktOwn hMktLen hMktMag hL hCore => ?_⟩
  have hvR : SpanValid (AccountView.dataPtr receipt) InsRecOff.size := inAccMem_sub hL.recMem (by decide)
  have hvP : SpanValid pool.dataPtr InsPoolOff.size := inAccMem_sub hL.poolMem (by decide)
  have hvM : SpanValid (AccountView.dataPtr mkt) MktOff.size := inAccMem_sub hL.mktMem (by decide)
  have hM : memEqOutside sA.mem s.mem (fun x => x.toNat < STACK_MEM_HI.toNat) := by svm_frame_close
  have hM1 : memEqOutside sA₁.mem s.mem (fun x => x.toNat < STACK_MEM_HI.toNat) := by svm_frame_close
  rw [ite_eq_left ⟨⟨(stack_frame_readPubkey (p := AccountView.ownerPtr mkt) (inAccMem_sub hL.mktMem (by decide))
      hM1).trans (hMktOwn.trans (stack_frame_readPubkey (p := AccountView.keyPtr percProg)
      (inAccMem_sub hL.percMem (by decide)) hM1).symm), by
      rw [stack_frame_readU64 (p := mkt + ABI.accDataLenOffset) (inAccMem_sub hL.mktMem (by decide)) hM1]
      exact UInt64.le_iff_toNat_le.mpr hMktLen⟩,
    (stack_frame_readU32 (inAccMem_sub hvM (by decide)) hM1).trans hMktMag⟩,
    stack_frame_readU64 (inAccMem_sub hvM (poolCashOff_fit k)) hM1] at hmulDiv_2
  have eD := stack_frame_readU64 (inAccMem_sub hvP (off := InsPoolOff.withdrawDelaySlots) (by decide)) hM
  have eLd := stack_frame_readU64 (inAccMem_sub hvR (off := InsRecOff.lastDepositSlot) (by decide)) hM
  have eP := stack_frame_readU64 (inAccMem_sub hvR (off := InsRecOff.pendingWithdrawShares) (by decide)) hM
  have eX := stack_frame_readU64 (inAccMem_sub hvR (off := InsRecOff.exitCapPayout) (by decide)) hM
  rw [eD] at hexitCapLimit_1 hexitCapLimit_2
  rw [eLd] at hCdOk
  generalize hp : (if livePayout ≤ capLimit then livePayout else capLimit) = payout at h
  obtain ⟨hPL, hPC, hPM⟩ := wdC_min hp
  have hBS := Nat.le_trans (UInt64.le_iff_toNat_le.mp hreq_18) (UInt64.le_iff_toNat_le.mp hreq_17)
  have hLI : livePayout.toNat ≤ (s.readU64 (AccountView.dataPtr mkt + poolCashOff k)).toNat := by
    rw [hmulDiv_2]
    exact SharePool.redemptionOf_le_nav _ _ _ hmulDiv_1 hBS
  have hPI := Nat.le_trans hPL (Nat.le_of_eq hmulDiv_2)
  refine ⟨payout, UInt64.lt_iff_toNat_lt.mp hreq_16, UInt64.le_iff_toNat_le.mp hreq_18,
    UInt64.le_iff_toNat_le.mp hreq_17, hmulDiv_1, hCdOk, ⟨hPI, fun h0 => ?_, fun hd => ?_⟩, Nat.le_trans hPL hLI, ?_⟩
  · rw [hPM (hexitCapLimit_1 (UInt64.toNat_inj.mp h0))]
    exact hmulDiv_2
  · have := (hexitCapLimit_2 hvR hd).2.2.2
    rw [eP, eX] at this
    exact Nat.le_trans hPC (Nat.le_of_eq this)
  have hD5 := hL.poolRecDisj
  have rP : sA₆.readU64 (pool.dataPtr + InsPoolOff.totalShares) =
      s.readU64 (pool.dataPtr + InsPoolOff.totalShares) - s.readU64 (ix.ptr + 1) := by
    svm_frame_close
  have rR : sA₆.readU64 (AccountView.dataPtr receipt + InsRecOff.shares) =
      s.readU64 (AccountView.dataPtr receipt + InsRecOff.shares) - s.readU64 (ix.ptr + 1) := by
    svm_frame_close
  have hF6 : MemStackOr s sA₆ (fun x => inSpan (AccountView.dataPtr receipt) InsRecOff.size x ∨
      inSpan (AccountView.dataPtr pool + InsPoolOff.totalShares) 8 x) := by
    svm_frame_close
  have hR6 : StackRoom sA₆ 793 := (hStA.trans hstack).room_after ⟨hSpLo, hSpHi⟩
  have hCp6 : sA₆.cpiHandler = s.cpiHandler := by
    subst_vars
    exact hcommitExitQueue.trans ((mulDiv64_preservesMeta _ _ _ _ _ _ hmulDiv).2.2.2.2.2.2.2.trans
      (hexitCapLimit.trans hCpA))
  by_cases hpos : payout > 0
  · rw [ite_eq_left hpos] at h
    svm_symexec h 9
    obtain ⟨accs7, t, -, -, hSpT, hCpT, -, hOutT, hA0, hA1, hA2, hA3, hA4, hA5, hA6, h⟩ :=
      peel_accs7_alloc (Nat.lt_of_lt_of_le (by decide) hR6.1) hR6.2 h
    replace h := SvmPeel.bind_loadU8_ok h
    obtain ⟨⟨⟩, sC, hCpi, h⟩ := (bind_ok_iff ..).mp h
    svm_symexec h
    have hO : memEqOutside t.mem sA₆.mem (fun x => x.toNat < STACK_MEM_HI.toNat) :=
      fun x hx => hOutT x (Nat.le_of_not_lt hx)
    have hWt : t.readU8 (mkt + ABI.accIsWritableOffset) = sA₆.readU8 (mkt + ABI.accIsWritableOffset) :=
      hO _ (Nat.not_lt.mpr (inAccMem_sub (w := 1) hL.mktMem (by decide)).1)
    have hPt := stack_frame_readU64 (inAccMem_sub hvP (off := InsPoolOff.totalShares) (by decide)) hO
    have hRt := stack_frame_readU64 (inAccMem_sub hvR (off := InsRecOff.shares) (by decide)) hO
    obtain ⟨hLe, hI, hFr, hSt, hPo, hRe, -, hWit⟩ := wdC_cpi hL
      (fun x hx => (hO x (fun h => hx (Or.inl h))).trans (hF6 x hx))
      (hSpT ▸ Nat.lt_sub_of_add_lt (Nat.lt_of_lt_of_le (by decide) hR6.1))
      (hSpT ▸ Nat.le_trans (Nat.sub_le _ _) hR6.2) (hCpT.trans hCp6) ⟨hA0, hA1, hA2, hA3, hA4, hA5, hA6⟩
      (hWt ▸ hreq_21) hMktOwn hMktLen hCore hCpi
    have e := wdC_rd hlog_1
    exact wdC_fin hmulDiv_1 hPI (by rw [(e _).1, hI, u64_sub_toNat_noWrap hLe]) (by rw [(e _).1, hFr])
      (by rw [(e _).1, hPo, hPt, rP, u64_sub_toNat_noWrap hBS]) (by rw [(e _).2, hSt])
      (by rw [(e _).1, hRe, hRt, rR, u64_sub_toNat_noWrap (UInt64.le_iff_toNat_le.mp hreq_18)]) fun _ => hWit
  · rw [ite_eq_right hpos] at h
    svm_symexec h
    have hP0 : payout.toNat = 0 := Nat.eq_zero_of_not_pos (mt (UInt64.lt_iff_toNat_lt (a := 0)).mpr hpos)
    have e := wdC_rd hlog_1
    have hU := (wdC_xfer hL hF6).2.2.2
    exact wdC_fin hmulDiv_1 hPI (by rw [(e _).1, ← hU.readU64 hvM (poolCashOff_fit k), hP0, Nat.sub_zero]) (by
      rw [(e _).1, ← hU.readU64 hvM (by decide)]) (by rw [(e _).1, rP, u64_sub_toNat_noWrap hBS])
      (by rw [(e _).2, ← hU.readU8 hvM (by decide)])
      (by rw [(e _).1, rR, u64_sub_toNat_noWrap (UInt64.le_iff_toNat_le.mp hreq_18)])
      fun h0 => absurd hP0 (Nat.pos_iff_ne_zero.mp h0)

/-- The withdraw handler enforces the cooldown, burns exact shares, and pays cash only.
A positive payout uses the pool PDA. -/
theorem compiled_insWithdraw_refines_insPoolStep {input : Ptr} {s s' : SvmState}
    (hSpLo : 888 < s.stackSp.toNat) (hSpHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hK : peekPoolKind input s = .ok 0 s) (h : InsuranceModule.handleWithdraw input s = .ok () s') :
    ∃ (n : UInt64) (pool receipt owner dex mkt destTok mint vaultPda tokProg percProg : AccountView)
      (ix : LeanSVM.ByteSlice) (progId : Ptr),
      parseIxOnly input s = .ok (n, pool, ix, progId) s ∧ 10 ≤ n.toNat ∧ 9 ≤ ix.len.toNat ∧
      AccountView.nextCursor pool s = .ok receipt s ∧ AccountView.nextCursor receipt s = .ok owner s ∧
      AccountView.nextCursor owner s = .ok dex s ∧ AccountView.nextCursor dex s = .ok mkt s ∧
      AccountView.nextCursor mkt s = .ok destTok s ∧ AccountView.nextCursor destTok s = .ok mint s ∧
      AccountView.nextCursor mint s = .ok vaultPda s ∧ AccountView.nextCursor vaultPda s = .ok tokProg s ∧
      AccountView.nextCursor tokProg s = .ok percProg s ∧ s.readU8 (owner + ABI.accIsSignerOffset) ≠ 0 ∧
      accOwner s pool = readPubkey s progId ∧ s.readU32 (AccountView.dataPtr pool + InsPoolOff.magic) = MAGIC_INS_POOL ∧
      accKey s percProg = readPubkey s (AccountView.dataPtr pool + InsPoolOff.percolatorProg) ∧
      accKey s mkt = readPubkey s (AccountView.dataPtr pool + InsPoolOff.market) ∧
      accOwner s receipt = readPubkey s progId ∧
      s.readU32 (AccountView.dataPtr receipt + InsRecOff.magic) = MAGIC_INS_RECPT ∧
      readPubkey s (AccountView.dataPtr receipt + InsRecOff.pool) = accKey s pool ∧
      readPubkey s (AccountView.dataPtr receipt + InsRecOff.owner) = accKey s owner ∧
      (accOwner s mkt = accKey s percProg → MktOff.size.toNat ≤ (s.readU64 (mkt + ABI.accDataLenOffset)).toNat →
       s.readU32 (AccountView.dataPtr mkt + MktOff.magic) = MAGIC_MARKET →
       InsWithdrawLayoutOk s pool receipt owner dex mkt destTok mint vaultPda tokProg percProg →
       CoreInsWithdrawCpiContract (accKey s percProg) s.cpiHandler → ∃ payout : UInt64,
       let burn := (s.readU64 (ix.ptr + 1)).toNat
       let rSh  := (s.readU64 (AccountView.dataPtr receipt + InsRecOff.shares)).toNat
       let cd   := (s.readU64 (AccountView.dataPtr pool + InsPoolOff.cooldownSlots)).toNat
       let dly  := (s.readU64 (AccountView.dataPtr pool + InsPoolOff.withdrawDelaySlots)).toNat
       let xCap := (s.readU64 (AccountView.dataPtr receipt + InsRecOff.exitCapPayout)).toNat
       let pend := (s.readU64 (AccountView.dataPtr receipt + InsRecOff.pendingWithdrawShares)).toNat
       let I    := (s.readU64 (AccountView.dataPtr mkt + MktOff.insurance)).toNat
       let F    := (s.readU64 (AccountView.dataPtr mkt + MktOff.insFronted)).toNat
       let S    := (s.readU64 (AccountView.dataPtr pool + InsPoolOff.totalShares)).toNat
       let res  := decide (s.readU8 (AccountView.dataPtr mkt + MktOff.status) = STATUS_RESOLVED)
       let I'   := (s'.readU64 (AccountView.dataPtr mkt + MktOff.insurance)).toNat
       let F'   := (s'.readU64 (AccountView.dataPtr mkt + MktOff.insFronted)).toNat
       let S'   := (s'.readU64 (AccountView.dataPtr pool + InsPoolOff.totalShares)).toNat
       let res' := decide (s'.readU8 (AccountView.dataPtr mkt + MktOff.status) = STATUS_RESOLVED)
       0 < burn ∧ burn ≤ rSh ∧ rSh ≤ S ∧ 0 < S ∧
       (0 < cd → (s.readU64 (AccountView.dataPtr receipt + InsRecOff.lastDepositSlot)).toNat + cd ≤ s.slot.toNat) ∧
       (payout.toNat ≤ mulDivNat burn I S ∧ (dly = 0 → payout.toNat = mulDivNat burn I S) ∧
        (0 < dly → payout.toNat ≤ mulDivNat burn xCap pend)) ∧ payout.toNat ≤ I ∧
       I' = I - payout.toNat ∧ F' = F ∧ S' = S - burn ∧ res' = res ∧
       (s'.readU64 (AccountView.dataPtr receipt + InsRecOff.shares)).toNat = rSh - burn ∧ (0 < payout.toNat →
         ∃ (sCpi : SvmState) (inv : CpiInvocation),
           isProgInv (accKey s percProg) sCpi.mem inv ∧
           inv.dataLen = 9 ∧ sCpi.mem inv.dataPtr = IxOp.withdrawInsurance ∧
           memReadU64 sCpi.mem (inv.dataPtr + 1) = payout ∧ inv.seedsLen = 1 ∧
           decodeSignerSeedGroup sCpi.mem (memReadU64 sCpi.mem inv.seedsPtr)
             (memReadU64 sCpi.mem (inv.seedsPtr + 8)).toNat =
             some (u64ToLeBytes TAG_INS_POOL ++ pubkeyToBytes (accKey s mkt) ++
               u64ToLeBytes (s.readU64 (AccountView.dataPtr pool + InsPoolOff.cooldownSlots)) ++
               (if s.readU64 (AccountView.dataPtr pool + InsPoolOff.withdrawDelaySlots) = 0 then []
                else u64ToLeBytes (s.readU64 (AccountView.dataPtr pool + InsPoolOff.withdrawDelaySlots))) ++
               [s.readU8 (AccountView.dataPtr pool + InsPoolOff.bump)])) ∧ (burn < S →
         (∀ maxFrontBps : Nat, InsPoolStep maxFrontBps (I, F, S, res) (I', F', S', res')) ∧
         I * S' ≤ I' * S ∧ (I + F) * S' ≤ (I' + F') * S)) := by
  simpa only [poolCashOff_zero, poolWithdrawOp_zero, poolTag_zero] using
    compiled_insWithdraw_refines_gen hSpLo hSpHi hK h

/-- With `withdrawDelaySlots > 0`, every successful compiled withdrawal burns at most a matured queued
request: `0 < burn ≤ pendingWithdrawShares` and `withdrawUnlockSlot ≤ current slot`. -/
theorem compiled_withdraw_timer_gate {input : Ptr} {k : UInt8} {s s' : SvmState}
    (hSpLo : 888 < s.stackSp.toNat) (hSpHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hK : peekPoolKind input s = .ok k s) (h : InsuranceModule.handleWithdraw input s = .ok () s') :
    ∃ (n : UInt64) (pool receipt owner : AccountView) (ix : LeanSVM.ByteSlice) (progId : Ptr),
      parseIxOnly input s = .ok (n, pool, ix, progId) s ∧
      AccountView.nextCursor pool s = .ok receipt s ∧ AccountView.nextCursor receipt s = .ok owner s ∧
      s.readU8 (owner + ABI.accIsSignerOffset) ≠ 0 ∧
      (inAccMem pool (88 + InsPoolOff.size.toNat) → inAccMem receipt (88 + InsRecOff.size.toNat) →
        0 < (s.readU64 (AccountView.dataPtr pool + InsPoolOff.withdrawDelaySlots)).toNat →
        0 < (s.readU64 (ix.ptr + 1)).toNat ∧ (s.readU64 (ix.ptr + 1)).toNat ≤
          (s.readU64 (AccountView.dataPtr receipt + InsRecOff.pendingWithdrawShares)).toNat ∧
        (s.readU64 (AccountView.dataPtr receipt + InsRecOff.withdrawUnlockSlot)).toNat ≤ s.slot.toNat) := by
  replace h := handleWithdraw_of_kind hK h
  unfold InsuranceModule.handleWithdrawK at h
  svm_symexec h using [InsuranceModule.requireNonDup, checkInsPool]
  obtain ⟨sA, hFA, hStA, -, -, h⟩ := wdC_cd (Nat.le_trans (by decide) (Nat.le_of_lt hSpLo)) h
  svm_symexec h using [wdC_exitCap]
  refine ⟨n, pool, receipt, owner, ix, progId, hparse, hcursor, hcursor_1, hreq_3, fun hPM hRM hD => ?_⟩
  have hM : memEqOutside sA.mem s.mem (fun x => x.toNat < STACK_MEM_HI.toNat) := by svm_frame_close
  have hvR : SpanValid (AccountView.dataPtr receipt) InsRecOff.size := inAccMem_sub hRM (by decide)
  have hvP : SpanValid (AccountView.dataPtr pool) InsPoolOff.size := inAccMem_sub hPM (by decide)
  rw [stack_frame_readU64 (inAccMem_sub hvP (off := InsPoolOff.withdrawDelaySlots) (by decide)) hM] at hexitCapLimit_2
  obtain ⟨-, hLe, hSl, -⟩ := hexitCapLimit_2 hvR hD
  rw [stack_frame_readU64 (inAccMem_sub hvR (off := InsRecOff.pendingWithdrawShares) (by decide)) hM] at hLe
  rw [stack_frame_readU64 (inAccMem_sub hvR (off := InsRecOff.withdrawUnlockSlot) (by decide)) hM] at hSl
  exact ⟨UInt64.lt_iff_toNat_lt.mp hreq_16, hLe, hFA.slotEq ▸ hSl⟩

/-- The burn's share/minimum/total stores keep the receipt's queue fields (offsets `88 ≤ off < 128`). -/
private theorem wdC_keep {s₀ s₂ : SvmState} {r p : Ptr} {a b c off : UInt64}
    (hvR : SpanValid r InsRecOff.size) (hvP : SpanValid p InsPoolOff.size)
    (hD : spansDisjoint r InsRecOff.size p InsPoolOff.size) (h1 : 88 ≤ off.toNat) (h2 : off.toNat + 8 ≤ 128)
    (hM : memEqOutside s₂.mem s₀.mem (fun x => x.toNat < STACK_MEM_HI.toNat)) :
    (((s₂.writeU64 (r + InsRecOff.shares) a).writeU64 (r + InsRecOff.minShares) b).writeU64
      (p + InsPoolOff.totalShares) c).readU64 (r + off) = s₀.readU64 (r + off) := by
  obtain ⟨hr1, hr2⟩ := hvR
  obtain ⟨hp1, hp2⟩ := hvP
  have hR : r.toNat + 136 < 2 ^ 64 := hr2
  have hP : p.toNat + 168 < 2 ^ 64 := hp2
  have hD' : r.toNat + 136 ≤ p.toNat ∨ p.toNat + 168 ≤ r.toNat := hD
  have e : (r + off).toNat = r.toNat + off.toNat := u64_add_toNat_noWrap (by omega)
  have e8 : (r + InsRecOff.shares).toNat = r.toNat + 8 := u64_add_toNat_noWrap (by
    change r.toNat + 8 < 2 ^ 64
    omega)
  have e128 : (r + InsRecOff.minShares).toNat = r.toNat + 128 := u64_add_toNat_noWrap (by
    change r.toNat + 128 < 2 ^ 64
    omega)
  have e16 : (p + InsPoolOff.totalShares).toNat = p.toNat + 16 := u64_add_toNat_noWrap (by
    change p.toNat + 16 < 2 ^ 64
    omega)
  have d1 : spansDisjoint (p + InsPoolOff.totalShares) 8 (r + off) 8 := by
    unfold spansDisjoint
    simp only [UInt64.reduceToNat]
    omega
  have d2 : spansDisjoint (r + InsRecOff.minShares) 8 (r + off) 8 := by
    unfold spansDisjoint
    simp only [UInt64.reduceToNat]
    omega
  have d3 : spansDisjoint (r + InsRecOff.shares) 8 (r + off) 8 := by
    unfold spansDisjoint
    simp only [UInt64.reduceToNat]
    omega
  rw [readU64_writeU64_disjoint_span _ _ _ _ (by omega) (by omega) d1,
    readU64_writeU64_disjoint_span _ _ _ _ (by omega) (by omega) d2,
    readU64_writeU64_disjoint_span _ _ _ _ (by omega) (by omega) d3]
  exact stack_frame_readU64 (inAccMem_sub ⟨hr1, hr2⟩ (show off.toNat + 8 ≤ 136 by omega)) hM

/-- The withdraw tail (optional PDA-signed Core CPI, then the event log) never touches the receipt. -/
private theorem wdC_tail {s t s' : SvmState} {k : UInt8}
    {pool receipt owner dex mkt destTok mint vaultPda tokProg percProg : AccountView} {payout a b c : UInt64}
    (hL : InsWithdrawLayoutOk s pool receipt owner dex mkt destTok mint vaultPda tokProg percProg)
    (hF : MemStackOr s t (fun x => inSpan (AccountView.dataPtr receipt) InsRecOff.size x ∨
      inSpan (AccountView.dataPtr pool + InsPoolOff.totalShares) 8 x))
    (hR : StackRoom t 793) (hCp : t.cpiHandler = s.cpiHandler) (hMktOwn : accOwner s mkt = accKey s percProg)
    (hMktLen : MktOff.size.toNat ≤ (s.readU64 (mkt + ABI.accDataLenOffset)).toNat)
    (hCore : CoreWithdrawCpiContract (accKey s percProg) s.cpiHandler (poolWithdrawOp k) (poolCashOff k))
    (h : (if payout > 0 then do
        SolanaM.require (← AccountView.isWritable dex) Err.invalidAccountData
        SolanaM.require (← AccountView.isWritable mkt) Err.invalidAccountData
        SolanaM.require (← AccountView.isWritable destTok) Err.invalidAccountData
        SolanaM.require (← AccountView.isWritable vaultPda) Err.invalidAccountData
        CPI.checkTokenProg tokProg
        let accs7 ← stackAlloc 56
        storeU64 accs7 0 dex
        storeU64 accs7 8 mkt
        storeU64 accs7 16 pool
        storeU64 accs7 24 destTok
        storeU64 accs7 32 mint
        storeU64 accs7 40 vaultPda
        storeU64 accs7 48 tokProg
        let bump ← loadU8 pool.dataPtr InsPoolOff.bump
        cpiWithdrawInsurance percProg accs7 payout (AccountView.keyPtr mkt) (pool.dataPtr + InsPoolOff.cooldownSlots)
          (pool.dataPtr + InsPoolOff.withdrawDelaySlots) bump (poolWithdrawOp k) (poolTag k)
        log64 EVT_INS_WITHDRAW a payout b c
      else log64 EVT_INS_WITHDRAW a payout b c) t = .ok () s') :
    ∀ off : UInt64, off.toNat + 8 ≤ InsRecOff.size.toNat →
      s'.readU64 (AccountView.dataPtr receipt + off) = t.readU64 (AccountView.dataPtr receipt + off) := by
  have hvR : SpanValid (AccountView.dataPtr receipt) InsRecOff.size := inAccMem_sub hL.recMem (by decide)
  intro off ho
  by_cases hpos : payout > 0
  · rw [ite_eq_left hpos] at h
    svm_symexec h 9
    obtain ⟨accs7, u, -, -, hSpT, hCpT, -, hOutT, hA0, hA1, hA2, hA3, hA4, hA5, hA6, h⟩ :=
      peel_accs7_alloc (Nat.lt_of_lt_of_le (by decide) hR.1) hR.2 h
    replace h := SvmPeel.bind_loadU8_ok h
    obtain ⟨⟨⟩, sC, hCpi, h⟩ := (bind_ok_iff ..).mp h
    svm_symexec h
    have hO : memEqOutside u.mem t.mem (fun x => x.toNat < STACK_MEM_HI.toNat) :=
      fun x hx => hOutT x (Nat.le_of_not_lt hx)
    have hWt : u.readU8 (mkt + ABI.accIsWritableOffset) = t.readU8 (mkt + ABI.accIsWritableOffset) :=
      hO _ (Nat.not_lt.mpr (inAccMem_sub (w := 1) hL.mktMem (by decide)).1)
    obtain ⟨-, -, -, -, -, -, hRany, -⟩ := wdC_cpi hL
      (fun x hx => (hO x (fun h => hx (Or.inl h))).trans (hF x hx))
      (hSpT ▸ Nat.lt_sub_of_add_lt (Nat.lt_of_lt_of_le (by decide) hR.1))
      (hSpT ▸ Nat.le_trans (Nat.sub_le _ _) hR.2) (hCpT.trans hCp) ⟨hA0, hA1, hA2, hA3, hA4, hA5, hA6⟩
      (hWt ▸ hreq_1) hMktOwn hMktLen hCore hCpi
    rw [(wdC_rd hlog_1 _).1, hRany off ho]
    exact stack_frame_readU64 (inAccMem_sub hvR ho) hO
  · rw [ite_eq_right hpos] at h
    svm_symexec h
    exact (wdC_rd hlog_1 _).1

/-- **Queued-withdraw consumption (Issue #55 #2).** With `withdrawDelaySlots > 0`, a successful compiled
withdrawal against a live market consumes exactly the burned shares of the matured request:
`pending' = pending - burn` with `burn ≤ pending`. A fully consumed request clears its request slot, unlock slot
and exit cap, while a partial one keeps both slots and shrinks the cap by the burned slice
`⌊burn * exitCap / pending⌋`.
Holds for both pool kinds under the Agave layout and the key-resolved Core withdraw contract. -/
theorem compiled_withdraw_consumes_pending {input : Ptr} {k : UInt8} {s s' : SvmState}
    (hSpLo : 888 < s.stackSp.toNat) (hSpHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hK : peekPoolKind input s = .ok k s) (h : InsuranceModule.handleWithdraw input s = .ok () s') :
    ∃ (n : UInt64) (pool receipt owner dex mkt destTok mint vaultPda tokProg percProg : AccountView)
      (ix : LeanSVM.ByteSlice) (progId : Ptr),
      parseIxOnly input s = .ok (n, pool, ix, progId) s ∧
      AccountView.nextCursor pool s = .ok receipt s ∧ AccountView.nextCursor receipt s = .ok owner s ∧
      AccountView.nextCursor owner s = .ok dex s ∧ AccountView.nextCursor dex s = .ok mkt s ∧
      AccountView.nextCursor mkt s = .ok destTok s ∧ AccountView.nextCursor destTok s = .ok mint s ∧
      AccountView.nextCursor mint s = .ok vaultPda s ∧ AccountView.nextCursor vaultPda s = .ok tokProg s ∧
      AccountView.nextCursor tokProg s = .ok percProg s ∧
      (accOwner s mkt = accKey s percProg → MktOff.size.toNat ≤ (s.readU64 (mkt + ABI.accDataLenOffset)).toNat →
       s.readU32 (AccountView.dataPtr mkt + MktOff.magic) = MAGIC_MARKET →
       InsWithdrawLayoutOk s pool receipt owner dex mkt destTok mint vaultPda tokProg percProg →
       CoreWithdrawCpiContract (accKey s percProg) s.cpiHandler (poolWithdrawOp k) (poolCashOff k) →
       0 < (s.readU64 (AccountView.dataPtr pool + InsPoolOff.withdrawDelaySlots)).toNat →
       let r := AccountView.dataPtr receipt
       let burn := s.readU64 (ix.ptr + 1)
       let pend := s.readU64 (r + InsRecOff.pendingWithdrawShares)
       let xCap := s.readU64 (r + InsRecOff.exitCapPayout)
       burn.toNat ≤ pend.toNat ∧ s'.readU64 (r + InsRecOff.pendingWithdrawShares) = pend - burn ∧
       (pend = burn → s'.readU64 (r + InsRecOff.withdrawRequestSlot) = 0 ∧
         s'.readU64 (r + InsRecOff.withdrawUnlockSlot) = 0 ∧ s'.readU64 (r + InsRecOff.exitCapPayout) = 0) ∧
       (pend ≠ burn →
         s'.readU64 (r + InsRecOff.withdrawRequestSlot) = s.readU64 (r + InsRecOff.withdrawRequestSlot) ∧
         s'.readU64 (r + InsRecOff.withdrawUnlockSlot) = s.readU64 (r + InsRecOff.withdrawUnlockSlot) ∧
         (s'.readU64 (r + InsRecOff.exitCapPayout)).toNat =
           xCap.toNat - MathSpecs.floorMulDiv burn.toNat xCap.toNat pend.toNat)) := by
  replace h := handleWithdraw_of_kind hK h
  unfold InsuranceModule.handleWithdrawK at h
  svm_symexec h using [InsuranceModule.requireNonDup, checkInsPool]
  obtain ⟨sA, hFA, hStA, hCpA, -, h⟩ := wdC_cd (Nat.le_trans (by decide) (Nat.le_of_lt hSpLo)) h
  svm_symexec h using [wdC_exitCap]
  replace h := (wdC_opt h).2
  svm_symexec h using [wdC_commit]
  refine ⟨n, pool, receipt, owner, dex, mkt, destTok, mint, vaultPda, tokProg, percProg, ix, progId, hparse,
    hcursor, hcursor_1, hcursor_2, hcursor_3, hcursor_4, hcursor_5, hcursor_6, hcursor_7, hcursor_8,
    fun hMktOwn hMktLen hMktMag hL hCore hD => ?_⟩
  have hvR : SpanValid (AccountView.dataPtr receipt) InsRecOff.size := inAccMem_sub hL.recMem (by decide)
  have hvP : SpanValid pool.dataPtr InsPoolOff.size := inAccMem_sub hL.poolMem (by decide)
  have hD5 := hL.poolRecDisj
  have hM : memEqOutside sA.mem s.mem (fun x => x.toNat < STACK_MEM_HI.toNat) := by svm_frame_close
  have eD := stack_frame_readU64 (inAccMem_sub hvP (off := InsPoolOff.withdrawDelaySlots) (by decide)) hM
  have eP := stack_frame_readU64 (inAccMem_sub hvR (off := InsRecOff.pendingWithdrawShares) (by decide)) hM
  have eX := stack_frame_readU64 (inAccMem_sub hvR (off := InsRecOff.exitCapPayout) (by decide)) hM
  rw [eD] at hexitCapLimit_2 hcommitExitQueue_1
  obtain ⟨hP0, hLe, -, hCap⟩ := hexitCapLimit_2 hvR hD
  rw [eP] at hP0 hLe
  rw [eP, eX] at hCap
  obtain ⟨hP6, hClr, hPart⟩ := hcommitExitQueue_1 hvR hD
  have hM2 : memEqOutside sA₂.mem s.mem (fun x => x.toNat < STACK_MEM_HI.toNat) := by svm_frame_close
  have k5 (off : UInt64) (h1 : 88 ≤ off.toNat) (h2 : off.toNat + 8 ≤ 128) :
      sA₅.readU64 (AccountView.dataPtr receipt + off) = s.readU64 (AccountView.dataPtr receipt + off) := by
    rw [hsA₅, hsA₄, hsA₃]
    exact wdC_keep hvR hvP hD5 h1 h2 hM2
  have p5 := k5 InsRecOff.pendingWithdrawShares (by decide) (by decide)
  have q5 := k5 InsRecOff.withdrawRequestSlot (by decide) (by decide)
  have u5 := k5 InsRecOff.withdrawUnlockSlot (by decide) (by decide)
  have x5 := k5 InsRecOff.exitCapPayout (by decide) (by decide)
  rw [p5] at hP6 hClr hPart
  rw [q5, u5, x5] at hPart
  have hF6 : MemStackOr s sA₆ (fun x => inSpan (AccountView.dataPtr receipt) InsRecOff.size x ∨
      inSpan (AccountView.dataPtr pool + InsPoolOff.totalShares) 8 x) := by
    svm_frame_close
  have hCp6 : sA₆.cpiHandler = s.cpiHandler := by
    subst_vars
    exact hcommitExitQueue.trans ((mulDiv64_preservesMeta _ _ _ _ _ _ hmulDiv).2.2.2.2.2.2.2.trans
      (hexitCapLimit.trans hCpA))
  have hFin := wdC_tail hL hF6 ((hStA.trans hstack).room_after ⟨hSpLo, hSpHi⟩) hCp6 hMktOwn hMktLen hCore h
  have hsub := u64_sub_toNat_noWrap hLe
  have hCapLe : capLimit.toNat ≤ (s.readU64 (AccountView.dataPtr receipt + InsRecOff.exitCapPayout)).toNat := by
    rw [hCap, MathSpecs.floorMulDiv]
    exact Nat.div_le_of_le_mul (Nat.mul_le_mul_right _ hLe)
  refine ⟨hLe, (hFin _ (by decide)).trans hP6, fun he => ?_, fun hne => ?_⟩
  · obtain ⟨a, b, c⟩ := hClr (UInt64.toNat_inj.mp (by
      rw [hsub, he, Nat.sub_self]
      rfl))
    exact ⟨(hFin _ (by decide)).trans a, (hFin _ (by decide)).trans b, (hFin _ (by decide)).trans c⟩
  · obtain ⟨a, b, c⟩ := hPart fun h0 => hne (UInt64.toNat_inj.mp (by
      have := congrArg UInt64.toNat h0
      rw [hsub] at this
      change _ - _ = 0 at this
      omega))
    refine ⟨(hFin _ (by decide)).trans a, (hFin _ (by decide)).trans b, ?_⟩
    rw [hFin _ (by decide), c, u64_sub_toNat_noWrap hCapLe, hCap]

theorem poolCashOff_one : poolCashOff 1 = MktOff.buffer := by simp [poolCashOff]
theorem poolWithdrawOp_one : poolWithdrawOp 1 = IxOp.withdrawBuffer := by simp [poolWithdrawOp]
theorem poolTag_one : poolTag 1 = TAG_BUF_POOL := by simp [poolTag]

/-- **Buffer pool withdraw** (`poolKind = 1`): the same compiled `handleWithdraw` runs the same queued-withdraw
timer and `exitCapPayout` cap against `mkt.buffer`, pays `payout ≤ mkt.buffer` and, for `payout > 0`, PDA-signs
Core `IxOp.withdrawBuffer` (Op 25) with seeds `["buf_pool", mkt, cooldown, (delay if ≠ 0), bump]`; the `"buf_pool"`
tag is disjoint from `"ins_pool"`. -/
theorem compiled_buffer_pool_withdraw_cpi_op25 {input : Ptr} {s s' : SvmState}
    (hSpLo : 888 < s.stackSp.toNat) (hSpHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hK : peekPoolKind input s = .ok 1 s) (h : InsuranceModule.handleWithdraw input s = .ok () s') :
    (
      ∃ (n : UInt64) (pool receipt owner dex mkt destTok mint vaultPda tokProg percProg : AccountView)
        (ix : LeanSVM.ByteSlice) (progId : Ptr),
        parseIxOnly input s = .ok (n, pool, ix, progId) s ∧ 10 ≤ n.toNat ∧ 9 ≤ ix.len.toNat ∧
        AccountView.nextCursor pool s = .ok receipt s ∧ AccountView.nextCursor receipt s = .ok owner s ∧
        AccountView.nextCursor owner s = .ok dex s ∧ AccountView.nextCursor dex s = .ok mkt s ∧
        AccountView.nextCursor mkt s = .ok destTok s ∧ AccountView.nextCursor destTok s = .ok mint s ∧
        AccountView.nextCursor mint s = .ok vaultPda s ∧ AccountView.nextCursor vaultPda s = .ok tokProg s ∧
        AccountView.nextCursor tokProg s = .ok percProg s ∧ s.readU8 (owner + ABI.accIsSignerOffset) ≠ 0 ∧
        accOwner s pool = readPubkey s progId ∧
        s.readU32 (AccountView.dataPtr pool + InsPoolOff.magic) = MAGIC_INS_POOL ∧
        accKey s percProg = readPubkey s (AccountView.dataPtr pool + InsPoolOff.percolatorProg) ∧
        accKey s mkt = readPubkey s (AccountView.dataPtr pool + InsPoolOff.market) ∧
        accOwner s receipt = readPubkey s progId ∧
        s.readU32 (AccountView.dataPtr receipt + InsRecOff.magic) = MAGIC_INS_RECPT ∧
        readPubkey s (AccountView.dataPtr receipt + InsRecOff.pool) = accKey s pool ∧
        readPubkey s (AccountView.dataPtr receipt + InsRecOff.owner) = accKey s owner ∧
        (accOwner s mkt = accKey s percProg → MktOff.size.toNat ≤ (s.readU64 (mkt + ABI.accDataLenOffset)).toNat →
         s.readU32 (AccountView.dataPtr mkt + MktOff.magic) = MAGIC_MARKET →
         InsWithdrawLayoutOk s pool receipt owner dex mkt destTok mint vaultPda tokProg percProg →
         CoreWithdrawCpiContract (accKey s percProg) s.cpiHandler (IxOp.withdrawBuffer) MktOff.buffer →
         ∃ payout : UInt64,
         let burn := (s.readU64 (ix.ptr + 1)).toNat
         let rSh  := (s.readU64 (AccountView.dataPtr receipt + InsRecOff.shares)).toNat
         let cd   := (s.readU64 (AccountView.dataPtr pool + InsPoolOff.cooldownSlots)).toNat
         let dly  := (s.readU64 (AccountView.dataPtr pool + InsPoolOff.withdrawDelaySlots)).toNat
         let xCap := (s.readU64 (AccountView.dataPtr receipt + InsRecOff.exitCapPayout)).toNat
         let pend := (s.readU64 (AccountView.dataPtr receipt + InsRecOff.pendingWithdrawShares)).toNat
         let I    := (s.readU64 (AccountView.dataPtr mkt + MktOff.buffer)).toNat
         let F    := (s.readU64 (AccountView.dataPtr mkt + MktOff.insFronted)).toNat
         let S    := (s.readU64 (AccountView.dataPtr pool + InsPoolOff.totalShares)).toNat
         let res  := decide (s.readU8 (AccountView.dataPtr mkt + MktOff.status) = STATUS_RESOLVED)
         let I'   := (s'.readU64 (AccountView.dataPtr mkt + MktOff.buffer)).toNat
         let F'   := (s'.readU64 (AccountView.dataPtr mkt + MktOff.insFronted)).toNat
         let S'   := (s'.readU64 (AccountView.dataPtr pool + InsPoolOff.totalShares)).toNat
         let res' := decide (s'.readU8 (AccountView.dataPtr mkt + MktOff.status) = STATUS_RESOLVED)
         0 < burn ∧ burn ≤ rSh ∧ rSh ≤ S ∧ 0 < S ∧
         (0 < cd → (s.readU64 (AccountView.dataPtr receipt + InsRecOff.lastDepositSlot)).toNat + cd ≤ s.slot.toNat) ∧
         (payout.toNat ≤ mulDivNat burn I S ∧ (dly = 0 → payout.toNat = mulDivNat burn I S) ∧
          (0 < dly → payout.toNat ≤ mulDivNat burn xCap pend)) ∧ payout.toNat ≤ I ∧
         I' = I - payout.toNat ∧ F' = F ∧ S' = S - burn ∧ res' = res ∧
         (s'.readU64 (AccountView.dataPtr receipt + InsRecOff.shares)).toNat = rSh - burn ∧ (0 < payout.toNat →
           ∃ (sCpi : SvmState) (inv : CpiInvocation),
             isProgInv (accKey s percProg) sCpi.mem inv ∧ inv.dataLen = 9 ∧ sCpi.mem inv.dataPtr = IxOp.withdrawBuffer ∧
             memReadU64 sCpi.mem (inv.dataPtr + 1) = payout ∧ inv.seedsLen = 1 ∧
             decodeSignerSeedGroup sCpi.mem (memReadU64 sCpi.mem inv.seedsPtr)
               (memReadU64 sCpi.mem (inv.seedsPtr + 8)).toNat =
               some (u64ToLeBytes TAG_BUF_POOL ++ pubkeyToBytes (accKey s mkt) ++
                 u64ToLeBytes (s.readU64 (AccountView.dataPtr pool + InsPoolOff.cooldownSlots)) ++
                 (if s.readU64 (AccountView.dataPtr pool + InsPoolOff.withdrawDelaySlots) = 0 then []
                  else u64ToLeBytes (s.readU64 (AccountView.dataPtr pool + InsPoolOff.withdrawDelaySlots))) ++
                 [s.readU8 (AccountView.dataPtr pool + InsPoolOff.bump)])) ∧ (burn < S →
           (∀ maxFrontBps : Nat, InsPoolStep maxFrontBps (I, F, S, res) (I', F', S', res')) ∧
           I * S' ≤ I' * S ∧ (I + F) * S' ≤ (I' + F') * S))) ∧ TAG_BUF_POOL ≠ TAG_INS_POOL ∧ (
      ∃ (n : UInt64) (pool receipt owner : AccountView) (ix : LeanSVM.ByteSlice) (progId : Ptr),
        parseIxOnly input s = .ok (n, pool, ix, progId) s ∧
        AccountView.nextCursor pool s = .ok receipt s ∧ AccountView.nextCursor receipt s = .ok owner s ∧
        s.readU8 (owner + ABI.accIsSignerOffset) ≠ 0 ∧
        (inAccMem pool (88 + InsPoolOff.size.toNat) → inAccMem receipt (88 + InsRecOff.size.toNat) →
          0 < (s.readU64 (AccountView.dataPtr pool + InsPoolOff.withdrawDelaySlots)).toNat →
          0 < (s.readU64 (ix.ptr + 1)).toNat ∧ (s.readU64 (ix.ptr + 1)).toNat ≤
            (s.readU64 (AccountView.dataPtr receipt + InsRecOff.pendingWithdrawShares)).toNat ∧
          (s.readU64 (AccountView.dataPtr receipt + InsRecOff.withdrawUnlockSlot)).toNat ≤ s.slot.toNat)) := by
  refine ⟨?_, by decide, compiled_withdraw_timer_gate hSpLo hSpHi hK h⟩
  simpa only [poolCashOff_one, poolWithdrawOp_one, poolTag_one] using
    compiled_insWithdraw_refines_gen hSpLo hSpHi hK h

/-- Live combined NAV `I + F` of the market at request time (`0` if the market is closed or foreign). -/
private theorem rqD_live_nav {c : Bool} {pData mData : Ptr} {f : UInt64 → SolanaM Unit} {s s' : SvmState}
    (h : (if c = true then requireMarketId pData mData >>= fun _ => requestNav 0 mData >>= f else pure 0 >>= f) s =
      .ok () s') :
    ∃ nav : UInt64, (c = true → s.readU64 (pData + InsPoolOff.marketId) = s.readU64 (mData + MktOff.marketId)) ∧
      (nav.toNat = 0 ∨ nav.toNat = (s.readU64 (mData + MktOff.insurance)).toNat +
      (s.readU64 (mData + MktOff.insFronted)).toNat) ∧ f nav s = .ok () s' := by
  cases c
  · exact ⟨0, nofun, Or.inl rfl, by simpa using h⟩
  · simp only [↓reduceIte] at h
    obtain ⟨⟨⟩, t, hm, h2⟩ := (bind_ok_iff ..).mp h
    obtain ⟨rfl, hId⟩ := requireMarketId_ok hm
    simp only [requestNav_zero, bind_assoc] at h2
    svm_symexec h2
    exact ⟨_, fun _ => hId, Or.inr (u64_add_toNat_noWrap hadd), h2⟩

/-- The module's clock read is `LeanSVM.getClockSlot`: it returns `s.slot` and only uses 40 stack bytes. -/
private theorem rqD_clock {β : Type} {f : UInt64 → SolanaM β} {r : β} {s t : SvmState}
    (room : 41 ≤ s.stackSp.toNat) (run : (InsuranceModule.getClockSlot >>= f) s = .ok r t) :
    ∃ u, LeanSVM.getClockSlot s = .ok s.slot u ∧ SymExec.SymFrame (fun _ => False) s u ∧
      MathSpecs.StackStep s u 40 ∧ f s.slot u = .ok r t := by
  obtain ⟨v, u, hc, hf⟩ := (bind_ok_iff ..).mp run
  exact AgaveAuto.step_getClockSlot room ((bind_ok_iff ..).mpr ⟨v, u, ins_getClockSlot_eq _ _ _ hc, hf⟩)

/-- `RequestWithdraw` verifies the owner signature, takes `0 < req ≤ shares` with no request pending, binds
`mkt` to the pool, records `pending = req`, `requestSlot = slot`, `unlock = slot + delay` and the exit cap
`floor(req * nav / totalShares)` for some `nav ≤ I + F`; shares stay at risk (`totalShares`/`shares` untouched). -/
theorem compiled_requestWithdraw_locks_timer {input : Ptr} {s s' : SvmState}
    (hSpLo : 48 < s.stackSp.toNat) (hSpHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hK : peekPoolKind input s = .ok 0 s) (h : InsuranceModule.handleRequestWithdraw input s = .ok () s') :
    ∃ (pool receipt owner mkt : AccountView) (ix : LeanSVM.ByteSlice) (progId : Ptr),
      parseStrict4 input PErr.aliasedAccounts s = .ok (pool, receipt, owner, mkt, ix, progId) s ∧
      9 ≤ ix.len.toNat ∧ s.readU8 (owner + ABI.accIsSignerOffset) ≠ 0 ∧
      readPubkey s (AccountView.dataPtr receipt + InsRecOff.owner) = accKey s owner ∧
      readPubkey s (AccountView.dataPtr receipt + InsRecOff.pool) = accKey s pool ∧
      accKey s mkt = readPubkey s (AccountView.dataPtr pool + InsPoolOff.market) ∧
      0 < (s.readU64 (ix.ptr + 1)).toNat ∧
      (s.readU64 (ix.ptr + 1)).toNat ≤ (s.readU64 (AccountView.dataPtr receipt + InsRecOff.shares)).toNat ∧
      s.readU64 (AccountView.dataPtr receipt + InsRecOff.pendingWithdrawShares) = 0 ∧
      0 < (s.readU64 (AccountView.dataPtr pool + InsPoolOff.withdrawDelaySlots)).toNat ∧
      (inAccMem (AccountView.dataPtr receipt) InsRecOff.size.toNat →
       inAccMem (AccountView.dataPtr pool + InsPoolOff.totalShares) 8 →
       inAccMem (AccountView.dataPtr pool + InsPoolOff.withdrawDelaySlots) 8 →
       spansDisjoint (AccountView.dataPtr receipt) InsRecOff.size
         (AccountView.dataPtr pool + InsPoolOff.totalShares) 8 →
       s'.readU64 (AccountView.dataPtr receipt + InsRecOff.pendingWithdrawShares) = s.readU64 (ix.ptr + 1) ∧
       s'.readU64 (AccountView.dataPtr receipt + InsRecOff.withdrawRequestSlot) = s.slot ∧
       (s'.readU64 (AccountView.dataPtr receipt + InsRecOff.withdrawUnlockSlot)).toNat =
         s.slot.toNat + (s.readU64 (AccountView.dataPtr pool + InsPoolOff.withdrawDelaySlots)).toNat ∧
       (∃ nav : UInt64, nav.toNat ≤ (s.readU64 (AccountView.dataPtr mkt + MktOff.insurance)).toNat +
          (s.readU64 (AccountView.dataPtr mkt + MktOff.insFronted)).toNat ∧
         (s'.readU64 (AccountView.dataPtr receipt + InsRecOff.exitCapPayout)).toNat =
           MathSpecs.floorMulDiv (s.readU64 (ix.ptr + 1)).toNat nav.toNat
             (s.readU64 (AccountView.dataPtr pool + InsPoolOff.totalShares)).toNat) ∧
       s'.readU64 (AccountView.dataPtr pool + InsPoolOff.totalShares) =
         s.readU64 (AccountView.dataPtr pool + InsPoolOff.totalShares) ∧
       s'.readU64 (AccountView.dataPtr receipt + InsRecOff.shares) =
         s.readU64 (AccountView.dataPtr receipt + InsRecOff.shares)) := by
  replace h := handleRequestWithdraw_of_kind hK h
  unfold InsuranceModule.handleRequestWithdrawK at h
  svm_symexec h using [checkInsPool]
  obtain ⟨nav, -, hNav, h⟩ := rqD_live_nav h
  have hRoom : MathSpecs.StackRoom s 8 := ⟨by omega, hSpHi⟩
  svm_symexec h using [rqD_clock]
  refine ⟨pool, receipt, owner, mkt, ix, progId, hparse, UInt64.le_iff_toNat_le.mp hreq, hreq_2, hreq_10,
    hreq_9, hreq_13, UInt64.lt_iff_toNat_lt.mp hreq_11, UInt64.le_iff_toNat_le.mp hreq_15, hreq_16,
    UInt64.lt_iff_toNat_lt.mp hreq_12, fun (_ : SpanValid _ InsRecOff.size) (_ : SpanValid _ 8) _ _ => ?_⟩
  rw [hF₁.slotEq] at hs₄ hs₅ hadd
  exact ⟨by svm_frame_close, by svm_frame_close, (congrArg UInt64.toNat (by svm_frame_close)).trans
    (u64_add_toNat_noWrap hadd), ⟨nav, by omega, (congrArg UInt64.toNat (by svm_frame_close)).trans hmulDiv_2⟩,
    by svm_frame_close, by svm_frame_close⟩

/-- `RequestWithdraw` is only available on pools with a withdraw timer: success implies `withdrawDelaySlots > 0`. -/
theorem compiled_requestWithdraw_requires_delay {input : Ptr} {s s' : SvmState}
    (hSpLo : 48 < s.stackSp.toNat) (hSpHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hK : peekPoolKind input s = .ok 0 s) (h : InsuranceModule.handleRequestWithdraw input s = .ok () s') :
    ∃ (pool receipt owner mkt : AccountView) (ix : LeanSVM.ByteSlice) (progId : Ptr),
      parseStrict4 input PErr.aliasedAccounts s = .ok (pool, receipt, owner, mkt, ix, progId) s ∧
      0 < (s.readU64 (AccountView.dataPtr pool + InsPoolOff.withdrawDelaySlots)).toNat := by
  obtain ⟨pool, receipt, owner, mkt, ix, progId, hP4, _, _, _, _, _, _, _, _, hDelay, _⟩ :=
    compiled_requestWithdraw_locks_timer hSpLo hSpHi hK h
  exact ⟨pool, receipt, owner, mkt, ix, progId, hP4, hDelay⟩

/-- `CancelWithdraw` needs the receipt owner's signature, clears the queued request (pending shares, request
slot, unlock slot, exit cap) and restarts the risk-reward clock: `startSlot := current slot`. Shares are untouched. -/
theorem compiled_cancelWithdraw_resets_start_slot {input : Ptr} {s s' : SvmState}
    (hSpLo : 40 < s.stackSp.toNat) (hSpHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (h : InsuranceModule.handleCancelWithdraw input s = .ok () s') :
    ∃ (receipt owner : AccountView) (ix : LeanSVM.ByteSlice) (progId : Ptr),
      parseStrict2 input PErr.aliasedAccounts s = .ok (receipt, owner, ix, progId) s ∧
      s.readU8 (owner + ABI.accIsSignerOffset) ≠ 0 ∧
      readPubkey s (AccountView.dataPtr receipt + InsRecOff.owner) = accKey s owner ∧
      (inAccMem (AccountView.dataPtr receipt) InsRecOff.size.toNat →
       s'.readU64 (AccountView.dataPtr receipt + InsRecOff.pendingWithdrawShares) = 0 ∧
       s'.readU64 (AccountView.dataPtr receipt + InsRecOff.withdrawRequestSlot) = 0 ∧
       s'.readU64 (AccountView.dataPtr receipt + InsRecOff.withdrawUnlockSlot) = 0 ∧
       s'.readU64 (AccountView.dataPtr receipt + InsRecOff.exitCapPayout) = 0 ∧
       s'.readU64 (AccountView.dataPtr receipt + InsRecOff.startSlot) = s.slot ∧
       s'.readU64 (AccountView.dataPtr receipt + InsRecOff.shares) =
         s.readU64 (AccountView.dataPtr receipt + InsRecOff.shares)) := by
  unfold InsuranceModule.handleCancelWithdraw at h
  svm_symexec h using [rqD_clock]
  exact ⟨receipt, owner, _, progId, hparse, hreq_1, hreq_5, fun (_ : SpanValid _ InsRecOff.size) => by
    svm_pres_close⟩

/-! ### Reincarnation guard: the pool is bound to one Core `Market` instance (Issue #54 #5) -/

/-- A taken live-market branch that starts with the reincarnation guard proves `pool.marketId = mkt.marketId`. -/
private theorem live_requireMarketId {β : Type} {c : Bool} {p m : Ptr} {g e : SolanaM β} {r : β} {s s' : SvmState}
    (h : (if c = true then requireMarketId p m >>= fun _ => g else e) s = .ok r s') (hc : c = true) :
    s.readU64 (p + InsPoolOff.marketId) = s.readU64 (m + MktOff.marketId) := by
  rw [ite_eq_left hc] at h
  obtain ⟨⟨⟩, t, hm, -⟩ := (bind_ok_iff ..).mp h
  exact (requireMarketId_ok hm).2

/-- **`Deposit` reincarnation guard.** A successful deposit (either pool kind) proves the market is the exact
Core `Market` instance the pool was initialized against: besides the pinned key `mkt.key = pool.market`, the
pool's bound `marketId` equals the live market's `marketId`. A market closed and re-created at the same pubkey
gets a fresh `marketId` from `Dex.nextMarketId`, so the old pool rejects it. -/
theorem compiled_deposit_binds_marketId {input : Ptr} {k : UInt8} {s s' : SvmState}
    (hK : peekPoolKind input s = .ok k s) (h : InsuranceModule.handleDeposit input s = .ok () s') :
    ∃ (n : UInt64) (pool receipt owner dex mkt : AccountView) (ix : LeanSVM.ByteSlice) (progId : Ptr),
      parseIxOnly input s = .ok (n, pool, ix, progId) s ∧
      AccountView.nextCursor pool s = .ok receipt s ∧ AccountView.nextCursor receipt s = .ok owner s ∧
      AccountView.nextCursor owner s = .ok dex s ∧ AccountView.nextCursor dex s = .ok mkt s ∧
      accKey s mkt = readPubkey s (AccountView.dataPtr pool + InsPoolOff.market) ∧
      s.readU32 (AccountView.dataPtr mkt + MktOff.magic) = MAGIC_MARKET ∧
      s.readU64 (AccountView.dataPtr pool + InsPoolOff.marketId) =
        s.readU64 (AccountView.dataPtr mkt + MktOff.marketId) := by
  replace h := handleDeposit_of_kind hK h
  unfold InsuranceModule.handleDepositK at h
  svm_symexec h using [InsuranceModule.requireNonDup, checkInsPool]
  replace h := peel_optLoad h
  svm_symexec h using [requireMarketId]
  exact ⟨n, pool, receipt, owner, dex, mkt, ix, progId, hparse, hcursor, hcursor_1, hcursor_2, hcursor_3, hreq_14,
    hreq_18, hreq_19⟩

/-- **`Withdraw` reincarnation guard.** Whenever the market account is a LIVE Core market (owned by the pool's
Core program, full size, `Market` magic), a successful withdrawal proves `pool.marketId = mkt.marketId`. A closed
(0-byte) market is still accepted with `I = 0`, so LPs can always burn worthless shares. -/
theorem compiled_withdraw_live_binds_marketId {input : Ptr} {k : UInt8} {s s' : SvmState}
    (hSpLo : 888 < s.stackSp.toNat) (hSpHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hK : peekPoolKind input s = .ok k s) (h : InsuranceModule.handleWithdraw input s = .ok () s') :
    ∃ (n : UInt64) (pool receipt owner dex mkt destTok mint vaultPda tokProg percProg : AccountView)
      (ix : LeanSVM.ByteSlice) (progId : Ptr),
      parseIxOnly input s = .ok (n, pool, ix, progId) s ∧
      AccountView.nextCursor pool s = .ok receipt s ∧ AccountView.nextCursor receipt s = .ok owner s ∧
      AccountView.nextCursor owner s = .ok dex s ∧ AccountView.nextCursor dex s = .ok mkt s ∧
      AccountView.nextCursor mkt s = .ok destTok s ∧ AccountView.nextCursor destTok s = .ok mint s ∧
      AccountView.nextCursor mint s = .ok vaultPda s ∧ AccountView.nextCursor vaultPda s = .ok tokProg s ∧
      AccountView.nextCursor tokProg s = .ok percProg s ∧
      accKey s mkt = readPubkey s (AccountView.dataPtr pool + InsPoolOff.market) ∧
      (inAccMem pool (88 + InsPoolOff.size.toNat) → inAccMem mkt (88 + MktOff.size.toNat) →
       inAccMem percProg 88 → accOwner s mkt = accKey s percProg →
       MktOff.size.toNat ≤ (s.readU64 (mkt + ABI.accDataLenOffset)).toNat →
       s.readU32 (AccountView.dataPtr mkt + MktOff.magic) = MAGIC_MARKET →
       s.readU64 (AccountView.dataPtr pool + InsPoolOff.marketId) =
         s.readU64 (AccountView.dataPtr mkt + MktOff.marketId)) := by
  replace h := handleWithdraw_of_kind hK h
  unfold InsuranceModule.handleWithdrawK at h
  svm_symexec h using [InsuranceModule.requireNonDup, checkInsPool]
  obtain ⟨sA, hFA, hStA, -, -, h⟩ := wdC_cd (Nat.le_trans (by decide) (Nat.le_of_lt hSpLo)) h
  svm_symexec h using [wdC_exitCap]
  refine ⟨n, pool, receipt, owner, dex, mkt, destTok, mint, vaultPda, tokProg, percProg, ix, progId, hparse,
    hcursor, hcursor_1, hcursor_2, hcursor_3, hcursor_4, hcursor_5, hcursor_6, hcursor_7, hcursor_8, hreq_9,
    fun hPM hMM hCM hMktOwn hMktLen hMktMag => ?_⟩
  have hvP : SpanValid pool.dataPtr InsPoolOff.size := inAccMem_sub hPM (by decide)
  have hvM : SpanValid (AccountView.dataPtr mkt) MktOff.size := inAccMem_sub hMM (by decide)
  have hM1 : memEqOutside sA₁.mem s.mem (fun x => x.toNat < STACK_MEM_HI.toNat) := by svm_frame_close
  have hId := live_requireMarketId h (by
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
    refine ⟨⟨(stack_frame_readPubkey (p := AccountView.ownerPtr mkt) (inAccMem_sub hMM (by decide)) hM1).trans
      (hMktOwn.trans (stack_frame_readPubkey (p := AccountView.keyPtr percProg) (inAccMem_sub hCM (by decide))
      hM1).symm), ?_⟩, (stack_frame_readU32 (inAccMem_sub hvM (by decide)) hM1).trans hMktMag⟩
    rw [stack_frame_readU64 (p := mkt + ABI.accDataLenOffset) (inAccMem_sub hMM (by decide)) hM1]
    exact UInt64.le_iff_toNat_le.mpr hMktLen)
  rwa [stack_frame_readU64 (inAccMem_sub hvP (by decide)) hM1,
    stack_frame_readU64 (inAccMem_sub hvM (by decide)) hM1] at hId

/-- **`RequestWithdraw` reincarnation guard.** Whenever the market account is a LIVE Core market (owned by the
pool's pinned Core program, full size, `Market` magic), a successful request proves `pool.marketId =
mkt.marketId`, so no exit cap is ever snapshotted from a re-created market at the pool's pubkey. -/
theorem compiled_requestWithdraw_live_binds_marketId {input : Ptr} {k : UInt8} {s s' : SvmState}
    (hK : peekPoolKind input s = .ok k s) (h : InsuranceModule.handleRequestWithdraw input s = .ok () s') :
    ∃ (pool receipt owner mkt : AccountView) (ix : LeanSVM.ByteSlice) (progId : Ptr),
      parseStrict4 input PErr.aliasedAccounts s = .ok (pool, receipt, owner, mkt, ix, progId) s ∧
      accKey s mkt = readPubkey s (AccountView.dataPtr pool + InsPoolOff.market) ∧
      (accOwner s mkt = readPubkey s (AccountView.dataPtr pool + InsPoolOff.percolatorProg) →
       MktOff.size.toNat ≤ (s.readU64 (mkt + ABI.accDataLenOffset)).toNat →
       s.readU32 (AccountView.dataPtr mkt + MktOff.magic) = MAGIC_MARKET →
       s.readU64 (AccountView.dataPtr pool + InsPoolOff.marketId) =
         s.readU64 (AccountView.dataPtr mkt + MktOff.marketId)) := by
  replace h := handleRequestWithdraw_of_kind hK h
  unfold InsuranceModule.handleRequestWithdrawK at h
  svm_symexec h using [checkInsPool]
  refine ⟨pool, receipt, owner, mkt, ix, progId, hparse, hreq_13, fun hO hL hM => live_requireMarketId h ?_⟩
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
  exact ⟨⟨hO, UInt64.le_iff_toNat_le.mpr hL⟩, hM⟩

theorem insPoolTrace_res_implies_f_zero
    {maxFrontBps I0 F0 S0 IN FN SN : Nat} {r0 rN : Bool}
    (hTr : InsPoolTrace maxFrontBps (I0, F0, S0, r0) (IN, FN, SN, rN))
    (hPre : r0 = true → F0 = 0)
    (hRes : rN = true) :
    FN = 0 := by
  suffices ∀ st, InsPoolTrace maxFrontBps (I0, F0, S0, r0) st → st.2.2.2 = true → st.2.1 = 0 from
    this _ hTr hRes
  intro st hT
  induction hT with
  | refl => exact hPre
  | step _ hStep ih =>
    cases hStep with
    | fronting => exact nofun
    | repay => exact fun hR => Nat.sub_eq_zero_of_le (Nat.le_trans (Nat.le_of_eq (ih hR)) (by omega))
    | resolveSweep => exact fun _ => rfl
    | _ => exact ih

/-! ### Persistent-account (`ChainAcct`) view of a market used by the Core insurance step law -/

def acctMagic (a : ChainAcct) : UInt32 := byteArrayReadU32 a.data 0
def isLiveMktAcct (progId : Pubkey) (a : ChainAcct) : Prop :=
  a.owner = progId ∧ a.data.size = MktOff.size.toNat ∧ acctMagic a = MAGIC_MARKET
def acctMktStatus (a : ChainAcct) : UInt8 := byteArrayRead a.data MktOff.status.toNat
def acctMktMaxFrontBps (a : ChainAcct) : UInt16 := byteArrayReadU16 a.data MktOff.maxFrontBps.toNat
def acctMktInsurance (a : ChainAcct) : UInt64 := byteArrayReadU64 a.data MktOff.insurance.toNat
def acctMktInsFronted (a : ChainAcct) : UInt64 := byteArrayReadU64 a.data MktOff.insFronted.toNat
def acctMktInsuranceAuth (a : ChainAcct) : Pubkey := byteArrayReadPubkey a.data MktOff.insuranceAuth.toNat

/-- **Core Insurance Custody & Origination-Cap Step Law (`MktInsStepLaw`)**:
    Captures EVERY possible Core transition `(I₁, F₁) → (I₂, F₂)` on a live market `a1 → a2`:
    - Status monotonicity on resolved: `acctMktStatus a1 = STATUS_RESOLVED → acctMktStatus a2 = STATUS_RESOLVED`.
    - Zero fronted on resolved: once resolved from non-resolved (or already `F₁ = 0`), `F₂ = 0`.
    - **Case 1 (No `Op 9` withdrawal)**:
      - If `acctMktStatus a2 ≠ STATUS_RESOLVED`:
        combined `I + F` never drops (`I₁ + F₁ ≤ I₂ + F₂`), AND either `(I₁ ≤ I₂ ∧ F₂ ≤ F₁)`
        (e.g., untouched / deposit / repayment — no spontaneous fronting) OR fronting ran
        (`I₂ + F₂ = I₁ + F₁ ∧ F₂ * BPS_DEN ≤ (I₂ + F₂) * maxFrontBps`).
      - If `acctMktStatus a2 = STATUS_RESOLVED`:
        whenever `acctMktInsuranceAuth a1 ≠ Pubkey.zero` (an authorized custodian exists),
        resolution/dust-sweep NEVER reduces liquid cash `I` (`I₁ ≤ I₂`; only `F` may be swept to `0`).
    - **Case 2 (`Op 9` withdrawal by `insuranceAuth`)**:
      `acctMktInsuranceAuth a1 ≠ Pubkey.zero ∧ acctMktInsuranceAuth a1 ∈ signers ∧ F₂ = F₁ ∧ I₂ ≤ I₁`
      (withdraws ONLY up to unencumbered cash `I₁`, leaving `F` untouched!). -/
def MktInsStepLaw (progId : Pubkey) (signers : List Pubkey) (a1 a2 : ChainAcct) : Prop :=
  isLiveMktAcct progId a1 → isLiveMktAcct progId a2 →
    let I1 := (acctMktInsurance a1).toNat
    let F1 := (acctMktInsFronted a1).toNat
    let I2 := (acctMktInsurance a2).toNat
    let F2 := (acctMktInsFronted a2).toNat
    (acctMktStatus a1 = STATUS_RESOLVED → acctMktStatus a2 = STATUS_RESOLVED) ∧
    (acctMktStatus a2 = STATUS_RESOLVED → (acctMktStatus a1 ≠ STATUS_RESOLVED ∨ F1 = 0) → F2 = 0) ∧
    ((acctMktInsuranceAuth a1 ≠ Pubkey.zero ∧ acctMktInsuranceAuth a1 ∈ signers ∧
      F2 = F1 ∧ I2 ≤ I1) ∨
     ((acctMktStatus a2 ≠ STATUS_RESOLVED →
        I1 + F1 ≤ I2 + F2 ∧
        ((I1 ≤ I2 ∧ F2 ≤ F1) ∨
          (I2 + F2 = I1 + F1 ∧ F2 * BPS_DEN.toNat ≤ (I2 + F2) * (acctMktMaxFrontBps a1).toNat))) ∧
      (acctMktStatus a2 = STATUS_RESOLVED →
        acctMktInsuranceAuth a1 ≠ Pubkey.zero → I1 ≤ I2)))

private theorem rqD_step {m : Nat} {a b : Nat × Nat × Nat × Bool} (b' : Nat × Nat × Nat × Bool)
    (h : InsPoolStep m a b) (e : b = b') : InsPoolTrace m a b' :=
  e ▸ .single h

private theorem rqD_donate {m I F S I' : Nat} {r : Bool} (h : I ≤ I') :
    InsPoolTrace m (I, F, S, r) (I', F, S, r) :=
  rqD_step _ (.donate I F S (I' - I) r) (by rw [Nat.add_sub_cancel' h])

private theorem rqD_repay {m I F S F' : Nat} {r : Bool} (hF : F' ≤ F) :
    InsPoolTrace m (I, F, S, r) (I + (F - F'), F', S, r) :=
  rqD_step _ (.repay I F S (F - F') r (Nat.sub_le F F')) (by rw [Nat.sub_sub_self hF])

private theorem rqD_front {m I F S I' F' : Nat} (hI : I' ≤ I) (hSum : I' + F' = I + F)
    (hCap : F' * BPS_DEN.toNat ≤ (I' + F') * m) : InsPoolTrace m (I, F, S, false) (I', F', S, false) := by
  have hF : F + (I - I') = F' := by omega
  refine rqD_step _ (.fronting I F S (I - I') (Nat.sub_le I I') ?_) (by rw [Nat.sub_sub_self hI, hF])
  rw [hF, ← hSum]
  exact hCap

/-- A Core market transition with the pool authority absent from the signers refines to pool steps. -/
theorem core_mktInsStepLaw_refines_insPoolTrace
    {percProgId : Pubkey} {signers : List Pubkey} {m1 m2 : ChainAcct} {S : Nat}
    (hLaw : MktInsStepLaw percProgId signers m1 m2)
    (hL1 : isLiveMktAcct percProgId m1) (hL2 : isLiveMktAcct percProgId m2)
    (hAuthNZ : acctMktInsuranceAuth m1 ≠ Pubkey.zero)
    (hNoSig : acctMktInsuranceAuth m1 ∉ signers)
    (hPreResF : acctMktStatus m1 = STATUS_RESOLVED → (acctMktInsFronted m1).toNat = 0) :
    InsPoolTrace (acctMktMaxFrontBps m1).toNat
      ((acctMktInsurance m1).toNat, (acctMktInsFronted m1).toNat, S,
        decide (acctMktStatus m1 = STATUS_RESOLVED))
      ((acctMktInsurance m2).toNat, (acctMktInsFronted m2).toNat, S,
        decide (acctMktStatus m2 = STATUS_RESOLVED)) := by
  obtain ⟨hResMono, hB, hC⟩ := hLaw hL1 hL2
  rcases hC with ⟨_, hSig, _, _⟩ | ⟨hNonRes, hRes⟩
  · exact absurd hSig hNoSig
  by_cases hSt2 : acctMktStatus m2 = STATUS_RESOLVED
  · rw [decide_eq_true hSt2, hB hSt2 ((Decidable.em _).symm.imp_right hPreResF)]
    exact .trans (.single (.resolveSweep _ _ _ _)) (rqD_donate (hRes hSt2 hAuthNZ))
  have hSt1 : acctMktStatus m1 ≠ STATUS_RESOLVED := fun h1 => hSt2 (hResMono h1)
  rw [decide_eq_false hSt1, decide_eq_false hSt2]
  rcases hNonRes hSt2 with ⟨hSumLe, ⟨hILe, hFLe⟩ | ⟨hSumEq, hCap⟩⟩
  · exact .trans (rqD_repay hFLe) (rqD_donate (by omega))
  by_cases hI2Le : (acctMktInsurance m2).toNat ≤ (acctMktInsurance m1).toNat
  · exact rqD_front hI2Le hSumEq hCap
  · exact .trans (rqD_repay (by omega)) (rqD_donate (by omega))

inductive CombinedInsStep (percProgId poolKey : Pubkey) (maxFrontBps : Nat) :
    (Nat × Nat × Nat × Bool) → (Nat × Nat × Nat × Bool) → Prop
  | modDeposit {input : Ptr} {s s' : SvmState}
      {n : UInt64} {pool receipt owner dex mkt srcTok mint vaultPda tokProg percProg : AccountView}
      {ix : LeanSVM.ByteSlice} {progId : Ptr}
      (hSpLo : 672 < s.stackSp.toNat) (hSpHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
      (hK : peekPoolKind input s = .ok 0 s)
      (hExec : InsuranceModule.handleDeposit input s = .ok () s')
      (hP0 : parseIxOnly input s = .ok (n, pool, ix, progId) s)
      (hC1 : AccountView.nextCursor pool s = .ok receipt s)
      (hC2 : AccountView.nextCursor receipt s = .ok owner s)
      (hC3 : AccountView.nextCursor owner s = .ok dex s)
      (hC4 : AccountView.nextCursor dex s = .ok mkt s)
      (hC5 : AccountView.nextCursor mkt s = .ok srcTok s)
      (hC6 : AccountView.nextCursor srcTok s = .ok mint s)
      (hC7 : AccountView.nextCursor mint s = .ok vaultPda s)
      (hC8 : AccountView.nextCursor vaultPda s = .ok tokProg s)
      (hC9 : AccountView.nextCursor tokProg s = .ok percProg s)
      (hPoolKey : accKey s pool = poolKey)
      (hPercKey : accKey s percProg = percProgId)
      (hInit : 0 < (s.readU64 (AccountView.dataPtr pool + InsPoolOff.totalShares)).toNat)
      (hLayout : InsDepositLayoutOk s pool receipt owner dex mkt srcTok mint vaultPda tokProg percProg)
      (hCore : CoreInsDepositCpiContract percProgId s.cpiHandler) :
      CombinedInsStep percProgId poolKey maxFrontBps
        ((s.readU64 (AccountView.dataPtr mkt + MktOff.insurance)).toNat,
         (s.readU64 (AccountView.dataPtr mkt + MktOff.insFronted)).toNat,
         (s.readU64 (AccountView.dataPtr pool + InsPoolOff.totalShares)).toNat,
         decide (s.readU8 (AccountView.dataPtr mkt + MktOff.status) = STATUS_RESOLVED))
        ((s'.readU64 (AccountView.dataPtr mkt + MktOff.insurance)).toNat,
         (s'.readU64 (AccountView.dataPtr mkt + MktOff.insFronted)).toNat,
         (s'.readU64 (AccountView.dataPtr pool + InsPoolOff.totalShares)).toNat,
         decide (s'.readU8 (AccountView.dataPtr mkt + MktOff.status) = STATUS_RESOLVED))
  | modWithdraw {input : Ptr} {s s' : SvmState}
      {n : UInt64} {pool receipt owner dex mkt destTok mint vaultPda tokProg percProg : AccountView}
      {ix : LeanSVM.ByteSlice} {progId : Ptr}
      (hSpLo : 888 < s.stackSp.toNat) (hSpHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
      (hK : peekPoolKind input s = .ok 0 s)
      (hExec : InsuranceModule.handleWithdraw input s = .ok () s')
      (hP0 : parseIxOnly input s = .ok (n, pool, ix, progId) s)
      (hC1 : AccountView.nextCursor pool s = .ok receipt s)
      (hC2 : AccountView.nextCursor receipt s = .ok owner s)
      (hC3 : AccountView.nextCursor owner s = .ok dex s)
      (hC4 : AccountView.nextCursor dex s = .ok mkt s)
      (hC5 : AccountView.nextCursor mkt s = .ok destTok s)
      (hC6 : AccountView.nextCursor destTok s = .ok mint s)
      (hC7 : AccountView.nextCursor mint s = .ok vaultPda s)
      (hC8 : AccountView.nextCursor vaultPda s = .ok tokProg s)
      (hC9 : AccountView.nextCursor tokProg s = .ok percProg s)
      (hPoolKey : accKey s pool = poolKey)
      (hPercKey : accKey s percProg = percProgId)
      (hMktOwn : accOwner s mkt = percProgId)
      (hMktLen : MktOff.size.toNat ≤ (s.readU64 (mkt + ABI.accDataLenOffset)).toNat)
      (hMktMag : s.readU32 (AccountView.dataPtr mkt + MktOff.magic) = MAGIC_MARKET)
      (hBurnLt : (s.readU64 (ix.ptr + 1)).toNat <
        (s.readU64 (AccountView.dataPtr pool + InsPoolOff.totalShares)).toNat)
      (hLayout : InsWithdrawLayoutOk s pool receipt owner dex mkt destTok mint vaultPda tokProg percProg)
      (hCore : CoreInsWithdrawCpiContract percProgId s.cpiHandler) :
      CombinedInsStep percProgId poolKey maxFrontBps
        ((s.readU64 (AccountView.dataPtr mkt + MktOff.insurance)).toNat,
         (s.readU64 (AccountView.dataPtr mkt + MktOff.insFronted)).toNat,
         (s.readU64 (AccountView.dataPtr pool + InsPoolOff.totalShares)).toNat,
         decide (s.readU8 (AccountView.dataPtr mkt + MktOff.status) = STATUS_RESOLVED))
        ((s'.readU64 (AccountView.dataPtr mkt + MktOff.insurance)).toNat,
         (s'.readU64 (AccountView.dataPtr mkt + MktOff.insFronted)).toNat,
         (s'.readU64 (AccountView.dataPtr pool + InsPoolOff.totalShares)).toNat,
         decide (s'.readU8 (AccountView.dataPtr mkt + MktOff.status) = STATUS_RESOLVED))
  | coreMktStep {signers : List Pubkey} {m1 m2 : ChainAcct} {S : Nat}
      (hLaw : MktInsStepLaw percProgId signers m1 m2)
      (hL1 : isLiveMktAcct percProgId m1) (hL2 : isLiveMktAcct percProgId m2)
      (hAuthEq : acctMktInsuranceAuth m1 = poolKey)
      (hPoolNZ : poolKey ≠ Pubkey.zero)
      (hNoSig : poolKey ∉ signers)
      (hMaxBps : (acctMktMaxFrontBps m1).toNat = maxFrontBps) :
      CombinedInsStep percProgId poolKey maxFrontBps
        ((acctMktInsurance m1).toNat, (acctMktInsFronted m1).toNat, S,
          decide (acctMktStatus m1 = STATUS_RESOLVED))
        ((acctMktInsurance m2).toNat, (acctMktInsFronted m2).toNat, S,
          decide (acctMktStatus m2 = STATUS_RESOLVED))

/-- Reflexive-transitive interleaved trace of Core market transitions and compiled `InsuranceModule`
    `Deposit` / `Withdraw` transitions. -/
inductive CombinedInsTrace (percProgId poolKey : Pubkey) (maxFrontBps : Nat) :
    (Nat × Nat × Nat × Bool) → (Nat × Nat × Nat × Bool) → Prop
  | refl (st : Nat × Nat × Nat × Bool) : CombinedInsTrace percProgId poolKey maxFrontBps st st
  | step {st0 st1 st2 : Nat × Nat × Nat × Bool} :
      CombinedInsTrace percProgId poolKey maxFrontBps st0 st1 →
      CombinedInsStep percProgId poolKey maxFrontBps st1 st2 →
      CombinedInsTrace percProgId poolKey maxFrontBps st0 st2

private theorem rqD_det {α : Type} {m : SolanaM α} {s : SvmState} {a b : α}
    (h1 : m s = .ok a s) (h2 : m s = .ok b s) : a = b :=
  (SvmStep.ok.inj (h1.symm.trans h2)).1

/-- Each interleaved step refines to a pool trace. -/
theorem combinedInsStep_refines_insPoolTrace
    {percProgId poolKey : Pubkey} {maxFrontBps : Nat} {st1 st2 : Nat × Nat × Nat × Bool}
    (hStep : CombinedInsStep percProgId poolKey maxFrontBps st1 st2)
    (hPreResF : st1.2.2.2 = true → st1.2.1 = 0) :
    InsPoolTrace maxFrontBps st1 st2 := by
  cases hStep with
  | modDeposit hSpLo hSpHi hK hExec hP0 hC1 hC2 hC3 hC4 hC5 hC6 hC7 hC8 hC9 _ hPercKey hInit hLayout hCore =>
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, hP0', _, _, hC1', hC2', hC3', hC4', hC5', hC6', hC7', hC8',
      hC9', _, _, _, _, _, _, _, hRef⟩ := compiled_insDeposit_refines_insPoolStep hSpLo hSpHi hK hExec
    cases rqD_det hP0 hP0'
    cases rqD_det hC1 hC1'
    cases rqD_det hC2 hC2'
    cases rqD_det hC3 hC3'
    cases rqD_det hC4 hC4'
    cases rqD_det hC5 hC5'
    cases rqD_det hC6 hC6'
    cases rqD_det hC7 hC7'
    cases rqD_det hC8 hC8'
    cases rqD_det hC9 hC9'
    subst hPercKey
    obtain ⟨_, _, _, _, _, _, _, _, _, _, ⟨h0, _⟩ | ⟨_, _, _, _, _, hSt, _, _⟩⟩ := hRef hLayout hCore
    · omega
    · exact .single (hSt maxFrontBps)
  | modWithdraw hSpLo hSpHi hK hExec hP0 hC1 hC2 hC3 hC4 hC5 hC6 hC7 hC8 hC9 _ hPercKey hMktOwn hMktLen hMktMag
      hBurnLt hLayout hCore =>
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, hP0', _, _, hC1', hC2', hC3', hC4', hC5', hC6', hC7', hC8',
      hC9', _, _, _, _, _, _, _, _, _, hRef⟩ := compiled_insWithdraw_refines_insPoolStep hSpLo hSpHi hK hExec
    cases rqD_det hP0 hP0'
    cases rqD_det hC1 hC1'
    cases rqD_det hC2 hC2'
    cases rqD_det hC3 hC3'
    cases rqD_det hC4 hC4'
    cases rqD_det hC5 hC5'
    cases rqD_det hC6 hC6'
    cases rqD_det hC7 hC7'
    cases rqD_det hC8 hC8'
    cases rqD_det hC9 hC9'
    subst hPercKey
    obtain ⟨_, hRes⟩ := hRef hMktOwn hMktLen hMktMag hLayout hCore
    exact .single ((hRes.2.2.2.2.2.2.2.2.2.2.2.2.2 hBurnLt).1 maxFrontBps)
  | coreMktStep hLaw hL1 hL2 hAuthEq hPoolNZ hNoSig hMaxBps =>
    subst hAuthEq hMaxBps
    exact core_mktInsStepLaw_refines_insPoolTrace hLaw hL1 hL2 hPoolNZ hNoSig
      (fun hSt1 => hPreResF (decide_eq_true hSt1))

/-- Interleaved Core and module executions refine to the pool trace. -/
theorem combinedInsTrace_refines_insPoolTrace
    {percProgId poolKey : Pubkey} {maxFrontBps : Nat} {st0 stN : Nat × Nat × Nat × Bool}
    (hTr : CombinedInsTrace percProgId poolKey maxFrontBps st0 stN)
    (hPreResF : st0.2.2.2 = true → st0.2.1 = 0) :
    InsPoolTrace maxFrontBps st0 stN := by
  induction hTr with
  | refl => exact .refl _
  | @step st1 st2 _ hSt ih =>
    exact InsPoolTrace.trans ih
      (combinedInsStep_refines_insPoolTrace hSt (fun hR => insPoolTrace_res_implies_f_zero ih hPreResF hR))

end Percolator.Verify.TypedInsuranceSpecs
