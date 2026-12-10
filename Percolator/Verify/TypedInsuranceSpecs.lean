/- Compiled insurance-handler contracts and their refinement into insurance pool traces. -/
import Percolator.Layout
import LeanSVM.Verify
import Percolator.InsuranceModule

open LeanSVM hiding addU64At subU64At requireNonDup requireSigner requireWritable requireKeyEq requireKeyNe getClockSlot
open LeanSVM.Verify LeanSVM.Verify.DoStep LeanSVM.Verify.MathSpecs LeanSVM.Input
open Percolator Percolator.InsuranceModule
open LeanSVM.Verify.CpiInvokeAuto (signedCall_of_checked resolveMeta)
open LeanSVM.Verify.WireAuto.CpiBufAuto (inAccMem_sub stackOnly_preserves_hdr stackOnly_preserves_readPubkey
  stackOnly_preserves_readU64 stackOnly_of_memEqOutside)

namespace Percolator.Verify.TypedInsuranceSpecs

/-! ### Handler execution lemmas -/

private theorem runOfPoolKind {input : Ptr} {k : UInt8} {g : UInt8 → Ptr → SolanaM Unit} {s s' : SvmState}
    (hK : peekPoolKind input s = .ok k s) (h : (peekPoolKind input >>= fun k' => g k' input) s = .ok () s') :
    g k input s = .ok () s' := by
  obtain ⟨_, _, parsed, tail⟩ := (do_bind_ok_iff ..).mp h
  cases hK.symm.trans parsed
  exact tail

/-- Pointer range `[p, p + len)` resides in Agave account/input memory (`≥ STACK_MEM_HI`) without 64-bit wrap. -/
def inAccMem (p : Ptr) (len : Nat) : Prop := WireAuto.CpiBufAuto.inAccMem p len

private theorem stack_frame_readU64 {s t : SvmState} {p : Ptr}
    (hm : inAccMem p 8) (h : memEqOutside t.mem s.mem (fun x => x.toNat < STACK_MEM_HI.toNat)) :
    t.readU64 p = s.readU64 p :=
  readU64_eq_of_mem_eq_outside (Nat.le_of_lt hm.2) h fun _ hx => Nat.not_lt.mpr (Nat.le_trans hm.1 hx.1)

private theorem stackWord {s t : SvmState} {p size off : Ptr} (valid : SpanValid p size)
    (frame : memEqOutside t.mem s.mem (fun x => x.toNat < STACK_MEM_HI.toNat)) (fit : off.toNat + 8 ≤ size.toNat) :
    t.readU64 (p + off) = s.readU64 (p + off) := stack_frame_readU64 (inAccMem_sub valid fit) frame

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
    s'.cpiHandler = s.cpiHandler ∧ s'.slot = s.slot := by
  cases h
  exact ⟨rfl, rfl⟩

/-- The reincarnation guard only reads: success leaves the state unchanged and proves `pool.marketId = mkt.marketId`. -/
theorem requireMarketId_ok {p m : Ptr} {s t : SvmState} (h : requireMarketId p m s = .ok () t) :
    t = s ∧ s.readU64 (p + InsPoolOff.marketId) = s.readU64 (m + MktOff.marketId) := by
  simp only [requireMarketId, do_bind_ok_iff, loadU64_ok_iff, require_ok_iff, beq_iff_eq] at h
  obtain ⟨_, _, ⟨rfl, rfl⟩, _, _, ⟨rfl, rfl⟩, hEq, rfl⟩ := h
  exact ⟨rfl, hEq⟩

theorem poolCashOff_zero : poolCashOff 0 = MktOff.insurance := rfl
theorem poolWithdrawOp_zero : poolWithdrawOp 0 = IxOp.withdrawInsurance := rfl
theorem poolTag_zero : poolTag 0 = TAG_INS_POOL := rfl
theorem poolCashOff_one : poolCashOff 1 = MktOff.buffer := rfl
theorem poolWithdrawOp_one : poolWithdrawOp 1 = IxOp.withdrawBuffer := rfl
theorem poolTag_one : poolTag 1 = TAG_BUF_POOL := rfl

theorem poolCashOff_cases (k : UInt8) : poolCashOff k = MktOff.insurance ∨ poolCashOff k = MktOff.buffer := by
  by_cases h : k = 0 <;> simp [poolCashOff, h]

theorem poolCashOff_fit (k : UInt8) : (poolCashOff k).toNat + 8 ≤ MktOff.size.toNat := by
  rcases poolCashOff_cases k with h | h <;> rw [h]
  all_goals decide

private theorem nonzeroSeedPointer {p : UInt64} (h : 0 < p.toNat) : (p == 0) = false :=
  beq_eq_false_iff_ne.mpr fun e => by simp [e] at h

private theorem oneSeedByte (m : UInt64 → UInt8) (a : UInt64) : memReadBytes m a 1 = [m a] := rfl

/-- Reads and writes at distinct 8-byte fields of a seed buffer `[b, b + 176)` commute. -/
private theorem readOtherSeedWord {st : SvmState} {b k j v : UInt64} (hb : b.toNat + 176 ≤ 2 ^ 64)
    (hk : k.toNat + 8 ≤ 176) (hj : j.toNat + 8 ≤ 176) (hd : k.toNat + 8 ≤ j.toNat ∨ j.toNat + 8 ≤ k.toNat) :
    (st.writeU64 (b + k) v).readU64 (b + j) = st.readU64 (b + j) := by
  have ek : (b + k).toNat = b.toNat + k.toNat := u64_add_toNat_noWrap (by omega)
  have ej : (b + j).toNat = b.toNat + j.toNat := u64_add_toNat_noWrap (by omega)
  refine readU64_writeU64_disjoint_span st _ _ v (by omega) (by omega) ?_
  unfold spansDisjoint
  rw [ek, ej, show (8 : UInt64).toNat = 8 from rfl]
  omega

private def poolSignerBytes (tag : UInt64) (market : Pubkey) (cooldown delay : UInt64) (bump : UInt8) :=
  u64ToLeBytes tag ++ pubkeyToBytes market ++ u64ToLeBytes cooldown ++
    (if delay = 0 then [] else u64ToLeBytes delay) ++ [bump]

/-- `writeInsPoolPdaSeedsD` writes the legacy 4-seed group or, for a nonzero delay, the 5-seed group: the
signer group at `sbuf + 80` decodes to those seeds and only `[sbuf, sbuf + 176)` changes. -/
private theorem poolSeedGroup {sbuf mk cd dl : Ptr} {bump : UInt8} {tag : UInt64} {s s' : SvmState}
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
    simp (disch := first | assumption | decide) only [readOtherSeedWord, SvmState.readU64_writeU64_same,
      decodeSignerSeedGroup, memReadU64_eq_readU64, u64_add_assoc, UInt64.reduceAdd, UInt64.reduceToNat,
      memReadBytes_8_eq_u64ToLeBytes, oneSeedByte, rb, memReadBytes_32_eq_pubkeyToBytes, r0, rk, rc, rd,
      beq_eq_false_iff_ne.mpr hNe, nonzeroSeedPointer (p := mk) (by omega), nonzeroSeedPointer (p := cd) (by omega),
      nonzeroSeedPointer (p := dl) (by omega), nonzeroSeedPointer n8]
    simp [hc, MAX_PDA_SEED_LEN]

private def DepositPricing (amount total nav minted newTotal : Nat) : Prop :=
  (total = 0 ∧ DEAD_INS_SHARES.toNat < amount ∧ minted = amount - DEAD_INS_SHARES.toNat ∧
    newTotal = nav + amount ∧ DEAD_INS_SHARES.toNat + minted ≤ newTotal) ∨
  (0 < total ∧ 0 < nav ∧ 0 < minted ∧ minted = (amount * total) / nav ∧ newTotal = total + minted)

/-- The outlined deposit CPI invokes Core without a PDA signer group. -/
private theorem deposit_cpi_trace {core : AccountView} {accs amount : UInt64} {op : UInt8} {s s' : SvmState}
    (h : cpiDepositInsurance core accs amount op s = .ok () s') :
    ∃ inv, s'.cpiTrace.getLast? = some inv ∧ inv.seedsLen = 0 ∧ inv.infos.length = 7 := by
  unfold cpiDepositInsurance at h
  -- Seven account loads, the buffer, instruction bytes, seven metas and infos, and the descriptor.
  iterate 25 obtain ⟨_, _, _, h⟩ := (do_bind_ok_iff ..).mp h
  rw [(signedCall_of_checked h).trace]
  simp only [List.getLast?_append, List.getLast?_singleton, Option.some_or]
  exact ⟨_, rfl, rfl, rfl⟩

private theorem takeAllocation {β : Type} {n : UInt64} {f : Ptr → SolanaM β} {r : β} {s t : SvmState}
    (h : (stackAlloc n >>= f) s = .ok r t) : ∃ p u, f p u = .ok r t := by
  obtain ⟨p, u, -, h⟩ := (bind_ok_iff ..).mp h
  exact ⟨p, u, h⟩

/-- An optional trailing `u64` instruction field (`len ≥ n`, else `0`) leaves the state unchanged. -/
theorem peel_optLoad {β : Type} {len n : UInt64} {p off : Ptr} {f : UInt64 → SolanaM β} {r : β}
    {s s' : SvmState}
    (h : (if len ≥ n then loadU64 p off >>= f else pure 0 >>= f) s = .ok r s') :
    f (if len ≥ n then s.readU64 (p + off) else 0) s = .ok r s' := by
  split at h <;> simp only [*, ↓reduceIte]
  · exact SvmPeel.bind_loadU64_ok h
  · exact h

/-- An optional trailing `u8` instruction field (`len ≥ n`, else `0`) leaves the state unchanged. -/
theorem peel_optLoadU8 {β : Type} {len n : UInt64} {p off : Ptr} {f : UInt8 → SolanaM β} {r : β}
    {s s' : SvmState}
    (h : (if len ≥ n then loadU8 p off >>= f else pure 0 >>= f) s = .ok r s') :
    f (if len ≥ n then s.readU8 (p + off) else 0) s = .ok r s' := by
  split at h <;> simp only [*, ↓reduceIte]
  · exact SvmPeel.bind_loadU8_ok h
  · exact h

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
abbrev InsPoolTrace (maxFrontBps : Nat) : (Nat × Nat × Nat × Bool) → (Nat × Nat × Nat × Bool) → Prop :=
  Star (InsPoolStep maxFrontBps)

theorem InsPoolTrace.single {maxFrontBps : Nat} {st1 st2 : Nat × Nat × Nat × Bool}
    (h : InsPoolStep maxFrontBps st1 st2) : InsPoolTrace maxFrontBps st1 st2 :=
  Star.snoc (.refl st1) h

/-- Transitive composition of two `InsPoolTrace` derivations. -/
theorem InsPoolTrace.trans {maxFrontBps : Nat} {st0 st1 st2 : Nat × Nat × Nat × Bool}
    (h1 : InsPoolTrace maxFrontBps st0 st1) (h2 : InsPoolTrace maxFrontBps st1 st2) :
    InsPoolTrace maxFrontBps st0 st2 := by
  induction h2 with
  | refl => exact h1
  | snoc _ hSt ih => exact Star.snoc ih hSt

/-- Agave key resolution of CPI account meta `i` (Issue #55 #1): the FIRST caller `AccountInfo` whose pubkey
    equals the pubkey of `SolAccountMeta` `i` (`LeanSVM.Verify.resolveCpiInfo`), as in Agave's
    `translate_accounts_common`. Unlike positional `inv.infos[i]?` it ignores reordered and extra unreferenced
    `inv.infos`, so a faithful callee-linked Core handler cannot refute a contract stated over it by padding
    `inv.infos` with a dummy account. -/
def cpiMetaInfo (mem : UInt64 → UInt8) (inv : CpiInvocation) (i : Nat) : Option CpiAccountInfo :=
  ((decodeCpiMetas mem inv.metasPtr inv.metasLen.toNat)[i]?).bind fun m => resolveCpiInfo mem inv m.pubkeyPtr

private structure CashChange where
  allowed : UInt64 → UInt64 → Prop
  update : UInt64 → UInt64 → UInt64

private def credit : CashChange := ⟨fun c a => c.toNat + a.toNat < 2 ^ 64, (· + ·)⟩
private def debit : CashChange := ⟨fun c a => a.toNat ≤ c.toNat, (· - ·)⟩

private def CashChange.contract (change : CashChange) (pid : Pubkey) (handler : VerifyCpiHandler)
    (op : UInt8) (off : UInt64) : Prop :=
  ∀ mem proposed inv info, handler mem inv = (0, proposed) → isProgInv pid mem inv → inv.dataLen = 9 →
    mem inv.dataPtr = op → cpiMetaInfo mem inv 1 = some info → MktOff.size.toNat ≤ info.dataLen.toNat →
    let amount := memReadU64 mem (inv.dataPtr + 1)
    let cash := memReadU64 mem (info.dataPtr + off)
    change.allowed cash amount ∧ memReadU64 proposed (info.dataPtr + off) = change.update cash amount ∧
      memReadU64 proposed (info.dataPtr + MktOff.insFronted) = memReadU64 mem (info.dataPtr + MktOff.insFronted) ∧
      proposed (info.dataPtr + MktOff.status) = mem (info.dataPtr + MktOff.status)

/-- Core deposits credit the resolved market without overflow and preserve fronting and status. -/
def CoreInsDepositCpiContract (percProgId : Pubkey) (hCpi : VerifyCpiHandler) : Prop :=
  credit.contract percProgId hCpi IxOp.depositInsurance MktOff.insurance

/-- Core withdrawals debit the selected cash bucket and preserve fronting and status. -/
def CoreWithdrawCpiContract (percProgId : Pubkey) (hCpi : VerifyCpiHandler) (op : UInt8) (off : UInt64) : Prop :=
  debit.contract percProgId hCpi op off

/-- Insurance (`Op 9`) instance of `CoreWithdrawCpiContract` (cash bucket `mkt.insurance`). -/
abbrev CoreInsWithdrawCpiContract (percProgId : Pubkey) (hCpi : VerifyCpiHandler) : Prop :=
  CoreWithdrawCpiContract percProgId hCpi IxOp.withdrawInsurance MktOff.insurance

/-- Buffer (`Op 25`) instance of `CoreWithdrawCpiContract` (cash bucket `mkt.buffer`). -/
abbrev CoreBufWithdrawCpiContract (percProgId : Pubkey) (hCpi : VerifyCpiHandler) : Prop :=
  CoreWithdrawCpiContract percProgId hCpi IxOp.withdrawBuffer MktOff.buffer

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

/-- Agave account slot `[acc, acc + 88 + dataLen + MAX_PERMITTED_DATA_INCREASE)` resides in
    account memory (`≥ STACK_MEM_HI`, no 64-bit wrap) and is disjoint from `[p, p + w)`. -/
def accSlotDisjointFrom (s : SvmState) (acc : AccountView) (p : UInt64) (w : Nat) : Prop :=
  let dl := s.readU64 (acc + ABI.accDataLenOffset)
  STACK_MEM_HI.toNat ≤ acc.toNat ∧
  dl.toNat + MAX_PERMITTED_DATA_INCREASE.toNat < 2 ^ 64 ∧
  acc.toNat + 88 + dl.toNat + MAX_PERMITTED_DATA_INCREASE.toNat < 2 ^ 64 ∧
  (acc.toNat + 88 + dl.toNat + MAX_PERMITTED_DATA_INCREASE.toNat ≤ p.toNat ∨
   p.toNat + w ≤ acc.toNat)

/-- Shared account spans and the CPI slots that must miss each module write. -/
structure LiquidityLayout (s : SvmState) (pool receipt dex mkt percProg : AccountView)
    (poolViews receiptViews : List AccountView) : Prop where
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
  cpiDisjPool : ∀ a ∈ poolViews, accSlotDisjointFrom s a (pool.dataPtr + InsPoolOff.totalShares) 8
  cpiDisjRec : ∀ a ∈ receiptViews, accSlotDisjointFrom s a receipt.dataPtr InsRecOff.size.toNat
  dexMktKeyNe : accKey s dex ≠ accKey s mkt

abbrev InsDepositLayoutOk (s : SvmState)
    (pool receipt owner dex mkt srcTok mint vaultPda tokProg percProg : AccountView) : Prop :=
  LiquidityLayout s pool receipt dex mkt percProg [dex, mkt, owner, srcTok, mint, vaultPda, tokProg]
    [dex, mkt, owner, srcTok, mint, vaultPda, tokProg]

/-- Withdrawal passes the pool as the signing authority. Its owner differs from the Core program. -/
structure InsWithdrawLayoutOk (s : SvmState)
    (pool receipt owner dex mkt destTok mint vaultPda tokProg percProg : AccountView) : Prop extends
    LiquidityLayout s pool receipt dex mkt percProg [dex, mkt, destTok, mint, vaultPda, tokProg]
      [dex, mkt, pool, destTok, mint, vaultPda, tokProg] where
  poolNotCoreOwned : accOwner s pool ≠ accKey s percProg

end Percolator.Verify.TypedInsuranceSpecs

namespace Percolator.Verify.TypedModuleMathAndIns

open TypedInsuranceSpecs

/-- Accounts in cursor order for the two ten-account instructions. -/
structure InsLiquidityAccounts where
  count : UInt64
  pool : AccountView
  receipt : AccountView
  owner : AccountView
  dex : AccountView
  market : AccountView
  token : AccountView
  mint : AccountView
  vault : AccountView
  tokenProgram : AccountView
  core : AccountView
  ix : LeanSVM.ByteSlice
  program : Ptr

def InsLiquidityAccounts.Parsed (a : InsLiquidityAccounts) (input : Ptr) (s : SvmState) : Prop :=
  parseIxOnly input s = .ok (a.count, a.pool, a.ix, a.program) s ∧
  10 ≤ a.count.toNat ∧ 9 ≤ a.ix.len.toNat ∧
  AccountView.nextCursor a.pool s = .ok a.receipt s ∧
  AccountView.nextCursor a.receipt s = .ok a.owner s ∧
  AccountView.nextCursor a.owner s = .ok a.dex s ∧
  AccountView.nextCursor a.dex s = .ok a.market s ∧
  AccountView.nextCursor a.market s = .ok a.token s ∧
  AccountView.nextCursor a.token s = .ok a.mint s ∧
  AccountView.nextCursor a.mint s = .ok a.vault s ∧
  AccountView.nextCursor a.vault s = .ok a.tokenProgram s ∧
  AccountView.nextCursor a.tokenProgram s = .ok a.core s

theorem InsLiquidityAccounts.Parsed.unique {a b : InsLiquidityAccounts} {input : Ptr}
    {s : SvmState} (ha : a.Parsed input s) (hb : b.Parsed input s) : a = b := by
  cases a
  cases b
  obtain ⟨hp, _, _, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := ha
  obtain ⟨hp', _, _, h1', h2', h3', h4', h5', h6', h7', h8', h9'⟩ := hb
  rw [hp] at hp'
  cases hp'
  grind only [SvmStep.ok.injEq]

def InsLiquidityAccounts.DepositPost (a : InsLiquidityAccounts) (s s' : SvmState) : Prop :=
    let p := AccountView.dataPtr a.pool
    let r := AccountView.dataPtr a.receipt
    let m := AccountView.dataPtr a.market
    let amount := (s.readU64 (a.ix.ptr + 1)).toNat
    let cash := (s.readU64 (m + MktOff.insurance)).toNat
    let fronted := (s.readU64 (m + MktOff.insFronted)).toNat
    let total := (s.readU64 (p + InsPoolOff.totalShares)).toNat
    let prior := if s.readU32 (r + InsRecOff.magic) = 0 then 0
      else (s.readU64 (r + InsRecOff.shares)).toNat
    let minted := insDepositMintNat total (cash + fronted) amount
    0 < minted ∧
    (s'.readU64 (r + InsRecOff.shares)).toNat = prior + minted ∧
    (s'.readU64 (p + InsPoolOff.totalShares)).toNat =
      (if total = 0 then cash + fronted + amount else total + minted) ∧
    (s'.readU64 (m + MktOff.insurance)).toNat = cash + amount ∧
    (s'.readU64 (m + MktOff.insFronted)).toNat = fronted

def InsDepositSpec (input : Ptr) (s s' : SvmState) : Prop :=
  ∃ a : InsLiquidityAccounts, a.Parsed input s ∧
    (InsDepositLayoutOk s a.pool a.receipt a.owner a.dex a.market a.token a.mint a.vault a.tokenProgram a.core →
      CoreInsDepositCpiContract (accKey s a.core) s.cpiHandler → a.DepositPost s s')

end Percolator.Verify.TypedModuleMathAndIns

namespace Percolator.Verify.TypedInsuranceSpecs

open TypedModuleMathAndIns

private def CoreAccountTable (s : SvmState) (p : Ptr) (dex mkt auth token mint vault program : AccountView) :=
  s.readU64 (p + 0) = dex ∧ s.readU64 (p + 8) = mkt ∧ s.readU64 (p + 16) = auth ∧
  s.readU64 (p + 24) = token ∧ s.readU64 (p + 32) = mint ∧ s.readU64 (p + 40) = vault ∧
  s.readU64 (p + 48) = program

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
      s1.stackSp.toNat = s.stackSp.toNat - 56 ∧ s1.cpiHandler = s.cpiHandler ∧
      memEqOutside s1.mem s.mem (fun x => x.toNat < STACK_MEM_HI.toNat) ∧
      CoreAccountTable s1 accs7 a0 a1 a2 a3 a4 a5 a6 ∧ f accs7 s1 = .ok r s' := by
  svm_symexec h 8
  have regs : s₈.stackSp = accs7 ∧ s₈.cpiHandler = s.cpiHandler := by
    subst hs₈ hs₇ hs₆ hs₅ hs₄ hs₃ hs₂ hs₁
    exact ⟨rfl, rfl⟩
  refine ⟨accs7, s₈, regs.1 ▸ (by omega), regs.2, ?_, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, h⟩
  all_goals svm_frame_close

private theorem inAccMem_of_slotDisj {s : SvmState} {acc : AccountView} {p : UInt64} {w : Nat}
    (h : accSlotDisjointFrom s acc p w) : inAccMem acc 88 :=
  ⟨h.1, by
    have := h.2.2.1
    omega⟩

private theorem accSlotDisjointFrom.subrange {s : SvmState} {a p q : Ptr} {w n : Nat}
    (h : accSlotDisjointFrom s a p w) (lo : p.toNat ≤ q.toNat) (hi : q.toNat + n ≤ p.toNat + w) :
    accSlotDisjointFrom s a q n := by
  obtain ⟨base, len, endBound, sep⟩ := h
  exact ⟨base, len, endBound, sep.imp (fun left => Nat.le_trans left lo) (fun right => Nat.le_trans hi right)⟩

private theorem accSlotDisjointFrom.field {s : SvmState} {a p off : Ptr} {w : Nat}
    (h : accSlotDisjointFrom s a p w) (valid : inAccMem p w) (fit : off.toNat + 8 ≤ w) :
    accSlotDisjointFrom s a (p + off) 8 := by
  have endBound := valid.2
  have offset := u64_add_toNat_noWrap (a := p) (b := off) (by omega)
  exact h.subrange (by omega) (by omega)

private def coreMetas (dex mkt auth token mint vault program : AccountView) : List CpiInvokeAuto.MetaEntry :=
  [(dex, 1, 0), (mkt, 1, 0), (auth, 0, 1), (token, 1, 0), (mint, 0, 0), (vault, 1, 0), (program, 0, 0)]

/-- The seven-account Core CPI buffer shared by `cpiDepositInsurance` and `cpiWithdrawInsurance`. -/
private def writeCoreCall (buf : Ptr) (pp a0 a1 a2 a3 a4 a5 a6 : AccountView) (op : UInt8) (amt : UInt64) :
    SolanaM Unit := do
  storeU8 (buf + 544) 0 op
  storeU64 (buf + 544) 1 amt
  writeMetasList (buf + 40) (coreMetas a0 a1 a2 a3 a4 a5 a6)
  writeInfosList (buf + 152) [a0, a1, a2, a3, a4, a5, a6]
  CPI.writeInstruction buf (AccountView.keyPtr pp) (buf + 40) 7 (buf + 544) 9

/-- Serializing account infos on the stack decodes them from the account memory of `s0`. -/
private theorem writeCoreInfos {s0 : SvmState} : ∀ (accs : List AccountView) (p : Ptr) (s t : SvmState),
    p.toNat + 56 * accs.length ≤ STACK_MEM_HI.toNat → (∀ a ∈ accs, inAccMem a 88) →
    MemStackOr s0 s (fun _ => False) → writeInfosList p accs s = .ok () t →
    t.cpiHandler = s.cpiHandler ∧ t.callerProgramId = s.callerProgramId ∧
      memEqOutside t.mem s.mem (inSpanNat p (56 * accs.length)) ∧
      decodeCpiInfos t.mem p accs.length = expectedCpiInfosList s0 p accs
  | [], _, _, _, _, _, _, h => by
    obtain ⟨_, rfl⟩ := (pure_ok_iff ..).mp h
    exact ⟨rfl, rfl, fun _ _ => rfl, rfl⟩
  | a :: rest, p, s, t, hB, hA, hS, h => by
    simp only [List.length_cons, Nat.mul_succ, List.mem_cons, forall_eq_or_imp] at hB hA ⊢
    obtain ⟨⟨ha1, ha2⟩, hA⟩ := hA
    obtain ⟨⟨⟩, m, h1, h2⟩ := (bind_ok_iff ..).mp h
    obtain ⟨-, cp1, cid1, -, -, -, -, -, -, -, -, fr1⟩ := writeAccountInfo_ok_spec p a s m (by omega) h1
    replace fr1 : memEqOutside m.mem s.mem (inSpanNat p 51) := fr1
    have e56 : (p + 56).toNat = p.toNat + 56 := u64_add_toNat_noWrap (by simpa using (by omega : p.toNat + 56 < _))
    obtain ⟨cp2, cid2, fr2, dec2⟩ :=
      writeCoreInfos (s0 := s0) rest (p + 56) m t (by omega) hA (by svm_frame_close) h2
    have header := stackOnly_preserves_hdr hS (a := a) ⟨ha1, ha2⟩
    refine ⟨cp2.trans cp1, cid2.trans cid1, by svm_frame_close,
      CpiInvokeAuto.infoCons h1 (by omega) (by svm_frame_close) ?_ dec2⟩
    unfold expectedCpiInfo
    rw [show s.readU64 (a + ABI.accDataLenOffset) = _ from header.dataLen]
    rw [show s.mem _ = _ from header.isSigner, show s.mem _ = _ from header.isWritable]
    rfl

/-- A caller slot or a non-owned account's lamports must miss the protected byte. -/
private theorem outsideField {x base width : UInt64} (fit : base.toNat + width.toNat ≤ 2 ^ 64)
    (sep : x.toNat < base.toNat ∨ base.toNat + width.toNat ≤ x.toNat) : ¬ x - base < width := by
  have := x.toNat_lt
  rw [UInt64.lt_iff_toNat_lt, UInt64.toNat_sub]
  omega

/-- The decoded Core CPI buffer at `t`: the instruction, its `[op, amt]` data, the writable market meta at
index 1 and the seven caller infos decoded from unchanged account memory. -/
private abbrev CoreCallPrepared (s t : SvmState) (buf : Ptr) (pp mkt : AccountView) (accs : List AccountView)
    (op : UInt8) (amt : UInt64) : Prop :=
  t.cpiHandler = s.cpiHandler ∧ MemStackOr s t (fun _ => False) ∧ t.readU64 buf = pp.keyPtr ∧
    t.readU64 (buf + 8) = buf + 40 ∧ t.readU64 (buf + 16) = 7 ∧ t.readU64 (buf + 24) = buf + 544 ∧
    t.readU64 (buf + 32) = 9 ∧ t.mem (buf + 544) = op ∧ t.readU64 (buf + 545) = amt ∧
    (decodeCpiMetas t.mem (buf + 40) 7)[1]? = some (expectedCpiMeta mkt 1 0) ∧
    decodeCpiInfos t.mem (buf + 152) 7 = expectedCpiInfosList s (buf + 152) accs

private theorem prepareCoreCall {β : Type} {buf : Ptr} {pp a0 mkt a2 a3 a4 a5 a6 : AccountView} {op : UInt8}
    {amt : UInt64} {f : Unit → SolanaM β} {r : β} {s s' : SvmState}
    (hB : buf.toNat + 560 ≤ STACK_MEM_HI.toNat) (hS : s.stackSp.toNat ≤ buf.toNat)
    (hA : ∀ a ∈ [a0, mkt, a2, a3, a4, a5, a6], inAccMem a 88)
    (h : (writeCoreCall buf pp a0 mkt a2 a3 a4 a5 a6 op amt >>= f) s = .ok r s') :
    ∃ t, CoreCallPrepared s t buf pp mkt [a0, mkt, a2, a3, a4, a5, a6] op amt ∧ f () t = .ok r s' := by
  unfold writeCoreCall at h
  simp only [bind_assoc] at h
  svm_symexec h
  obtain ⟨⟨⟩, s5, h5, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨⟨⟩, s6, h6, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨⟨⟩, t, h7, h⟩ := (bind_ok_iff ..).mp h
  have metaFit : (buf + 40).toNat + 112 < 2 ^ 64 := by svm_frame_arith
  obtain ⟨-, c5, -, -, -, metas, f5⟩ := writeMetasList_ok_spec _ _ _ _ metaFit h5
  replace f5 : memEqOutside s5.mem s₂.mem (inSpanNat (buf + 40) 112) := f5
  have infoFit : (buf + 152).toNat + 392 ≤ STACK_MEM_HI.toNat := by svm_frame_arith
  obtain ⟨c6, _, f6, d6⟩ := writeCoreInfos (s0 := s) _ _ _ _ infoFit hA (by svm_frame_close) h6
  replace f6 : memEqOutside s6.mem s5.mem (inSpanNat (buf + 152) 392) := f6
  obtain ⟨-, c7, -, -, k0, k8, k16, k24, k32, f7⟩ := writeInstruction_ok_spec _ _ _ _ _ _ _ _ (by svm_frame_arith) h7
  replace f7 : memEqOutside t.mem s6.mem (inSpanNat buf 40) := f7
  simp only [u64_add_0, u64_add_assoc, UInt64.reduceAdd] at hs₁ hs₂
  have fD : memEqOutside t.mem s₂.mem (fun x => x.toNat < buf.toNat + 544) := by svm_frame_close
  have decoded := (decodeCpiMetas_congr (buf + 40) 7 metaFit
    (fun x hx => (f7 x (by svm_frame_arith)).trans (f6 x (by svm_frame_arith)))).trans metas
  have c2 : s₂.cpiHandler = s.cpiHandler := by
    rw [hs₂, hs₁]
    rfl
  refine ⟨t, ⟨c7.trans (c6.trans (c5.trans c2)), by svm_frame_close, k0, k8, k16, k24, k32,
    ?_, ?_, ?_,
    (decodeCpiInfos_congr (buf + 152) 7 (by svm_frame_arith) fun x hx => f7 x (by svm_frame_arith)).trans d6⟩,
    h⟩
  · rw [fD _ (by svm_frame_arith), hs₂, mem_writeU64_outside_span _ _ _ _ (by svm_frame_arith) (by svm_frame_arith),
      hs₁, mem_writeU8_same]
  · rw [readU64_eq_of_mem_eq_outside (by svm_frame_arith) fD fun x hx => by svm_frame_arith, hs₂,
      SvmState.readU64_writeU64_same]
  · rw [decoded]
    rfl

private theorem infoView {s : SvmState} {info : CpiAccountInfo} (views : List AccountView) (p : Ptr)
    (fit : p.toNat + 56 * views.length ≤ STACK_MEM_HI.toNat) (mem : info ∈ expectedCpiInfosList s p views) :
    ∃ a ∈ views, info = expectedCpiInfo s info.infoPtr a ∧ info.infoPtr.toNat + 24 ≤ STACK_MEM_HI.toNat := by
  induction views generalizing p with
  | nil => contradiction
  | cons a rest ih =>
    simp only [List.length_cons, Nat.mul_succ] at fit
    rcases List.mem_cons.mp mem with rfl | tail
    · exact ⟨a, List.mem_cons_self, rfl, by
        change p.toNat + 24 ≤ _
        omega⟩
    · obtain ⟨b, hb, fields⟩ := ih (p + 56) (by svm_frame_arith) tail
      exact ⟨b, List.mem_cons_of_mem _ hb, fields⟩

private def CashChange.effects (change : CashChange) (s pre post : SvmState)
    (pool receipt market : AccountView) (off amount : UInt64) : Prop :=
  let cash := s.readU64 (market.dataPtr + off)
  change.allowed cash amount ∧ post.readU64 (market.dataPtr + off) = change.update cash amount ∧
    post.readU64 (market.dataPtr + MktOff.insFronted) = s.readU64 (market.dataPtr + MktOff.insFronted) ∧
    post.readU8 (market.dataPtr + MktOff.status) = s.readU8 (market.dataPtr + MktOff.status) ∧
    post.readU64 (pool.dataPtr + InsPoolOff.totalShares) = pre.readU64 (pool.dataPtr + InsPoolOff.totalShares) ∧
    ∀ roff : UInt64, roff.toNat + 8 ≤ InsRecOff.size.toNat →
      post.readU64 (receipt.dataPtr + roff) = pre.readU64 (receipt.dataPtr + roff)

/-- Resolve the market meta, apply Core's contract and read back the writable bytes. -/
private theorem marketCpiEffects {s u t s' : SvmState} {buf sp sl off amt : Ptr} {change : CashChange}
    {pool receipt pp a0 mkt a2 a3 a4 a5 a6 : AccountView} {ps : List AccountView} {op : UInt8}
    (layout : LiquidityLayout s pool receipt a0 mkt pp ps [a0, mkt, a2, a3, a4, a5, a6])
    (cover : ∀ a ∈ [a0, mkt, a2, a3, a4, a5, a6], a ∈ ps ∨ a = pool ∧ accOwner s pool ≠ accKey s pp)
    (fit : off.toNat + 8 ≤ MktOff.size.toNat) (hB : buf.toNat + 560 ≤ STACK_MEM_HI.toNat)
    (hu : CoreCallPrepared s u buf pp mkt [a0, mkt, a2, a3, a4, a5, a6] op amt)
    (hcp : t.cpiHandler = u.cpiHandler)
    (hfr : memEqOutside t.mem u.mem fun x => buf.toNat + 560 ≤ x.toNat ∧ x.toNat < STACK_MEM_HI.toNat)
    (hO : accOwner s mkt = accKey s pp) (hL : MktOff.size.toNat ≤ (s.readU64 (mkt + ABI.accDataLenOffset)).toNat)
    (hC : change.contract (accKey s pp) s.cpiHandler op off)
    (hI : sysInvokeSignedC buf (buf + 152) 7 sp sl t = .ok 0 s') :
    let inv := decodeCpiInvocation t.mem buf (buf + 152) 7 sp sl t.callerProgramId t.txDataAllocated
    change.effects s s s' pool receipt mkt off amt ∧ isProgInv (accKey s pp) t.mem inv ∧
      inv.dataLen = 9 ∧ t.mem inv.dataPtr = op ∧ memReadU64 t.mem (inv.dataPtr + 1) = amt := by
  intro inv
  obtain ⟨c0, fr0, k0, k8, k16, k24, k32, kop, kamt, marketMeta, kinf⟩ := hu
  obtain ⟨hM1, hM2⟩ := layout.mktMem
  obtain ⟨hP1, hP2⟩ := layout.percMem
  obtain ⟨hA01, hA02⟩ := inAccMem_of_slotDisj (layout.cpiDisjRec a0 (by simp))
  have rd (p : UInt64) (h1 : buf.toNat ≤ p.toNat) (h2 : p.toNat + 8 ≤ buf.toNat + 560) :
      t.readU64 p = u.readU64 p := readU64_eq_of_mem_eq_outside (by svm_frame_arith) hfr fun x hx => by svm_frame_arith
  have hInf : inv.infos = expectedCpiInfosList s (buf + 152) [a0, mkt, a2, a3, a4, a5, a6] :=
    (decodeCpiInfos_congr (buf + 152) 7 (by svm_frame_arith) fun x hx => hfr x (by svm_frame_arith)).trans kinf
  have hk : accKey t pp = accKey s pp := by svm_frame_close
  have ho : accOwner t mkt = accOwner s mkt := by svm_frame_close
  let call : CpiCallArgs := ⟨buf, buf + 152, 7, sp, sl⟩
  have signed := CpiInvokeAuto.signedCall_of_run (call := call) hI
  let prop := CpiInvokeAuto.proposal call t
  have hcommit : ∀ x, s'.mem x = if cpiAddrWritable t.mem prop inv x then prop x else t.mem x := signed.writeback
  have hPg : inv.progKeyPtr = pp.keyPtr := (rd buf (by omega) (by omega)).trans k0
  have hPI : isProgInv (accKey s pp) t.mem inv := (isProgInv_iff_readPubkey _ t inv).mpr (hPg ▸ hk)
  have hDl : inv.dataLen = 9 := (rd (buf + 32) (by svm_frame_arith) (by svm_frame_arith)).trans k32
  have hDp : inv.dataPtr = buf + 544 := (rd (buf + 24) (by svm_frame_arith) (by svm_frame_arith)).trans k24
  have hOp : t.mem inv.dataPtr = op := by rw [hDp, hfr _ (by svm_frame_arith), kop]
  have e8 := (rd (buf + 8) (by svm_frame_arith) (by svm_frame_arith)).trans k8
  have e16 := (rd (buf + 16) (by svm_frame_arith) (by svm_frame_arith)).trans k16
  have entry : (decodeCpiMetas t.mem inv.metasPtr inv.metasLen.toNat)[1]? = some (expectedCpiMeta mkt 1 0) := by
    change (decodeCpiMetas t.mem (t.readU64 (buf + 8)) (t.readU64 (buf + 16)).toNat)[1]? = _
    rw [e8, e16, show (7 : UInt64).toNat = 7 from rfl]
    rw [decodeCpiMetas_congr (m2 := u.mem) (buf + 40) 7 (by svm_frame_arith) (fun x hx =>
      hfr x (by svm_frame_arith))]
    exact marketMeta
  have hMi : cpiMetaInfo t.mem inv 1 = some (expectedCpiInfo s (buf + 152 + 56) mkt) := by
    have hk0 : accKey t a0 = accKey s a0 := by svm_frame_close
    have hkm : accKey t mkt = accKey s mkt := by svm_frame_close
    have hne : memEq32 t.mem a0.keyPtr mkt.keyPtr = false :=
      Bool.eq_false_iff.mpr fun q => layout.dexMktKeyNe
        (hk0.symm.trans (((memEq32_iff_readPubkey t _ _).mp q).trans hkm))
    simp [cpiMetaInfo, entry, resolveCpiInfo_eq_find?, hInf, expectedCpiInfosList, expectedCpiMeta, expectedCpiInfo,
      memEq32_self, hne]
  obtain ⟨info, resolved, rights⟩ := resolveMeta (inv := inv) signed.privileges entry
  cases Option.some.inj (hMi.symm.trans resolved)
  have hOwn : memEq32 t.mem (expectedCpiInfo s (buf + 152 + 56) mkt).ownerPtr inv.progKeyPtr = true := by
    exact (memEq32_iff_readPubkey t _ _).mpr (hPg ▸ ho.trans (hO.trans hk.symm))
  have hWr (x : UInt64) (hx : x - mkt.dataPtr < s.readU64 (mkt + ABI.accDataLenOffset)) : s'.mem x = prop x := by
    rw [hcommit x, cpiAddrWritable_of_owned_data _ _ _ _ x rights.member (rights.writeAllowed rfl) hOwn
      layout.mktDlNW hx]
    rfl
  have hAmt : memReadU64 t.mem (inv.dataPtr + 1) = amt := by
    rw [hDp, memReadU64_eq_readU64, rd _ (by svm_frame_arith) (by svm_frame_arith)]
    simpa only [u64_add_assoc, UInt64.reduceAdd] using kamt
  have marketSpan : SpanValid mkt.dataPtr MktOff.size := inAccMem_sub (p := mkt) ⟨hM1, hM2⟩ (by decide)
  have ownedByte (x : Ptr) (hx : inSpan mkt.dataPtr MktOff.size x) : s'.mem x = prop x := by
    apply hWr
    rw [UInt64.lt_iff_toNat_lt, u64_sub_toNat_noWrap hx.1]
    obtain ⟨lower, upper⟩ := hx
    omega
  have keep : ∀ p, inAccMem p 8 → (∀ a ∈ [a0, mkt, a2, a3, a4, a5, a6], accSlotDisjointFrom s a p 8 ∨
      (accOwner s a ≠ accKey s pp ∧ inAccMem a 88 ∧ a.toNat + 80 ≤ p.toNat)) → s'.readU64 p = s.readU64 p := by
    intro p hp hall
    obtain ⟨hp1, hp2⟩ := hp
    refine readU64_eq_of_memEqRange (Nat.le_of_lt hp2) fun x hx => ?_
    have hx1 : STACK_MEM_HI.toNat ≤ x.toNat := by svm_frame_arith
    apply Eq.trans (sysInvokeSignedC_preserves_foreign_account_data _ _ _ _ _ _ _ _ hI x ?_)
    rotate_left
    · intro _ info member _
      change info ∈ inv.infos at member
      rw [hInf] at member
      have bound : (buf + 152).toNat + 392 ≤ STACK_MEM_HI.toNat := by svm_frame_arith
      obtain ⟨a, ha, fields, scratch⟩ := infoView (s := s) [a0, mkt, a2, a3, a4, a5, a6] _ bound member
      rw [fields]
      dsimp only [expectedCpiInfo]
      rcases hall a ha with ⟨base, len, fit, sep⟩ | ⟨foreign, valid, afterHeader⟩
      · have noWrap := u64_add_toNat_noWrap len
        refine ⟨?_, Or.inr ⟨?_, ?_, ?_, ?_, ?_⟩⟩
        all_goals first
          | apply outsideField <;> svm_frame_arith
          | apply UInt64.le_iff_toNat_le.mpr
            omega
      · have own : accOwner t a = accOwner s a := by
          obtain ⟨_, _⟩ := valid
          svm_frame_close
        obtain ⟨_, valid⟩ := valid
        refine ⟨outsideField (by svm_frame_arith) (by svm_frame_arith),
          Or.inl (Bool.eq_false_iff.mpr fun e => foreign ?_)⟩
        exact own.symm.trans (((memEq32_iff_readPubkey t _ _).mp e).trans (hPg ▸ hk))
    exact (hfr x (by omega)).trans (fr0 x fun h => h.elim (by omega) id)
  have ⟨ok, cash, front, status⟩ := hC _ _ _ _ ((hcp.trans c0) ▸ signed.success) hPI hDl hOp hMi hL
  dsimp only [expectedCpiInfo] at ok cash front status
  have field (off : UInt64) (fit : off.toNat + 8 ≤ MktOff.size.toNat) :
      s'.readU64 (mkt.dataPtr + off) = memReadU64 prop (mkt.dataPtr + off) ∧
      memReadU64 t.mem (mkt.dataPtr + off) = s.readU64 (mkt.dataPtr + off) :=
    ⟨readU64_eq_of_memEqRange (s2 := { s' with mem := prop }) (marketSpan.field_noWrap fit).2.1
      (fun x hx => ownedByte x (marketSpan.inSpanNat_sub fit hx)), (memReadU64_eq_readU64 t _).trans
      (by svm_frame_close)⟩
  rw [hAmt, (field _ fit).2] at ok cash
  rw [(field _ (by decide)).2] at front
  have vr : inAccMem receipt.dataPtr InsRecOff.size.toNat := inAccMem_sub layout.recMem (by decide)
  have vp : inAccMem pool.dataPtr InsPoolOff.size.toNat := inAccMem_sub layout.poolMem (by decide)
  refine ⟨⟨ok, (field _ fit).1.trans cash, (field _ (by decide)).1.trans front, ?_,
    keep _ (inAccMem_sub vp (by decide)) ?_, fun roff ho =>
    keep _ (inAccMem_sub vr ho) (fun a ha => Or.inl ((layout.cpiDisjRec a ha).field vr ho))⟩,
    hPI, hDl, hOp, hAmt⟩
  · refine (ownedByte _ (marketSpan.inSpanNat_sub (off := MktOff.status) (w := 1) (by decide) ?_)).trans
      (status.trans ?_)
    · exact ⟨Nat.le_refl _, Nat.lt_succ_self _⟩
    · exact (by svm_frame_close : t.readU8 (mkt.dataPtr + MktOff.status) = s.readU8 (mkt.dataPtr + MktOff.status))
  · intro a ha
    rcases cover a ha with member | ⟨rfl, foreign⟩
    · exact Or.inl (layout.cpiDisjPool a member)
    · obtain ⟨lo, hi⟩ := layout.poolMem
      exact Or.inr ⟨foreign, ⟨lo, by svm_frame_arith⟩, by svm_frame_arith⟩

private theorem cpiDepositInsurance_ok
    {pool receipt owner dex mkt srcTok mint vaultPda tokProg percProg : AccountView}
    {accs7 : Ptr} {amount : UInt64} {s s' : SvmState}
    (hSpLo : 560 < s.stackSp.toNat) (hSpHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (table : CoreAccountTable s accs7 dex mkt owner srcTok mint vaultPda tokProg)
    (hMktOwn : accOwner s mkt = accKey s percProg)
    (hMktLen : MktOff.size.toNat ≤ (s.readU64 (mkt + ABI.accDataLenOffset)).toNat)
    (hLayout : InsDepositLayoutOk s pool receipt owner dex mkt srcTok mint vaultPda tokProg percProg)
    (hCore : CoreInsDepositCpiContract (accKey s percProg) s.cpiHandler)
    (h : cpiDepositInsurance percProg accs7 amount IxOp.depositInsurance s = .ok () s') :
    credit.effects s s s' pool receipt mkt MktOff.insurance amount := by
  unfold cpiDepositInsurance at h
  svm_symexec h 8
  obtain ⟨h0, h1, h2, h3, h4, h5, h6⟩ := table
  rw [h0, h1, h2, h3, h4, h5, h6] at h
  subst hs₁
  replace h : (writeCoreCall buf percProg dex mkt owner srcTok mint vaultPda tokProg IxOp.depositInsurance amount >>=
      fun _ => sysInvokeSignedC buf (buf + 152) 7 0 0 >>= fun rc => SolanaM.require (rc == 0) rc)
      (SymExec.withStackSp s buf) = .ok () s' := by
    simpa only [writeCoreCall, coreMetas, writeMetasList, writeInfosList, bind_assoc, pure_bind, u64_add_assoc,
      UInt64.reduceAdd] using h
  have hA7 : ∀ a ∈ [dex, mkt, owner, srcTok, mint, vaultPda, tokProg], inAccMem a 88 :=
    fun a ha => inAccMem_of_slotDisj (hLayout.cpiDisjPool a ha)
  obtain ⟨u, hu, h⟩ := prepareCoreCall (by omega) (SymExec.withStackSp_stackSp s buf ▸ Nat.le_refl _) hA7 h
  exact (marketCpiEffects hLayout (fun _ h => Or.inl h) (by decide) (by omega) hu rfl (fun _ _ => rfl)
    hMktOwn hMktLen hCore (signedCall_of_checked h).run).1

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
  have signed := signedCall_of_checked h
  obtain ⟨-, -, cp5, -, m0, mw, ms, f5⟩ := writeMeta_ok_spec _ _ _ _ _ _ (by svm_frame_arith) h5
  replace f5 : memEqOutside s5.mem s₄.mem (inSpanNat (buf + 40) 10) := f5
  have infoFit : (buf + 56).toNat + 56 ≤ STACK_MEM_HI.toNat := by svm_frame_arith
  obtain ⟨-, cp6, f6, d6⟩ := writeCoreInfos (s0 := s) [pool] (buf + 56) s5 s6 infoFit
    (fun a ha => (List.mem_singleton.mp ha) ▸ hPool) (by svm_frame_close)
    ((bind_ok_iff ..).mpr ⟨(), s6, h6, rfl⟩)
  replace f6 : memEqOutside s6.mem s5.mem (inSpanNat (buf + 56) 56) := f6
  obtain ⟨-, -, cp7, -, -, k8, k16, -, -, f7⟩ := writeInstruction_ok_spec _ _ _ _ _ _ _ _ (by svm_frame_arith) h7
  replace f7 : memEqOutside s7.mem s6.mem (inSpanNat buf 40) := f7
  obtain ⟨-, cp8, f8, sd⟩ := poolSeedGroup (fun e => absurd (congrArg UInt64.toNat e)
    (by svm_frame_arith)) (by svm_frame_arith) hMk hCd ⟨by svm_frame_arith, by svm_frame_arith⟩ h8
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
    (decodeCpiInfos_congr (buf + 56) 1 (by svm_frame_arith) fun x hx => (f8 x (by svm_frame_arith)).trans
      (f7 x (by svm_frame_arith))).trans d6
  have hNot : (expectedCpiInfo s (buf + 56) pool).isSigner = false := by
    simp only [expectedCpiInfo]
    simp only [SvmState.readU8] at hNS
    simp [hNS]
  have entry : (decodeCpiMetas s8.mem (memReadU64 s8.mem (buf + 8)) (memReadU64 s8.mem (buf + 16)).toNat)[0]? =
      some (expectedCpiMeta pool 1 1) := by
    simp [hMP, hML, decodeCpiMetas, hK0, hW0, hS0, expectedCpiMeta]
  obtain ⟨info, _, rights⟩ := resolveMeta signed.privileges entry
  have member := rights.member
  change info ∈ decodeCpiInfos s8.mem (buf + 56) 1 at member
  rw [hInf] at member
  obtain rfl := List.mem_singleton.mp member
  have hSig := (rights.signer rfl).resolve_left (by simp [hNot])
  change cpiSignedBySeeds s8.mem s8.callerProgramId pool.keyPtr (buf + 128 + 80) 1 = true at hSig
  rw [← memReadU64_eq_readU64, ← memReadU64_eq_readU64,
    show buf + 128 + 88 = buf + 128 + 80 + 8 by simp only [u64_add_assoc, UInt64.reduceAdd]] at sd
  have hD := signedBySeeds_one_derive (fun e => absurd (congrArg UInt64.toNat e) (by svm_frame_arith)) sd hSig
  simp only [u64_add_0] at hs₂ hs₃ hs₄
  have ⟨hMk1, hMk2⟩ := hMk
  have ⟨hCd1, hCd2⟩ := hCd
  have ⟨hP1, hP2⟩ := hPool
  have eMk : readPubkey s7 mk = readPubkey s mk := by svm_frame_close
  have eCd : s7.readU64 cd = s.readU64 cd := by svm_frame_close
  have eDl : s7.readU64 (buf + 304) = delay := by svm_frame_close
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

/-- The module's clock read is `LeanSVM.getClockSlot`: it returns `s.slot` and only uses 40 stack bytes. -/
private theorem ins_clock {β : Type} {f : UInt64 → SolanaM β} {r : β} {s t : SvmState}
    (room : 41 ≤ s.stackSp.toNat) (run : (InsuranceModule.getClockSlot >>= f) s = .ok r t) :
    ∃ u, u.cpiHandler = s.cpiHandler ∧ SymExec.SymFrame (fun _ => False) s u ∧ StackStep s u 40 ∧
      f s.slot u = .ok r t := by
  obtain ⟨v, u, hc, hf⟩ := (bind_ok_iff ..).mp run
  obtain ⟨w, hw, hF, hS, hn⟩ := AgaveAuto.step_getClockSlot room
    ((bind_ok_iff ..).mpr ⟨v, u, ins_getClockSlot_eq v s u hc, hf⟩)
  exact ⟨w, SvmMetaPres.getClockSlot.cpiHandler hw, hF, hS, hn⟩

private theorem disjointSlotHeader {s : SvmState} {a q w : UInt64} (h : accSlotDisjointFrom s a q w.toNat) :
    SpanValid a 88 ∧ spansDisjoint a 88 q w := by
  obtain ⟨h1, -, h3, h4⟩ := h
  refine ⟨⟨h1, ?_⟩, ?_⟩ <;> simp only [spansDisjoint, UInt64.reduceToNat]
  all_goals omega

private abbrev moduleWrites (pool receipt : AccountView) (x : Ptr) :=
  inSpan receipt.dataPtr InsRecOff.size x ∨ inSpan (pool.dataPtr + InsPoolOff.totalShares) 8 x

private theorem LiquidityLayout.transport {s t : SvmState} {pool receipt dex mkt core : AccountView} {ps rs}
    (hL : LiquidityLayout s pool receipt dex mkt core ps rs) (frame : MemStackOr s t (moduleWrites pool receipt))
    (incl : ps ⊆ rs) (cover : ∀ a ∈ rs, a = pool ∨ a ∈ ps) (dexIn : dex ∈ rs) (mktIn : mkt ∈ rs) :
    LiquidityLayout t pool receipt dex mkt core ps rs ∧ accKey t core = accKey s core ∧
      (∀ a ∈ rs, WireAuto.CpiBufAuto.HdrEq s t a) ∧ AccMemUnchanged s t mkt.dataPtr MktOff.size := by
  unfold moduleWrites at frame
  have poolSpan : SpanValid pool (88 + InsPoolOff.size) := hL.poolMem
  have recSpan : SpanValid receipt.dataPtr InsRecOff.size := inAccMem_sub hL.recMem (by decide)
  have dataSpan : SpanValid pool.dataPtr InsPoolOff.size := inAccMem_sub hL.poolMem (by decide)
  have marketSpan : SpanValid (AccountView.dataPtr mkt) MktOff.size := inAccMem_sub hL.mktMem (by decide)
  have coreSpan : SpanValid core 88 := hL.percMem
  have ⟨_, _, _, _, _, _, rm, pm, cp, cr, _, _, _⟩ := hL
  have header (a) (ha : a ∈ rs) : WireAuto.CpiBufAuto.HdrEq s t a := by
    obtain ⟨hv, hd⟩ := disjointSlotHeader (w := InsRecOff.size) (hL.cpiDisjRec a ha)
    rcases cover a ha with rfl | h
    · svm_frame_close
    · have := (disjointSlotHeader (w := 8) (hL.cpiDisjPool a h)).2
      svm_frame_close
  refine ⟨{ hL with
    dexMktKeyNe := (header dex dexIn).key ▸ (header mkt mktIn).key ▸ hL.dexMktKeyNe
    mktDlNW := (header mkt mktIn).dataLen ▸ hL.mktDlNW
    cpiDisjPool := fun a ha => ?_
    cpiDisjRec := fun a ha => ?_ }, by svm_frame_close, header, by svm_frame_close⟩
  · simpa only [accSlotDisjointFrom, (header a (incl ha)).dataLen] using hL.cpiDisjPool a ha
  · simpa only [accSlotDisjointFrom, (header a ha).dataLen] using hL.cpiDisjRec a ha

private theorem depositRun {input : Ptr} {s s' : SvmState} (hSp : MathSpecs.StackRoom s 16)
    (hK : peekPoolKind input s = .ok 0 s) (h : InsuranceModule.handleDeposit input s = .ok () s') :
    (∃ (n : UInt64) (pool receipt owner dex mkt srcTok mint vaultPda tokProg percProg : AccountView)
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
        ∃ inv, s'.cpiTrace.getLast? = some inv ∧ inv.seedsLen = 0 ∧ inv.infos.length = 7)) ∧
    (672 < s.stackSp.toNat →
      (∃ (n : UInt64) (pool receipt owner dex mkt srcTok mint vaultPda tokProg percProg : AccountView)
        (ix : LeanSVM.ByteSlice) (progId : Ptr),
        parseIxOnly input s = .ok (n, pool, ix, progId) s ∧ 10 ≤ n.toNat ∧ 9 ≤ ix.len.toNat ∧
        AccountView.nextCursor pool s = .ok receipt s ∧ AccountView.nextCursor receipt s = .ok owner s ∧
        AccountView.nextCursor owner s = .ok dex s ∧ AccountView.nextCursor dex s = .ok mkt s ∧
        AccountView.nextCursor mkt s = .ok srcTok s ∧ AccountView.nextCursor srcTok s = .ok mint s ∧
        AccountView.nextCursor mint s = .ok vaultPda s ∧ AccountView.nextCursor vaultPda s = .ok tokProg s ∧
        AccountView.nextCursor tokProg s = .ok percProg s ∧ s.readU8 (owner + ABI.accIsSignerOffset) ≠ 0 ∧
        accOwner s pool = readPubkey s progId ∧
        s.readU32 (AccountView.dataPtr pool + InsPoolOff.magic) = MAGIC_INS_POOL ∧
        accKey s percProg = readPubkey s (AccountView.dataPtr pool + InsPoolOff.percolatorProg) ∧
        accKey s mkt = readPubkey s (AccountView.dataPtr pool + InsPoolOff.market) ∧
        accOwner s mkt = accKey s percProg ∧ s.readU32 (AccountView.dataPtr mkt + MktOff.magic) = MAGIC_MARKET ∧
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
            (I + F) * S' ≤ (I' + F') * S ∧ I * S' ≤ I' * S)))) ∧
      (∃ a : InsLiquidityAccounts, a.Parsed input s ∧
        (InsDepositLayoutOk s a.pool a.receipt a.owner a.dex a.market a.token a.mint a.vault a.tokenProgram a.core →
          CoreInsDepositCpiContract (accKey s a.core) s.cpiHandler →
          a.DepositPost s s' ∧
          s'.readU8 (a.market.dataPtr + MktOff.status) = s.readU8 (a.market.dataPtr + MktOff.status)))) := by
  replace h := runOfPoolKind (g := handleDepositK) hK h
  unfold InsuranceModule.handleDepositK at h
  svm_symexec h using [InsuranceModule.requireNonDup, checkInsPool]
  replace h := peel_optLoad h
  svm_symexec h using [depositNav, requireMarketId]
  -- The two mint branches rejoin at the slippage check with the minted shares and the new total.
  generalize mintTail : (fun x : UInt64 × UInt64 => (match x with | (m, n) => _ : SolanaM Unit)) = afterMint at h
  let amount := s.readU64 (ix.ptr + 1)
  let total := s₁.readU64 (pool.dataPtr + InsPoolOff.totalShares)
  let m := AccountView.dataPtr mkt
  let nav := s.readU64 (m + MktOff.insurance) + s.readU64 (m + MktOff.insFronted)
  obtain ⟨minted, newTotSh, s2, hst2, hcp2, hsl2, hF2, hMRes, h⟩ : ∃ (minted newTotal : UInt64) (u : SvmState),
      StackStep s₁ u 8 ∧ u.cpiHandler = s₁.cpiHandler ∧ u.slot = s₁.slot ∧
      memEqOutside u.mem s₁.mem (fun x => x.toNat < STACK_MEM_HI.toNat) ∧
      DepositPricing amount.toNat total.toNat nav.toNat minted.toNat newTotal.toNat ∧
      afterMint (minted, newTotal) u = .ok () s' := by
    have room := hstack.room_after (need := 8) hSp
    svm_symexec +split h
    · have ha := UInt64.lt_iff_toNat_lt.mp hreq_24
      have hm := u64_sub_toNat_noWrap (Nat.le_of_lt ha)
      refine ⟨_, _, s₁, StackStep.refl _ _, rfl, rfl, memEqOutside_refl _ _,
        Or.inl ⟨congrArg UInt64.toNat hc, ha, hm, u64_add_toNat_noWrap hadd_1, ?_⟩, h⟩
      rw [u64_add_toNat_noWrap hadd_1, hm]
      omega
    · obtain ⟨hn, hm, _, _, step, frame, _⟩ := mulDiv64_full_spec _ _ _ _ _ _ room hmulDiv_3
      exact ⟨_, _, s₂, step, (mulDiv64_preservesMeta _ _ _ _ _ _ hmulDiv_3).2.2.2.2.2.2.2,
        (mulDiv64_preservesMeta _ _ _ _ _ _ hmulDiv_3).1, frame,
        Or.inr ⟨Nat.pos_of_ne_zero fun hz => hc (UInt64.toNat_inj.mp hz), hn,
          UInt64.lt_iff_toNat_lt.mp hreq_25, hm, u64_add_toNat_noWrap hadd_1⟩, h⟩
  dsimp only [amount, total, nav, m] at hMRes
  rw [← mintTail] at h
  svm_symexec h
  generalize receiptTail : (loadU64 (AccountView.dataPtr receipt) InsRecOff.shares >>= _) = afterReceipt at h
  let r := AccountView.dataPtr receipt
  obtain ⟨sm, hsm, hcpm, hSig, hRec, h⟩ : ∃ sm : SvmState, sm.stackSp = s2.stackSp ∧
      sm.cpiHandler = s2.cpiHandler ∧ (s2.readU32 (r + InsRecOff.magic) = 0 →
        s2.readU8 (receipt + ABI.accIsSignerOffset) ≠ 0) ∧ (inAccMem r InsRecOff.size.toNat →
        SymExec.SymFrame (inSpan r InsRecOff.size) s2 sm ∧ sm.readU64 (r + InsRecOff.shares) =
          (if s2.readU32 (r + InsRecOff.magic) = 0 then 0 else s2.readU64 (r + InsRecOff.shares)) ∧
        sm.readU64 (r + InsRecOff.minShares) =
          (if s2.readU32 (r + InsRecOff.magic) = 0 then 0 else s2.readU64 (r + InsRecOff.minShares))) ∧
      afterReceipt sm = .ok () s' := by
    dsimp only [r]
    svm_symexec +split h
    · have hz : s2₂.cpiHandler = s2.cpiHandler := hs2₂ ▸ (zeroWords_metaPres _ _ _).cpiHandler (s' := s2₁) hzero
      have hsp : s2₄.stackSp.toNat = s2.stackSp.toNat := by
        unfold StackStep at hstack
        omega
      refine ⟨s2₄, UInt64.toNat_inj.mp hsp, (pubkeyCopy_meta hcopy_1).1.trans ((pubkeyCopy_meta hcopy).1.trans hz),
        fun _ => hreq_25, fun hv => ?_, h⟩
      have v : SpanValid (AccountView.dataPtr receipt) InsRecOff.size := hv
      have hz := (zeroWords_spec _ _ s2 s2₁ hv.2 hzero).2.2.2.2.2.2.2.2.1
      simp only [hc, ↓reduceIte]
      refine ⟨by svm_frame_close, ?_, ?_⟩
      · rw [← hz InsRecOff.shares (by decide)]
        svm_frame_close
      · rw [← hz InsRecOff.minShares (by decide)]
        svm_frame_close
    · exact ⟨s2, rfl, rfl, fun h0 => absurd h0 hc, fun _ => ⟨SymExec.SymFrame.refl _ _, by simp [hc]⟩, h⟩
  dsimp only [r] at hRec hSig
  rw [← receiptTail] at h
  have hNav := u64_add_toNat_noWrap hadd
  have f1 : memEqOutside s₁.mem s.mem (fun x => x.toNat < STACK_MEM_HI.toNat) := by
    svm_frame_close
  have f2 := memEqOutside_trans hF2 f1
  constructor
  · svm_symexec h using [InsuranceModule.getClockSlot, takeAllocation]
    obtain ⟨⟨⟩, sCpi, hCpi, hLog⟩ := (bind_ok_iff ..).mp h
    obtain ⟨-, rfl⟩ := SvmStep.ok.inj hLog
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
  intro hSpLo
  have hSpHi := hSp.2
  have hSpm : StackRoom sm 657 := by
    rw [StackRoom, hsm]
    unfold StackStep at hstack hst2
    omega
  have depFacts : ∀ (hL : InsDepositLayoutOk s pool receipt owner dex mkt srcTok mint vaultPda tokProg percProg)
      (_ : CoreInsDepositCpiContract (accKey s percProg) s.cpiHandler), ∃ minted newTotSh : UInt64,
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
         (I + F) * S' ≤ (I' + F') * S ∧ I * S' ≤ I' * S)) ∧
      s'.readU8 (AccountView.dataPtr mkt + MktOff.status) = s.readU8 (AccountView.dataPtr mkt + MktOff.status) := by
    intro hL hCore
    have vR : SpanValid (AccountView.dataPtr receipt) InsRecOff.size := inAccMem_sub hL.recMem (by decide)
    have vP : SpanValid (AccountView.dataPtr pool) InsPoolOff.size := inAccMem_sub hL.poolMem (by decide)
    obtain ⟨hF3, hRsh, hRmin⟩ := hRec vR
    have hMeta := mulDiv64_preservesMeta _ _ _ _ _ _ hmulDiv
    have hMS : MemStackOr s sm (fun x => inSpan (AccountView.dataPtr receipt) InsRecOff.size x ∨
        inSpan (pool.dataPtr + InsPoolOff.totalShares) 8 x) := by
      svm_frame_close
    svm_symexec h using [ins_clock, peel_accs7_alloc]
    have d := hL.poolRecDisj
    have hS0 : sm₇.readU64 (pool.dataPtr + InsPoolOff.totalShares) = newTotSh := by svm_frame_close
    have hR0 : sm₇.readU64 (AccountView.dataPtr receipt + InsRecOff.shares) =
        sm.readU64 (AccountView.dataPtr receipt + InsRecOff.shares) + minted := by svm_frame_close
    have hStart0 : sm₇.readU64 (AccountView.dataPtr receipt + InsRecOff.startSlot) = sm.slot := by svm_frame_close
    have hMin0 : sm₇.readU64 (AccountView.dataPtr receipt + InsRecOff.minShares) =
        (if sm.readU64 (AccountView.dataPtr receipt + InsRecOff.shares) == 0
         then sm.readU64 (AccountView.dataPtr receipt + InsRecOff.shares) + minted
         else if sm.readU64 (AccountView.dataPtr receipt + InsRecOff.minShares) ≤
           sm.readU64 (AccountView.dataPtr receipt + InsRecOff.shares) + minted
         then sm.readU64 (AccountView.dataPtr receipt + InsRecOff.minShares)
         else sm.readU64 (AccountView.dataPtr receipt + InsRecOff.shares) + minted) := by
      svm_frame_close
    obtain ⟨⟨⟩, sCpi, hCpi, hLog⟩ := (bind_ok_iff ..).mp h
    obtain ⟨-, hs'⟩ := SvmStep.ok.inj hLog
    have r64 (p : Ptr) : s'.readU64 p = sCpi.readU64 p := by
      rw [← hs']
      rfl
    have r8 (p : Ptr) : s'.readU8 p = sCpi.readU8 p := by
      rw [← hs']
      rfl
    have hMS8 : MemStackOr s sm₈ (fun x => inSpan (AccountView.dataPtr receipt) InsRecOff.size x ∨
        inSpan (pool.dataPtr + InsPoolOff.totalShares) 8 x) := by
      svm_frame_close
    obtain ⟨hL', e1, headers, market⟩ := LiquidityLayout.transport hL hMS8 (fun _ h => h)
      (fun _ h => Or.inr h) (by simp) (by simp)
    have mh := headers mkt (by simp)
    have marketSpan : SpanValid (AccountView.dataPtr mkt) MktOff.size := inAccMem_sub hL.mktMem (by decide)
    have hSz : StackRoom sm₈ 561 := by
      unfold StackStep at hstack
      unfold StackRoom at hSpm ⊢
      omega
    have ecp : sm₇.cpiHandler = s.cpiHandler := by
      rw [hsm₇, hsm₆, hsm₅, hsm₄, hsm₃, hsm₂]
      exact hgetClockSlot.trans (hcpm.trans (hcp2.trans hMeta.2.2.2.2.2.2.2))
    obtain ⟨hNW2, hI, hFr, hSt, hP, hR⟩ := cpiDepositInsurance_ok hSz.1 hSz.2
      hstackAlloc_3
      (mh.owner.trans (hreq_16.trans e1.symm)) (mh.dataLen ▸ hreq_17) hL' (by
        rw [e1, hstackAlloc_1, ecp]
        exact hCore) hCpi
    have hI' : (s'.readU64 (AccountView.dataPtr mkt + MktOff.insurance)).toNat =
        (s.readU64 (AccountView.dataPtr mkt + MktOff.insurance)).toNat + (s.readU64 (ix.ptr + 1)).toNat := by
      rw [r64, market.readU64 (off := MktOff.insurance) marketSpan (by decide), ← u64_add_toNat_noWrap hNW2]
      exact congrArg UInt64.toNat hI
    have hS' : (s'.readU64 (pool.dataPtr + InsPoolOff.totalShares)).toNat = newTotSh.toNat := by
      rw [r64, hP, stack_frame_readU64 (inAccMem_sub vP (by decide)) hstackAlloc_2, hS0]
    have hR' (roff : UInt64) (ho : roff.toNat + 8 ≤ InsRecOff.size.toNat) :
        s'.readU64 (AccountView.dataPtr receipt + roff) = sm₇.readU64 (AccountView.dataPtr receipt + roff) :=
      (r64 _).trans ((hR roff ho).trans (stack_frame_readU64 (inAccMem_sub vR ho) hstackAlloc_2))
    have hStart : s'.readU64 (AccountView.dataPtr receipt + InsRecOff.startSlot) = s.slot := by
      rw [hR' InsRecOff.startSlot (by decide), hStart0, hF3.slotEq, hsl2, hMeta.1]
    have hMin : s'.readU64 (AccountView.dataPtr receipt + InsRecOff.minShares) = _ :=
      (hR' InsRecOff.minShares (by decide)).trans hMin0
    rw [stack_frame_readU32 (inAccMem_sub vR (by decide)) f2, stack_frame_readU64 (inAccMem_sub vR (by decide)) f2]
      at hRsh
    rw [stack_frame_readU32 (inAccMem_sub vR (by decide)) f2, stack_frame_readU64 (inAccMem_sub vR (by decide)) f2]
      at hRmin
    rw [stack_frame_readU64 (inAccMem_sub vP (by decide)) f1, hNav] at hMRes
    have hF' : (s'.readU64 (AccountView.dataPtr mkt + MktOff.insFronted)).toNat =
        (s.readU64 (AccountView.dataPtr mkt + MktOff.insFronted)).toNat := by
      rw [r64]
      exact congrArg UInt64.toNat (hFr.trans (market.readU64 (off := MktOff.insFronted) marketSpan (by decide)).symm)
    have hSt' : s'.readU8 (AccountView.dataPtr mkt + MktOff.status) =
        s.readU8 (AccountView.dataPtr mkt + MktOff.status) :=
      (r8 _).trans (hSt.trans (market.readU8 marketSpan (by decide)).symm)
    have credited : (s'.readU64 (AccountView.dataPtr receipt + InsRecOff.shares)).toNat =
        (if s.readU32 (AccountView.dataPtr receipt + InsRecOff.magic) = 0 then 0
         else (s.readU64 (AccountView.dataPtr receipt + InsRecOff.shares)).toNat) + minted.toNat := by
      rw [hR' InsRecOff.shares (by decide), hR0, u64_add_toNat_noWrap hadd_1, hRsh]
      split <;> rfl
    refine ⟨minted, newTotSh, UInt64.lt_iff_toNat_lt.mp hreq_11, hI', hF',
      congrArg (fun x => decide (x = STATUS_RESOLVED)) hSt', hS', credited, hStart, ?_, ?_, hSt'⟩
    · rw [congrArg UInt64.toNat hMin, minShares_deposit_nat _ _ _, u64_add_toNat_noWrap hadd_1, hRsh, hRmin]
      by_cases hM0 : s.readU32 (AccountView.dataPtr receipt + InsRecOff.magic) = 0
      · simp [hM0]
      · simp [hM0]
    · rcases hMRes with ⟨hS0, hGtD, hMEq, hNTEq, hDead⟩ | ⟨hSPos, hNavPos, hMPos, hMEq, hNTEq⟩
      · refine Or.inl ⟨hS0, hGtD, hMEq, hS'.trans hNTEq, hS' ▸ hDead, ?_⟩
        rw [hS']
        omega
      · have ⟨hComb, hCash⟩ :=
          deposit_at_combined_nav_preserves_both _ _ _ (s.readU64 (ix.ptr + 1)).toNat hNavPos hSPos
        refine Or.inr ⟨hSPos, hNavPos, hMPos, hMEq, hS'.trans hNTEq, fun mfb => ?_, ?_, ?_⟩
        · simp only [hI', hF', hS', hNTEq, hMEq, hSt']
          exact InsPoolStep.deposit _ _ _ _ _ hNavPos
        · simpa only [hI', hF', hS', hNTEq, hMEq, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hComb
        · simp only [hI', hS', hNTEq, hMEq]
          exact hCash
  refine ⟨?_, ?_⟩
  · refine ⟨n, pool, receipt, owner, dex, mkt, srcTok, mint, vaultPda, tokProg, percProg, ix, progId, hparse,
      UInt64.le_iff_toNat_le.mp hreq.1, UInt64.le_iff_toNat_le.mp hreq.2, hcursor, hcursor_1, hcursor_2, hcursor_3,
      hcursor_4, hcursor_5, hcursor_6, hcursor_7, hcursor_8, hreq_3, hreq_8, hreq_10, hreq_12, hreq_14, hreq_16,
      hreq_18, fun hL hCore => ?_⟩
    obtain ⟨m, nT, ha, hb, hc, hd, he, hf, hg, hh, hi, -⟩ := depFacts hL hCore
    exact ⟨m, nT, ha, hb, hc, hd, he, hf, hg, hh, hi⟩
  · refine ⟨⟨n, pool, receipt, owner, dex, mkt, srcTok, mint, vaultPda, tokProg, percProg, ix, progId⟩,
      ⟨hparse, UInt64.le_iff_toNat_le.mp hreq.1, UInt64.le_iff_toNat_le.mp hreq.2, hcursor, hcursor_1, hcursor_2,
        hcursor_3, hcursor_4, hcursor_5, hcursor_6, hcursor_7, hcursor_8⟩, fun hL hCore => ?_⟩
    obtain ⟨_, _, _, hI', hF', _, _, hR', _, _, hM, hSt'⟩ := depFacts hL hCore
    refine ⟨?_, hSt'⟩
    unfold InsLiquidityAccounts.DepositPost
    dsimp only
    rcases hM with ⟨hz, hGt, hMEq, hNT, _, _⟩ | ⟨hPos, hNavPos, hMPos, hMEq, hNT, _⟩
    · simp only [insDepositMintNat, hz, ite_true, ← hMEq]
      exact ⟨by omega, hR', hNT, hI', hF'⟩
    · simp only [insDepositMintNat, Nat.ne_of_gt hPos, Nat.ne_of_gt hNavPos, ite_false, ← hMEq]
      exact ⟨hMPos, hR', hNT, hI', hF'⟩

/-- Successful deposit checks the live NAV and fronting cap, requires a fresh
receipt's signature, and records a successful unsigned seven-account CPI. -/
theorem compiled_deposit_pricing_and_cpi {input : Ptr} {s s' : SvmState} (hSp : MathSpecs.StackRoom s 16)
    (hK : peekPoolKind input s = .ok 0 s) (h : InsuranceModule.handleDeposit input s = .ok () s') :
    type_of% ((depositRun hSp hK h).1) := (depositRun hSp hK h).1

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
          (I + F) * S' ≤ (I' + F') * S ∧ I * S' ≤ I' * S))) :=
  ((depositRun ⟨by omega, hSpHi⟩ hK h).2 hSpLo).1

theorem depositSpec_of_run {input : Ptr} {s s' : SvmState}
    (hSpLo : 672 < s.stackSp.toNat) (hSpHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hK : peekPoolKind input s = .ok 0 s) (h : InsuranceModule.handleDeposit input s = .ok () s') :
    type_of% (((depositRun ⟨by omega, hSpHi⟩ hK h).2 hSpLo).2) :=
  ((depositRun ⟨by omega, hSpHi⟩ hK h).2 hSpLo).2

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

private theorem exitCapOfRun {β : Type} {rData : Ptr} {delay burn : UInt64} {f : UInt64 → SolanaM β} {r : β}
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
    svm_symexec hc using [ins_clock]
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

private theorem commitExitFrame {β : Type} {rData : Ptr} {delay burn cap : UInt64} {f : Unit → SolanaM β} {r : β}
    {s t : SvmState} (run : (commitExitQueue rData delay burn cap >>= f) s = .ok r t) :
    ∃ u, SymExec.SymFrame (SymExec.WSpan (rData + InsRecOff.pendingWithdrawShares) 40) s u ∧
      StackStep s u 0 ∧ u.cpiHandler = s.cpiHandler ∧
      (SpanValid rData InsRecOff.size → 0 < delay.toNat →
        u.readU64 (rData + InsRecOff.pendingWithdrawShares) =
          s.readU64 (rData + InsRecOff.pendingWithdrawShares) - burn ∧
        (s.readU64 (rData + InsRecOff.pendingWithdrawShares) - burn = 0 →
          u.readU64 (rData + InsRecOff.withdrawRequestSlot) = 0 ∧
          u.readU64 (rData + InsRecOff.withdrawUnlockSlot) = 0 ∧
          u.readU64 (rData + InsRecOff.exitCapPayout) = 0) ∧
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

private theorem readLiveCash {β : Type} {c : Bool} {p m off : Ptr} {f : UInt64 → SolanaM β} {r : β} {s s' : SvmState}
    (h : (if c = true then requireMarketId p m >>= fun _ => loadU64 m off >>= f else pure 0 >>= f) s = .ok r s') :
    (c = true → s.readU64 (p + InsPoolOff.marketId) = s.readU64 (m + MktOff.marketId)) ∧
      f (if c = true then s.readU64 (m + off) else 0) s = .ok r s' := by
  cases c
  · exact ⟨nofun, h⟩
  · simp only [↓reduceIte] at h ⊢
    obtain ⟨⟨⟩, t, hm, h2⟩ := (bind_ok_iff ..).mp h
    obtain ⟨rfl, hId⟩ := requireMarketId_ok hm
    exact ⟨fun _ => hId, SvmPeel.bind_loadU64_ok h2⟩

private theorem withdrawCooldown {s s' : SvmState} {rData : Ptr} {cd : UInt64} {f : SolanaM Unit}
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
    svm_symexec h using [ins_clock]
    refine ⟨s₁, hframe, hstack, hgetClockSlot, fun _ => ?_, h⟩
    have := UInt64.le_iff_toNat_le.mp hreq
    rwa [u64_add_toNat_noWrap hadd] at this
  · simp only [hc, ↓reduceIte] at h
    exact ⟨s, SymExec.SymFrame.refl _ _, StackStep.refl _ _, rfl,
      fun hp => absurd ((UInt64.lt_iff_toNat_lt (a := 0)).mpr hp) hc, h⟩

private theorem withdrawPost {I F S b p I' F' S' r r' : Nat} {res res' : Bool} {W : Prop} (hS : 0 < S)
    (hp : p ≤ b * I / S) (hI : I' = I - p) (hF : F' = F) (hS' : S' = S - b) (hr : res' = res) (hR : r' = r - b)
    (hW : W) : I' = I - p ∧ F' = F ∧ S' = S - b ∧ res' = res ∧ r' = r - b ∧ W ∧
      (b < S → (∀ m : Nat, InsPoolStep m (I, F, S, res) (I', F', S', res')) ∧
        I * S' ≤ I' * S ∧ (I + F) * S' ≤ (I' + F') * S) := by
  refine ⟨hI, hF, hS', hr, hR, hW, fun hb => ?_⟩
  subst I' F' S' res'
  obtain ⟨-, h1, h2⟩ := withdraw_capped_preserves_both I F S b p hS (Nat.le_of_lt hb) hp
  exact ⟨fun m => .withdraw _ _ _ _ _ _ hb hp, h1, h2⟩

private theorem readsOfMemEq {s t : SvmState} (h : t.mem = s.mem) (p : Ptr) :
    t.readU64 p = s.readU64 p ∧ t.readU8 p = s.readU8 p := by
  simp only [SvmState.readU64, SvmState.readU32, SvmState.readU8, h, and_self]

private theorem cappedPayout {a b c : UInt64} (h : (if a ≤ b then a else b) = c) :
    c.toNat ≤ a.toNat ∧ c.toNat ≤ b.toNat ∧ (b = 0xFFFFFFFFFFFFFFFF → c = a) := by
  subst c
  split <;> rename_i bound
  · exact ⟨Nat.le_refl _, UInt64.le_iff_toNat_le.mp bound, fun _ => rfl⟩
  · rw [UInt64.le_iff_toNat_le] at bound
    refine ⟨by omega, Nat.le_refl _, fun e => ?_⟩
    subst b
    exact (bound (Nat.le_of_lt_succ a.toNat_lt)).elim

private theorem withdrawLayoutAfterWrites {s t : SvmState}
    {pool receipt owner dex mkt destTok mint vaultPda tokProg percProg : AccountView}
    (hL : InsWithdrawLayoutOk s pool receipt owner dex mkt destTok mint vaultPda tokProg percProg)
    (hF : MemStackOr s t (fun x => inSpan (AccountView.dataPtr receipt) InsRecOff.size x ∨
      inSpan (AccountView.dataPtr pool + InsPoolOff.totalShares) 8 x)) :
    InsWithdrawLayoutOk t pool receipt owner dex mkt destTok mint vaultPda tokProg percProg ∧
      accKey t percProg = accKey s percProg ∧ WireAuto.CpiBufAuto.HdrEq s t mkt ∧
      AccMemUnchanged s t (AccountView.dataPtr mkt) MktOff.size := by
  obtain ⟨layout, key, hdr, market⟩ := hL.toLiquidityLayout.transport hF
    ((List.Sublist.refl _).cons pool |>.cons_cons mkt |>.cons_cons dex |>.subset)
    (by simp_all) (by simp) (by simp)
  exact ⟨⟨layout, fun e => hL.poolNotCoreOwned ((hdr pool (by simp)).owner.symm.trans (e.trans key))⟩,
    key, hdr mkt (by simp), market⟩

private def PoolWithdrawalInvocation (s : SvmState) (percProg mkt pool : AccountView) (k : UInt8) (payout : UInt64) :=
  ∃ (sCpi : SvmState) (inv : CpiInvocation),
      isProgInv (accKey s percProg) sCpi.mem inv ∧ inv.dataLen = 9 ∧ sCpi.mem inv.dataPtr = poolWithdrawOp k ∧
      memReadU64 sCpi.mem (inv.dataPtr + 1) = payout ∧ inv.seedsLen = 1 ∧
      decodeSignerSeedGroup sCpi.mem (memReadU64 sCpi.mem inv.seedsPtr) (memReadU64 sCpi.mem (inv.seedsPtr + 8)).toNat =
        some (poolSignerBytes (poolTag k) (accKey s mkt) (s.readU64 (pool.dataPtr + InsPoolOff.cooldownSlots))
          (s.readU64 (pool.dataPtr + InsPoolOff.withdrawDelaySlots)) (s.readU8 (pool.dataPtr + InsPoolOff.bump)))

private theorem signedWithdrawal {s t u : SvmState} {k : UInt8}
    {pool receipt owner dex mkt destTok mint vaultPda tokProg percProg : AccountView} {accs7 payout : UInt64}
    (hL : InsWithdrawLayoutOk s pool receipt owner dex mkt destTok mint vaultPda tokProg percProg)
    (hF : MemStackOr s t (fun x => inSpan (AccountView.dataPtr receipt) InsRecOff.size x ∨
      inSpan (AccountView.dataPtr pool + InsPoolOff.totalShares) 8 x))
    (hSp : 736 < t.stackSp.toNat) (hSp' : t.stackSp.toNat ≤ STACK_MEM_HI.toNat) (hCp : t.cpiHandler = s.cpiHandler)
    (hA : CoreAccountTable t accs7 dex mkt pool destTok mint vaultPda tokProg)
    (hMktOwn : accOwner s mkt = accKey s percProg)
    (hMktLen : MktOff.size.toNat ≤ (s.readU64 (mkt + ABI.accDataLenOffset)).toNat)
    (hCore : CoreWithdrawCpiContract (accKey s percProg) s.cpiHandler (poolWithdrawOp k) (poolCashOff k))
    (h : cpiWithdrawInsurance percProg accs7 payout (AccountView.keyPtr mkt)
      (AccountView.dataPtr pool + InsPoolOff.cooldownSlots) (AccountView.dataPtr pool + InsPoolOff.withdrawDelaySlots)
      (t.readU8 (AccountView.dataPtr pool + InsPoolOff.bump)) (poolWithdrawOp k) (poolTag k) t = .ok () u) :
    debit.effects s t u pool receipt mkt (poolCashOff k) payout ∧
    PoolWithdrawalInvocation s percProg mkt pool k payout := by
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
  obtain ⟨hL', hKc, hHm, hU⟩ := withdrawLayoutAfterWrites hL hF
  let cooldownPtr := pool.dataPtr + InsPoolOff.cooldownSlots
  let delayPtr := pool.dataPtr + InsPoolOff.withdrawDelaySlots
  let bump := t.readU8 (pool.dataPtr + InsPoolOff.bump)
  have hCdMem : inAccMem cooldownPtr 8 := inAccMem_sub hvP (by decide)
  have hDelMem : inAccMem delayPtr 8 := inAccMem_sub hvP (by decide)
  have marketOwn := hHm.owner.trans (hMktOwn.trans hKc.symm)
  have marketLen : MktOff.size.toNat ≤ (t.readU64 (mkt + ABI.accDataLenOffset)).toNat := by rwa [hHm.dataLen]
  have contract : CoreWithdrawCpiContract (accKey t percProg) t.cpiHandler (poolWithdrawOp k) (poolCashOff k) := by
    rwa [hKc, hCp]
  unfold cpiWithdrawInsurance at h
  svm_symexec h 8
  obtain ⟨h0, h1, h2, h3, h4, h5, h6⟩ := hA
  rw [h0, h1, h2, h3, h4, h5, h6] at h
  subst ht₁
  replace h : (writeCoreCall buf percProg dex mkt pool destTok mint vaultPda tokProg (poolWithdrawOp k) payout >>=
      fun _ =>
      writeInsPoolPdaSeedsD (buf + 560) (AccountView.keyPtr mkt) cooldownPtr delayPtr bump (poolTag k) >>= fun _ =>
      sysInvokeSignedC buf (buf + 152) 7 (buf + 640) 1 >>= fun rc => SolanaM.require (rc == 0) rc)
      (SymExec.withStackSp t buf) = .ok () u := by
    simpa only [writeCoreCall, coreMetas, writeMetasList, writeInfosList, bind_assoc, pure_bind, u64_add_assoc,
      UInt64.reduceAdd] using h
  have hA7 : ∀ a ∈ [dex, mkt, pool, destTok, mint, vaultPda, tokProg], inAccMem a 88 :=
    fun a ha => inAccMem_of_slotDisj (hL'.cpiDisjRec a ha)
  obtain ⟨prepared, hu, h⟩ := prepareCoreCall (by omega) (SymExec.withStackSp_stackSp t buf ▸ Nat.le_refl _) hA7 h
  obtain ⟨⟨⟩, callState, hS, h⟩ := (bind_ok_iff ..).mp h
  have hMm : inAccMem mkt (88 + MktOff.size.toNat) := hL'.mktMem
  have delayLo := hDelMem.1
  obtain ⟨sc, -, sf, sd⟩ := poolSeedGroup (fun e => absurd (congrArg UInt64.toNat e) (by svm_frame_arith))
    (by svm_frame_arith) (inAccMem_sub (off := ABI.accKeyOffset) hMm (by decide)) hCdMem
    ⟨by svm_frame_arith, hDelMem.2⟩ hS
  have hI := (signedCall_of_checked h).run
  have fr0 := hu.2.1
  obtain ⟨effects, prog, len, opEq, amount⟩ := marketCpiEffects hL'.toLiquidityLayout
    (fun a ha => by
      by_cases e : a = pool
      · exact Or.inr ⟨e, hL'.poolNotCoreOwned⟩
      · exact Or.inl (by simp_all)) (off := poolCashOff k) (poolCashOff_fit k) (by omega) hu sc
    (fun x hx => sf x (by svm_frame_arith))
    marketOwn marketLen contract hI
  have hk1 : readPubkey prepared mkt.keyPtr = accKey t mkt := stackOnly_preserves_readPubkey fr0
    (WireAuto.CpiBufAuto.inAccMem_hdr_key hMm (by omega))
  have hk2 : prepared.readU64 cooldownPtr = t.readU64 cooldownPtr :=
    stackOnly_preserves_readU64 fr0 hCdMem
  have hk3 : prepared.readU64 delayPtr = t.readU64 delayPtr :=
    stackOnly_preserves_readU64 fr0 hDelMem
  simp only [u64_add_assoc, UInt64.reduceAdd] at sd
  obtain ⟨hLe, hI, hFr, hSt, hPo, hRe⟩ := effects
  rw [← hU.readU64 hvM (poolCashOff_fit k)] at hLe hI
  rw [← hU.readU64 hvM (by decide)] at hFr
  rw [← hU.readU8 hvM (by decide)] at hSt
  refine ⟨⟨hLe, hI, hFr, hSt, hPo, hRe⟩, callState, _, hKc ▸ prog, len, opEq, amount, rfl, ?_⟩
  unfold poolSignerBytes
  rw [← hHm.key, ← e4, ← e5, ← e6, ← hk1, ← hk2, ← hk3]
  simpa only [decodeCpiInvocation, memReadU64_eq_readU64, AccountView.keyPtr, u64_add_assoc, UInt64.reduceAdd] using sd

private theorem withdrawTail {s t s' : SvmState} {k : UInt8}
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
    debit.effects s t s' pool receipt mkt (poolCashOff k) payout ∧
      (0 < payout.toNat → PoolWithdrawalInvocation s percProg mkt pool k payout) := by
  have hvR : SpanValid receipt.dataPtr InsRecOff.size := inAccMem_sub hL.recMem (by decide)
  have hvP : SpanValid pool.dataPtr InsPoolOff.size := inAccMem_sub hL.poolMem (by decide)
  have hvM : SpanValid mkt.dataPtr MktOff.size := inAccMem_sub hL.mktMem (by decide)
  by_cases hpos : payout > 0
  · rw [ite_eq_left hpos] at h
    svm_symexec h 9
    obtain ⟨accs7, u, hSpT, hCpT, hO, hAccounts, h⟩ :=
      peel_accs7_alloc (Nat.lt_of_lt_of_le (by decide) hR.1) hR.2 h
    svm_step_one h
    obtain ⟨⟨⟩, sC, hCpi, h⟩ := (bind_ok_iff ..).mp h
    svm_symexec h
    obtain ⟨⟨allowed, cash, front, status, shares, receiptEq⟩, signed⟩ := signedWithdrawal hL
      (fun x hx => (hO x (fun h => hx (Or.inl h))).trans (hF x hx))
      (hSpT ▸ Nat.lt_sub_of_add_lt (Nat.lt_of_lt_of_le (by decide) hR.1))
      (hSpT ▸ Nat.le_trans (Nat.sub_le _ _) hR.2) (hCpT.trans hCp) hAccounts
      hMktOwn hMktLen hCore hCpi
    have logEq := readsOfMemEq hlog_1
    exact ⟨⟨allowed, ((logEq _).1).trans cash, ((logEq _).1).trans front, ((logEq _).2).trans status,
      ((logEq _).1).trans (shares.trans (stack_frame_readU64 (inAccMem_sub hvP (by decide)) hO)),
      fun roff ho => ((logEq _).1).trans ((receiptEq roff ho).trans (stack_frame_readU64 (inAccMem_sub hvR ho) hO))⟩,
      fun _ => signed⟩
  · rw [ite_eq_right hpos] at h
    svm_symexec h
    have zero : payout = 0 := UInt64.toNat_inj.mp
      (Nat.eq_zero_of_not_pos (mt (UInt64.lt_iff_toNat_lt (a := 0)).mpr hpos))
    have market := (withdrawLayoutAfterWrites hL hF).2.2.2
    have logEq := readsOfMemEq hlog_1
    refine ⟨⟨zero ▸ Nat.zero_le _, ?_, ((logEq _).1).trans (market.readU64 hvM (by decide)).symm,
      ((logEq _).2).trans (market.readU8 hvM (by decide)).symm, (logEq _).1, fun _ _ => (logEq _).1⟩, ?_⟩
    · rw [zero, show debit.update _ 0 = _ from UInt64.sub_zero _, (logEq _).1,
        ← market.readU64 hvM (poolCashOff_fit k)]
    · simp [zero]

private theorem withdrawalRun {input : Ptr} {k : UInt8} {s s' : SvmState}
    {cashOff tag : UInt64} {op : UInt8} {contract : Pubkey → VerifyCpiHandler → Prop}
    (offEq : cashOff = poolCashOff k) (opEq : op = poolWithdrawOp k) (tagEq : tag = poolTag k)
    (contractEq : contract = fun pid handler => CoreWithdrawCpiContract pid handler op cashOff)
    (hSpLo : 888 < s.stackSp.toNat) (hSpHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hK : peekPoolKind input s = .ok k s) (h : InsuranceModule.handleWithdraw input s = .ok () s') :
    (∃ (n : UInt64) (pool receipt owner : AccountView) (ix : LeanSVM.ByteSlice) (progId : Ptr),
      parseIxOnly input s = .ok (n, pool, ix, progId) s ∧
      AccountView.nextCursor pool s = .ok receipt s ∧ AccountView.nextCursor receipt s = .ok owner s ∧
      s.readU8 (owner + ABI.accIsSignerOffset) ≠ 0 ∧
      (inAccMem pool (88 + InsPoolOff.size.toNat) → inAccMem receipt (88 + InsRecOff.size.toNat) →
        0 < (s.readU64 (AccountView.dataPtr pool + InsPoolOff.withdrawDelaySlots)).toNat →
        0 < (s.readU64 (ix.ptr + 1)).toNat ∧ (s.readU64 (ix.ptr + 1)).toNat ≤
          (s.readU64 (AccountView.dataPtr receipt + InsRecOff.pendingWithdrawShares)).toNat ∧
        (s.readU64 (AccountView.dataPtr receipt + InsRecOff.withdrawUnlockSlot)).toNat ≤ s.slot.toNat)) ∧
    (∃ (n : UInt64) (pool receipt owner dex mkt destTok mint vaultPda tokProg percProg : AccountView)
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
         s.readU64 (AccountView.dataPtr mkt + MktOff.marketId))) ∧
    (∃ (n : UInt64) (pool receipt owner dex mkt destTok mint vaultPda tokProg percProg : AccountView)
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
       contract (accKey s percProg) s.cpiHandler → ∃ payout : UInt64,
       let burn := (s.readU64 (ix.ptr + 1)).toNat
       let rSh  := (s.readU64 (AccountView.dataPtr receipt + InsRecOff.shares)).toNat
       let cd   := (s.readU64 (AccountView.dataPtr pool + InsPoolOff.cooldownSlots)).toNat
       let dly  := (s.readU64 (AccountView.dataPtr pool + InsPoolOff.withdrawDelaySlots)).toNat
       let xCap := (s.readU64 (AccountView.dataPtr receipt + InsRecOff.exitCapPayout)).toNat
       let pend := (s.readU64 (AccountView.dataPtr receipt + InsRecOff.pendingWithdrawShares)).toNat
       let I    := (s.readU64 (AccountView.dataPtr mkt + cashOff)).toNat
       let F    := (s.readU64 (AccountView.dataPtr mkt + MktOff.insFronted)).toNat
       let S    := (s.readU64 (AccountView.dataPtr pool + InsPoolOff.totalShares)).toNat
       let res  := decide (s.readU8 (AccountView.dataPtr mkt + MktOff.status) = STATUS_RESOLVED)
       let I'   := (s'.readU64 (AccountView.dataPtr mkt + cashOff)).toNat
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
           isProgInv (accKey s percProg) sCpi.mem inv ∧ inv.dataLen = 9 ∧
           sCpi.mem inv.dataPtr = op ∧ memReadU64 sCpi.mem (inv.dataPtr + 1) = payout ∧
           inv.seedsLen = 1 ∧
           decodeSignerSeedGroup sCpi.mem (memReadU64 sCpi.mem inv.seedsPtr)
             (memReadU64 sCpi.mem (inv.seedsPtr + 8)).toNat =
             some (u64ToLeBytes tag ++ pubkeyToBytes (accKey s mkt) ++
               u64ToLeBytes (s.readU64 (AccountView.dataPtr pool + InsPoolOff.cooldownSlots)) ++
               (if s.readU64 (AccountView.dataPtr pool + InsPoolOff.withdrawDelaySlots) = 0 then []
                else u64ToLeBytes (s.readU64 (AccountView.dataPtr pool + InsPoolOff.withdrawDelaySlots))) ++
               [s.readU8 (AccountView.dataPtr pool + InsPoolOff.bump)])) ∧ (burn < S →
         (∀ maxFrontBps : Nat, InsPoolStep maxFrontBps (I, F, S, res) (I', F', S', res')) ∧
         I * S' ≤ I' * S ∧ (I + F) * S' ≤ (I' + F') * S))) ∧
    (∃ (n : UInt64) (pool receipt owner dex mkt destTok mint vaultPda tokProg percProg : AccountView)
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
       contract (accKey s percProg) s.cpiHandler →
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
           xCap.toNat - MathSpecs.floorMulDiv burn.toNat xCap.toNat pend.toNat))) := by
  subst cashOff op tag contract
  replace h := runOfPoolKind (g := handleWithdrawK) hK h
  unfold InsuranceModule.handleWithdrawK at h
  svm_symexec h using [InsuranceModule.requireNonDup, checkInsPool]
  obtain ⟨sA, hFA, hStA, hCpA, hCdOk, h⟩ := withdrawCooldown (Nat.le_trans (by decide) (Nat.le_of_lt hSpLo)) h
  svm_symexec h using [exitCapOfRun]
  have hM : memEqOutside sA.mem s.mem (fun x => x.toNat < STACK_MEM_HI.toNat) := by svm_frame_close
  refine ⟨?_, ?_⟩
  · refine ⟨n, pool, receipt, owner, ix, progId, hparse, hcursor, hcursor_1, hreq_3, fun hPM hRM hD => ?_⟩
    have hvR : SpanValid (AccountView.dataPtr receipt) InsRecOff.size := inAccMem_sub hRM (by decide)
    have hvP : SpanValid (AccountView.dataPtr pool) InsPoolOff.size := inAccMem_sub hPM (by decide)
    simp (disch := decide) only [stackWord hvP hM, stackWord hvR hM] at hexitCapLimit_2
    obtain ⟨-, hLe, hSl, -⟩ := hexitCapLimit_2 hvR hD
    exact ⟨UInt64.lt_iff_toNat_lt.mp hreq_16, hLe, hFA.slotEq ▸ hSl⟩
  obtain ⟨hId, h⟩ := readLiveCash h
  have hM1 : memEqOutside sA₁.mem s.mem (fun x => x.toNat < STACK_MEM_HI.toNat) := by svm_frame_close
  refine ⟨?_, ?_⟩
  · refine ⟨n, pool, receipt, owner, dex, mkt, destTok, mint, vaultPda, tokProg, percProg, ix, progId, hparse,
      hcursor, hcursor_1, hcursor_2, hcursor_3, hcursor_4, hcursor_5, hcursor_6, hcursor_7, hcursor_8, hreq_9,
      fun hPM hMM hCM hMktOwn hMktLen hMktMag => ?_⟩
    have hvP : SpanValid pool.dataPtr InsPoolOff.size := inAccMem_sub hPM (by decide)
    have hvM : SpanValid (AccountView.dataPtr mkt) MktOff.size := inAccMem_sub hMM (by decide)
    have hId' := hId (by
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
      refine ⟨⟨(stack_frame_readPubkey (inAccMem_sub hMM (by decide)) hM1).trans
        (hMktOwn.trans (stack_frame_readPubkey (inAccMem_sub hCM (by decide)) hM1).symm), ?_⟩,
        (stack_frame_readU32 (inAccMem_sub hvM (by decide)) hM1).trans hMktMag⟩
      rw [stack_frame_readU64 (p := mkt + ABI.accDataLenOffset) (inAccMem_sub hMM (by decide)) hM1]
      exact UInt64.le_iff_toNat_le.mpr hMktLen)
    rwa [stack_frame_readU64 (inAccMem_sub hvP (by decide)) hM1,
      stack_frame_readU64 (inAccMem_sub hvM (by decide)) hM1] at hId'
  svm_symexec h using [commitExitFrame]
  have pre := stackOnly_of_memEqOutside hM1
  have hR6 : StackRoom sA₆ 793 := (hStA.trans hstack).room_after ⟨hSpLo, hSpHi⟩
  have hCp6 : sA₆.cpiHandler = s.cpiHandler := by
    subst_vars
    exact hcommitExitQueue.trans ((mulDiv64_preservesMeta _ _ _ _ _ _ hmulDiv).2.2.2.2.2.2.2.trans
      (hexitCapLimit.trans hCpA))
  generalize hp : (if livePayout ≤ capLimit then livePayout else capLimit) = payout at h
  obtain ⟨hPL, hPC, hPM⟩ := cappedPayout hp
  refine ⟨?_, ?_⟩
  · refine ⟨n, pool, receipt, owner, dex, mkt, destTok, mint, vaultPda, tokProg, percProg, ix, progId, hparse,
      UInt64.le_iff_toNat_le.mp hreq.1, UInt64.le_iff_toNat_le.mp hreq.2, hcursor, hcursor_1, hcursor_2, hcursor_3,
      hcursor_4, hcursor_5, hcursor_6, hcursor_7, hcursor_8, hreq_3, hreq_4, hreq_6, hreq_7, hreq_9, hreq_11, hreq_13,
      hreq_14, hreq_15, fun hMktOwn hMktLen hMktMag hL hCore => ?_⟩
    have hvR : SpanValid (AccountView.dataPtr receipt) InsRecOff.size := inAccMem_sub hL.recMem (by decide)
    have hvP : SpanValid pool.dataPtr InsPoolOff.size := inAccMem_sub hL.poolMem (by decide)
    have hvM : SpanValid (AccountView.dataPtr mkt) MktOff.size := inAccMem_sub hL.mktMem (by decide)
    have mh := stackOnly_preserves_hdr pre (WireAuto.CpiBufAuto.inAccMem.mono hL.mktMem (by decide))
    have ph := stackOnly_preserves_hdr pre hL.percMem
    rw [ite_eq_left ⟨⟨mh.owner.trans (hMktOwn.trans ph.key.symm), mh.dataLen ▸ UInt64.le_iff_toNat_le.mpr hMktLen⟩,
      (stack_frame_readU32 (inAccMem_sub hvM (by decide)) hM1).trans hMktMag⟩,
      stackWord hvM hM1 (poolCashOff_fit k)] at hmulDiv_2
    simp (disch := decide) only [stackWord hvP hM, stackWord hvR hM] at hexitCapLimit_1 hexitCapLimit_2 hCdOk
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
    obtain ⟨⟨_, cash, front, status, shares, receiptEq⟩, signed⟩ :=
      withdrawTail hL hF6 hR6 hCp6 hMktOwn hMktLen hCore h
    dsimp only [debit] at cash
    exact withdrawPost hmulDiv_1 hPI (by rw [cash, u64_sub_toNat_noWrap (Nat.le_trans hPL hLI)])
      (congrArg UInt64.toNat front) (by rw [shares, rP, u64_sub_toNat_noWrap hBS]) (by rw [status])
      (by rw [receiptEq InsRecOff.shares (by decide), rR,
        u64_sub_toNat_noWrap (UInt64.le_iff_toNat_le.mp hreq_18)]) signed
  · refine ⟨n, pool, receipt, owner, dex, mkt, destTok, mint, vaultPda, tokProg, percProg, ix, progId, hparse,
      hcursor, hcursor_1, hcursor_2, hcursor_3, hcursor_4, hcursor_5, hcursor_6, hcursor_7, hcursor_8,
      fun hMktOwn hMktLen hMktMag hL hCore hD => ?_⟩
    have hvR : SpanValid (AccountView.dataPtr receipt) InsRecOff.size := inAccMem_sub hL.recMem (by decide)
    have hvP : SpanValid pool.dataPtr InsPoolOff.size := inAccMem_sub hL.poolMem (by decide)
    have hD5 := hL.poolRecDisj
    have eD := stackWord hvP hM (off := InsPoolOff.withdrawDelaySlots) (by decide)
    have eP := stackWord hvR hM (off := InsRecOff.pendingWithdrawShares) (by decide)
    have eX := stackWord hvR hM (off := InsRecOff.exitCapPayout) (by decide)
    rw [eD] at hexitCapLimit_2 hcommitExitQueue_1
    obtain ⟨_, hLe, -, hCap⟩ := hexitCapLimit_2 hvR hD
    rw [eP] at hLe
    rw [eP, eX] at hCap
    obtain ⟨hP6, hClr, hPart⟩ := hcommitExitQueue_1 hvR hD
    have hM2 : memEqOutside sA₂.mem s.mem (fun x => x.toNat < STACK_MEM_HI.toNat) := by svm_frame_close
    have k5 (off : UInt64) (h1 : 88 ≤ off.toNat) (h2 : off.toNat + 8 ≤ 128) :
        sA₅.readU64 (AccountView.dataPtr receipt + off) = s.readU64 (AccountView.dataPtr receipt + off) := by
      svm_frame_close
    have p5 := k5 InsRecOff.pendingWithdrawShares (by decide) (by decide)
    have q5 := k5 InsRecOff.withdrawRequestSlot (by decide) (by decide)
    have u5 := k5 InsRecOff.withdrawUnlockSlot (by decide) (by decide)
    have x5 := k5 InsRecOff.exitCapPayout (by decide) (by decide)
    rw [p5] at hP6 hClr hPart
    rw [q5, u5, x5] at hPart
    have hF6 : MemStackOr s sA₆ (fun x => inSpan (AccountView.dataPtr receipt) InsRecOff.size x ∨
        inSpan (AccountView.dataPtr pool + InsPoolOff.totalShares) 8 x) := by
      svm_frame_close
    obtain ⟨⟨_, _, _, _, _, hFin⟩, _⟩ := withdrawTail hL hF6 hR6 hCp6 hMktOwn hMktLen hCore h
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

/-- Kind-generic withdraw refinement: cash bucket `poolCashOff k`, Core opcode `poolWithdrawOp k`,
PDA tag `poolTag k`. -/
theorem compiled_insWithdraw_refines_gen {input : Ptr} {k : UInt8} {s s' : SvmState}
    (hSpLo : 888 < s.stackSp.toNat) (hSpHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hK : peekPoolKind input s = .ok k s) (h : InsuranceModule.handleWithdraw input s = .ok () s') :
    type_of% ((withdrawalRun rfl rfl rfl rfl hSpLo hSpHi hK h).2.2.1) :=
  (withdrawalRun rfl rfl rfl rfl hSpLo hSpHi hK h).2.2.1

/-- The insurance withdraw handler enforces the cooldown, burns exact shares and signs a positive payout. -/
theorem compiled_insWithdraw_refines_insPoolStep {input : Ptr} {s s' : SvmState}
    (hSpLo : 888 < s.stackSp.toNat) (hSpHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hK : peekPoolKind input s = .ok 0 s) (h : InsuranceModule.handleWithdraw input s = .ok () s') :
    type_of% ((withdrawalRun (contract := CoreInsWithdrawCpiContract) poolCashOff_zero.symm
      poolWithdrawOp_zero.symm poolTag_zero.symm rfl hSpLo hSpHi hK h).2.2.1) :=
  (withdrawalRun poolCashOff_zero.symm poolWithdrawOp_zero.symm poolTag_zero.symm rfl hSpLo hSpHi hK h).2.2.1

/-- With `withdrawDelaySlots > 0`, every successful compiled withdrawal burns at most a matured queued
request: `0 < burn ≤ pendingWithdrawShares` and `withdrawUnlockSlot ≤ current slot`. -/
theorem compiled_withdraw_timer_gate {input : Ptr} {k : UInt8} {s s' : SvmState}
    (hSpLo : 888 < s.stackSp.toNat) (hSpHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hK : peekPoolKind input s = .ok k s) (h : InsuranceModule.handleWithdraw input s = .ok () s') :
    type_of% ((withdrawalRun rfl rfl rfl rfl hSpLo hSpHi hK h).1) :=
  (withdrawalRun rfl rfl rfl rfl hSpLo hSpHi hK h).1

/-- **Queued-withdraw consumption (Issue #55 #2).** With `withdrawDelaySlots > 0`, a successful compiled
withdrawal against a live market consumes exactly the burned shares of the matured request:
`pending' = pending - burn` with `burn ≤ pending`. A fully consumed request clears its request slot, unlock slot
and exit cap, while a partial one keeps both slots and shrinks the cap by the burned slice
`⌊burn * exitCap / pending⌋`.
Holds for both pool kinds under the Agave layout and the key-resolved Core withdraw contract. -/
theorem compiled_withdraw_consumes_pending {input : Ptr} {k : UInt8} {s s' : SvmState}
    (hSpLo : 888 < s.stackSp.toNat) (hSpHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hK : peekPoolKind input s = .ok k s) (h : InsuranceModule.handleWithdraw input s = .ok () s') :
    type_of% ((withdrawalRun rfl rfl rfl rfl hSpLo hSpHi hK h).2.2.2) :=
  (withdrawalRun rfl rfl rfl rfl hSpLo hSpHi hK h).2.2.2

/-- **Buffer pool withdraw** (`poolKind = 1`): the same compiled `handleWithdraw` runs the same queued-withdraw
timer and `exitCapPayout` cap against `mkt.buffer`, pays `payout ≤ mkt.buffer` and, for `payout > 0`, PDA-signs
Core `IxOp.withdrawBuffer` (Op 25) with seeds `["buf_pool", mkt, cooldown, (delay if ≠ 0), bump]`. The `"buf_pool"`
tag is disjoint from `"ins_pool"`. -/
theorem compiled_buffer_pool_withdraw_cpi_op25 {input : Ptr} {s s' : SvmState}
    (hSpLo : 888 < s.stackSp.toNat) (hSpHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hK : peekPoolKind input s = .ok 1 s) (h : InsuranceModule.handleWithdraw input s = .ok () s') :
    (type_of% ((withdrawalRun (contract := fun pid cpi => CoreWithdrawCpiContract pid cpi IxOp.withdrawBuffer
      MktOff.buffer) poolCashOff_one.symm poolWithdrawOp_one.symm poolTag_one.symm rfl hSpLo hSpHi hK h).2.2.1)) ∧
      TAG_BUF_POOL ≠ TAG_INS_POOL ∧
      (type_of% (compiled_withdraw_timer_gate hSpLo hSpHi hK h)) :=
  ⟨(withdrawalRun poolCashOff_one.symm poolWithdrawOp_one.symm poolTag_one.symm rfl hSpLo hSpHi hK h).2.2.1,
    by decide, compiled_withdraw_timer_gate hSpLo hSpHi hK h⟩

/-- **`Withdraw` reincarnation guard.** Whenever the market account is a LIVE Core market (owned by the pool's
Core program, full size, `Market` magic), a successful withdrawal proves `pool.marketId = mkt.marketId`. A closed
(0-byte) market is still accepted with `I = 0`, so LPs can always burn worthless shares. -/
theorem compiled_withdraw_live_binds_marketId {input : Ptr} {k : UInt8} {s s' : SvmState}
    (hSpLo : 888 < s.stackSp.toNat) (hSpHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hK : peekPoolKind input s = .ok k s) (h : InsuranceModule.handleWithdraw input s = .ok () s') :
    type_of% ((withdrawalRun rfl rfl rfl rfl hSpLo hSpHi hK h).2.1) :=
  (withdrawalRun rfl rfl rfl rfl hSpLo hSpHi hK h).2.1

/-- Live combined NAV `I + F` of the market at request time (`0` if the market is closed or foreign). -/
private theorem requestNavOfRun {c : Bool} {pData mData : Ptr} {f : UInt64 → SolanaM Unit} {s s' : SvmState}
    (h : (if c = true then requireMarketId pData mData >>= fun _ => requestNav 0 mData >>= f else pure 0 >>= f) s =
      .ok () s') :
    ∃ nav : UInt64, (nav.toNat = 0 ∨ nav.toNat = (s.readU64 (mData + MktOff.insurance)).toNat +
      (s.readU64 (mData + MktOff.insFronted)).toNat) ∧ f nav s = .ok () s' := by
  cases c
  · exact ⟨0, Or.inl rfl, h⟩
  · simp only [ite_true, requestNav, beq_self_eq_true, bind_assoc] at h
    svm_symexec h using [requireMarketId]
    exact ⟨_, Or.inr (u64_add_toNat_noWrap hadd), h⟩

/-- `RequestWithdraw` verifies the owner signature, takes `0 < req ≤ shares` with no request pending, binds
`mkt` to the pool, records `pending = req`, `requestSlot = slot`, `unlock = slot + delay` and the exit cap
`floor(req * nav / totalShares)` for some `nav ≤ I + F`. Shares stay at risk (`totalShares`/`shares` untouched). -/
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
  replace h := runOfPoolKind (g := handleRequestWithdrawK) hK h
  unfold InsuranceModule.handleRequestWithdrawK at h
  svm_symexec h using [checkInsPool]
  obtain ⟨nav, hNav, h⟩ := requestNavOfRun h
  have hRoom : MathSpecs.StackRoom s 8 := ⟨by omega, hSpHi⟩
  svm_symexec h using [ins_clock]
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
  svm_symexec h using [ins_clock]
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
  replace h := runOfPoolKind (g := handleDepositK) hK h
  unfold InsuranceModule.handleDepositK at h
  svm_symexec h using [InsuranceModule.requireNonDup, checkInsPool]
  replace h := peel_optLoad h
  svm_symexec h using [requireMarketId]
  exact ⟨n, pool, receipt, owner, dex, mkt, ix, progId, hparse, hcursor, hcursor_1, hcursor_2, hcursor_3, hreq_14,
    hreq_18, hreq_19⟩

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
  replace h := runOfPoolKind (g := handleRequestWithdrawK) hK h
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
  | snoc _ hStep ih =>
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

/-- A live Core market preserves resolved status and clears outstanding fronting on resolution.
Unauthorized cash movements preserve total backing and respect the market's fronting cap.
The withdrawal arm requires the insurance authority to sign. -/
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

private theorem singleTo {m : Nat} {a b : Nat × Nat × Nat × Bool} (b' : Nat × Nat × Nat × Bool)
    (h : InsPoolStep m a b) (e : b = b') : InsPoolTrace m a b' :=
  e ▸ .single h

private theorem donateTo {m I F S I' : Nat} {r : Bool} (h : I ≤ I') :
    InsPoolTrace m (I, F, S, r) (I', F, S, r) :=
  singleTo _ (.donate I F S (I' - I) r) (by rw [Nat.add_sub_cancel' h])

private theorem repayTo {m I F S F' : Nat} {r : Bool} (hF : F' ≤ F) :
    InsPoolTrace m (I, F, S, r) (I + (F - F'), F', S, r) :=
  singleTo _ (.repay I F S (F - F') r (Nat.sub_le F F')) (by rw [Nat.sub_sub_self hF])

private theorem frontTo {m I F S I' F' : Nat} (hI : I' ≤ I) (hSum : I' + F' = I + F)
    (hCap : F' * BPS_DEN.toNat ≤ (I' + F') * m) : InsPoolTrace m (I, F, S, false) (I', F', S, false) := by
  have hF : F + (I - I') = F' := by omega
  refine singleTo _ (.fronting I F S (I - I') (Nat.sub_le I I') ?_) (by rw [Nat.sub_sub_self hI, hF])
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
    exact .trans (.single (.resolveSweep _ _ _ _)) (donateTo (hRes hSt2 hAuthNZ))
  have hSt1 : acctMktStatus m1 ≠ STATUS_RESOLVED := fun h1 => hSt2 (hResMono h1)
  rw [decide_eq_false hSt1, decide_eq_false hSt2]
  rcases hNonRes hSt2 with ⟨hSumLe, ⟨hILe, hFLe⟩ | ⟨hSumEq, hCap⟩⟩
  · exact .trans (repayTo hFLe) (donateTo (by omega))
  by_cases hI2Le : (acctMktInsurance m2).toNat ≤ (acctMktInsurance m1).toNat
  · exact frontTo hI2Le hSumEq hCap
  · exact .trans (repayTo (by omega)) (donateTo (by omega))

private abbrev poolState (s : SvmState) (market pool : AccountView) :=
  ((s.readU64 (market.dataPtr + MktOff.insurance)).toNat, (s.readU64 (market.dataPtr + MktOff.insFronted)).toNat,
    (s.readU64 (pool.dataPtr + InsPoolOff.totalShares)).toNat, decide (s.readU8 (market.dataPtr + MktOff.status) =
      STATUS_RESOLVED))

inductive CombinedInsStep (percProgId poolKey : Pubkey) (maxFrontBps : Nat) :
    (Nat × Nat × Nat × Bool) → (Nat × Nat × Nat × Bool) → Prop
  | modDeposit {input : Ptr} {s s' : SvmState} {a : InsLiquidityAccounts}
      (room : 672 < s.stackSp.toNat) (hi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
      (kind : peekPoolKind input s = .ok 0 s) (run : handleDeposit input s = .ok () s') (parse : a.Parsed input s)
      (pool : accKey s a.pool = poolKey) (core : accKey s a.core = percProgId)
      (init : 0 < (s.readU64 (a.pool.dataPtr + InsPoolOff.totalShares)).toNat)
      (layout : InsDepositLayoutOk s a.pool a.receipt a.owner a.dex a.market a.token a.mint a.vault
        a.tokenProgram a.core)
      (contract : CoreInsDepositCpiContract percProgId s.cpiHandler) :
      CombinedInsStep percProgId poolKey maxFrontBps (poolState s a.market a.pool) (poolState s' a.market a.pool)
  | modWithdraw {input : Ptr} {s s' : SvmState} {a : InsLiquidityAccounts}
      (room : 888 < s.stackSp.toNat) (hi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
      (kind : peekPoolKind input s = .ok 0 s) (run : handleWithdraw input s = .ok () s') (parse : a.Parsed input s)
      (pool : accKey s a.pool = poolKey) (core : accKey s a.core = percProgId) (own : accOwner s a.market = percProgId)
      (len : MktOff.size.toNat ≤ (s.readU64 (a.market + ABI.accDataLenOffset)).toNat)
      (magic : s.readU32 (a.market.dataPtr + MktOff.magic) = MAGIC_MARKET)
      (burn : (s.readU64 (a.ix.ptr + 1)).toNat < (s.readU64 (a.pool.dataPtr + InsPoolOff.totalShares)).toNat)
      (layout : InsWithdrawLayoutOk s a.pool a.receipt a.owner a.dex a.market a.token a.mint a.vault
        a.tokenProgram a.core) (contract : CoreInsWithdrawCpiContract percProgId s.cpiHandler) :
      CombinedInsStep percProgId poolKey maxFrontBps (poolState s a.market a.pool) (poolState s' a.market a.pool)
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
abbrev CombinedInsTrace (percProgId poolKey : Pubkey) (maxFrontBps : Nat) :
    (Nat × Nat × Nat × Bool) → (Nat × Nat × Nat × Bool) → Prop := Star (CombinedInsStep percProgId poolKey maxFrontBps)

/-- Each interleaved step refines to a pool trace. -/
theorem combinedInsStep_refines_insPoolTrace
    {percProgId poolKey : Pubkey} {maxFrontBps : Nat} {st1 st2 : Nat × Nat × Nat × Bool}
    (hStep : CombinedInsStep percProgId poolKey maxFrontBps st1 st2)
    (hPreResF : st1.2.2.2 = true → st1.2.1 = 0) :
    InsPoolTrace maxFrontBps st1 st2 := by
  cases hStep with
  | @modDeposit input s post a room hi kind run parse _ core init layout contract =>
    obtain ⟨b, hb, h⟩ := depositSpec_of_run room hi kind run
    cases parse.unique hb
    subst core
    obtain ⟨postFacts, status⟩ := h layout contract
    obtain ⟨pos, _, shares, cash, front⟩ := postFacts
    simp only [insDepositMintNat, Nat.ne_of_gt init, ite_false] at pos shares
    split at pos
    · contradiction
    · rename_i nav
      simp only [nav, ite_false] at shares
      unfold poolState
      rw [cash, front, shares, status]
      exact .single (.deposit _ _ _ _ _ (Nat.pos_of_ne_zero nav))
  | @modWithdraw input s post a room hi kind run parse _ core own len magic burn layout contract =>
    obtain ⟨n, pool, r, o, d, m, t, q, v, tp, c, ix, pid, hp, hn, hl, h1, h2, h3, h4, h5, h6, h7, h8, h9,
      _, _, _, _, _, _, _, _, _, ref⟩ := compiled_insWithdraw_refines_insPoolStep room hi kind run
    let b : InsLiquidityAccounts := ⟨n, pool, r, o, d, m, t, q, v, tp, c, ix, pid⟩
    have hb : b.Parsed input s := ⟨hp, hn, hl, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
    have same := parse.unique hb
    subst a
    subst core
    obtain ⟨_, facts⟩ := ref own len magic layout contract
    exact .single ((facts.2.2.2.2.2.2.2.2.2.2.2.2.2 burn).1 maxFrontBps)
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
  | refl => exact Star.refl _
  | @snoc st1 st2 _ hSt ih =>
    exact InsPoolTrace.trans ih
      (combinedInsStep_refines_insPoolTrace hSt (fun hR => insPoolTrace_res_implies_f_zero ih hPreResF hR))

end Percolator.Verify.TypedInsuranceSpecs
