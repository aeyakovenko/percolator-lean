import Percolator.Audit.ExitStep
import Percolator.Reward.Proofs.RewardHelpers
import LeanSVM.Verify.HandlerGuard
import LeanSVM.Verify.Hygiene

/-!
# Percolator.Audit.ExitStepRewardCommit

Exact guard and effect of Reward Op 3 `SettleEpoch` on an epoch with no bids, with the lemmas that turn the
handler's one-byte and word stores into that effect on the committed accounts.
-/

set_option autoImplicit false

namespace Percolator.Audit

open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.HandlerContract
open LeanSVM.Verify.ConstructiveChainAuto LeanSVM.Verify.TxForward
open LeanSVM.Verify.TxCommitFrame LeanSVM.Verify.VerifiedHandler LeanSVM.Verify.DoStep
open LeanSVM.Verify.CheckedDispatch (bind_ok)
open LeanSVM.AccountView (dataPtr keyPtr ownerPtr)
open LeanSVM.Verify.HandlerContract.Contract (Words words writeWords)
open Percolator.RewardModule Percolator.Reward.Audit

/-- Exact Op 3 guard on an epoch with no bids. Slots: config, epoch, authority, escrow, mint, token program. -/
def RwSettleZeroEnabled (x : Query.Inputs (Fin 6)) (c : Chain) : Prop :=
  x.writable 0 = true ∧ x.writable 1 = true ∧
  (x.acct 0).owner = x.pid ∧ (x.acct 0).data.size = 408 ∧ rewMagic (x.acct 0).data = MAGIC_REWARD ∧
  (x.acct 1).owner = x.pid ∧ (x.acct 1).data.size = 112 ∧ epMagic (x.acct 1).data = MAGIC_EPOCH ∧
  epCfg (x.acct 1).data = x.key 0 ∧
  0 < rewActiveQuote (x.acct 0).data ∧ x.key 1 = rewActiveEpochAcc (x.acct 0).data ∧
  epSettled (x.acct 1).data = 0 ∧ epEndSlot (x.acct 1).data ≤ c.slot ∧
  x.key 3 = rewTargetEscrow (x.acct 0).data ∧ x.key 4 = rewTargetMint (x.acct 0).data ∧
  x.key 5 = rewTargetTokProg (x.acct 0).data ∧
  (rewRolloverQuote (x.acct 0).data).toNat + (epQuotePot (x.acct 1).data).toNat < 2 ^ 64

/-- Reserve rate after an epoch with no bids: halved, floored at `MIN_RATE_E6`. -/
def rwZeroRate (prev : UInt64) : UInt64 :=
  if prev >>> 1 < MIN_RATE_E6 then MIN_RATE_E6 else prev >>> 1

/-- Config words written by a zero-bid settle: the whole pot rolls over, lifetime counters are rewritten. -/
def rwZeroCfgWords (d0 d1 : ByteArray) : Words :=
  [(RewOff.activeQuote, 0),
   (RewOff.rolloverQuote, rewRolloverQuote d0 + epQuotePot d1),
   (RewOff.pendingClaims, rewPendingClaims d0),
   (RewOff.totalQuoteSpent, byteArrayReadU64 d0 RewOff.totalQuoteSpent.toNat),
   (RewOff.totalTargetBurned, byteArrayReadU64 d0 RewOff.totalTargetBurned.toNat),
   (RewOff.reserveRateE6, rwZeroRate (byteArrayReadU64 d0 RewOff.reserveRateE6.toNat))]

/-- Exact zero-bid settle effect: mark the epoch settled with `quotePaid = 0`, then write the config words. -/
def rwSettleZeroContract (x : Query.Inputs (Fin 6)) : Contract :=
  .seq (.store (x.key 1) EpochOff.settled.toNat [1])
    (.seq (words (x.key 1) [(EpochOff.quotePaid, 0)])
      (words (x.key 0) (rwZeroCfgWords (x.acct 0).data (x.acct 1).data)))

theorem rw_bind_assoc {α β γ : Type} (m : SolanaM α) (f : α → SolanaM β) (g : β → SolanaM γ) :
    (m >>= f) >>= g = m >>= fun a => f a >>= g := by
  funext s
  show SolanaM.bind (SolanaM.bind m f) g s = SolanaM.bind m (fun a => SolanaM.bind (f a) g) s
  unfold SolanaM.bind
  cases m s
  all_goals rfl

theorem rw_zero_rate (prev q v : UInt64) (s : SvmState) :
    nextReserveRateU64 prev q 0 v s = .ok (rwZeroRate prev) s := by
  have h1 : ¬ (((0 : UInt64) >= v && (0 : UInt64) > 0 && q > 0) = true) := by
    simp
  have h2 : ¬ (((0 : UInt64) > 0 && (0 : UInt64) >= (v + 3) >>> 2) = true) := by
    simp
  unfold nextReserveRateU64
  dsimp only
  rw [ite_eq_right h1, ite_eq_right h2]
  rfl

def rwPatchWords (d : ByteArray) : Words → ByteArray
  | [] => d
  | (off, v) :: rest => rwPatchWords (patch d off.toNat (u64ToLeBytes v)) rest

theorem rw_store_apply (db : Pubkey → ChainAcct) (k : Pubkey) (off : Nat) (bytes : List UInt8) :
    (Contract.store k off bytes).apply db = replaceData db k (patch (db k).data off bytes) := by
  funext x
  by_cases e : x = k
  all_goals simp [Contract.apply, replaceData, e]

theorem rw_replace_replace (db : Pubkey → ChainAcct) (k : Pubkey) (d e : ByteArray) :
    replaceData (replaceData db k d) k e = replaceData db k e := by
  funext x
  by_cases h : x = k
  all_goals simp [replaceData, h]

theorem rw_words_apply (k : Pubkey) (fs : Words) (db : Pubkey → ChainAcct) :
    (words k fs).apply db = replaceData db k (rwPatchWords (db k).data fs) := by
  induction fs generalizing db with
  | nil =>
    funext x
    by_cases e : x = k
    all_goals simp [words, Contract.apply, replaceData, rwPatchWords, e]
  | cons f tail ih =>
    obtain ⟨off, v⟩ := f
    change (words k tail).apply ((Contract.store k off.toNat (u64ToLeBytes v)).apply db) = _
    rw [ih, rw_store_apply, rw_replace_replace]
    simp [replaceData, rwPatchWords]

/-- One in-bounds `u64` store is one `patch` of the account bytes. -/
theorem rw_data_u64 {u : SvmState} {p off v : UInt64} {n : Nat}
    (span : STACK_MEM_HI.toNat ≤ p.toNat ∧ p.toNat + n < 2 ^ 64) (fit : off.toNat + 8 ≤ n) :
    readByteArray (u.writeU64 (p + off) v) p n = patch (readByteArray u p n) off.toNat (u64ToLeBytes v) := by
  have safe : (p + off).toNat + 8 ≤ 2 ^ 64 := by
    rw [u64_add_toNat_noWrap (by omega)]
    omega
  have run := HandlerContract.patch_eq (pre := u) (post := u.writeU64 (p + off) v) (data := readByteArray u p n)
    (p := p) (off := off) (width := 8) (bytes := u64ToLeBytes v) (by rwa [readByteArray_size])
    (by rwa [readByteArray_size])
    (fun j hj => (byteArrayRead_readByteArray _ _ _ _ (by rwa [readByteArray_size] at hj)).symm)
    (fun x hx => mem_writeU64_outside_span u _ x v safe (fun h => hx (.inr h)))
    ((memReadBytes_8_eq_u64ToLeBytes ..).trans (congrArg u64ToLeBytes (readU64_writeU64_same' ..)))
  rwa [readByteArray_size] at run

theorem rw_data_words {p : UInt64} {n : Nat} (span : STACK_MEM_HI.toNat ≤ p.toNat ∧ p.toNat + n < 2 ^ 64)
    (fs : Words) (fits : Contract.Fits n fs) (u : SvmState) :
    readByteArray (writeWords p u fs) p n = rwPatchWords (readByteArray u p n) fs := by
  induction fs generalizing u with
  | nil => rfl
  | cons f tail ih =>
    obtain ⟨off, v⟩ := f
    change readByteArray (writeWords p (u.writeU64 (p + off) v) tail) p n = _
    rw [ih (fun _ h => fits _ (List.mem_cons_of_mem _ h)), rw_data_u64 span (fits _ List.mem_cons_self)]
    rfl

variable {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {pid : Pubkey}

/-- Two separate account slots with known post bytes, and no other account write, realize both replacements. -/
theorem rw_encode_two {b : TxSlotBundle c ms sg ix pid ms.length} {i j : Fin ms.length} {post : SvmState}
    (hi : b.nonDup i = true) (hj : b.nonDup j = true) (ne : i ≠ j) {dI dJ : ByteArray}
    (mem : MemStackOr b.sPre post (dirtyData b [i, j]))
    (sameI : readByteArray post (b.dataPtr i) (b.acct i).data.size = dI)
    (sameJ : readByteArray post (b.dataPtr j) (b.acct j).data.size = dJ) :
    Contract.Encodes c ⟨pid, ms, sg⟩
      (replaceData (replaceData c.acctOrEmpty (b.key i) dI) (b.key j) dJ) post := by
  intro q hq _ _ full
  let all := canonical b.hB pid
  let k : Fin ms.length := ⟨q, hq⟩
  have nd : all.nonDup k = true := by simp [all, canonical, k, full]
  have frame : MemStackOr all.sPre post (dirtyData all [i, j]) := mem.weaken fun _ hit => by
    obtain ⟨m, hm, hnd, span⟩ := hit
    exact ⟨m, hm, by simp [all, canonical, b.hNonDup m hnd], span⟩
  have hdr := all.hdr_unchanged_of_inDirtyDataSlots frame nd
  have key : (all.acct k).key = all.key k := by
    unfold TxSlotBundle.acct Chain.acctOrEmpty
    cases h : c.accts (all.key k) with
    | none => rfl
    | some a => exact c.keysConsistent _ _ h
  obtain ⟨_, owner, len, lo, hiw⟩ := all.slot_hdr_info_of_unchanged nd hdr
  have lim := (all.slot_info nd).2.1
  have valid : SpanValid (all.slotPtr k) 88 := by
    have h88 : (88 : UInt64).toNat = 88 := rfl
    exact ⟨Nat.le_trans (by decide) lo, by omega⟩
  have lam := (hdr.readU64 valid (by decide : ABI.accLamportsOffset.toNat + 8 ≤ _)).symm.trans
    (all.slot_info nd).2.2.2.2.2.1
  have raw : readChainAcctFromSlot post (all.key k) (all.slotPtr k) (all.acct k).executable =
      { all.acct k with data := readByteArray post (all.dataPtr k) (all.acct k).data.size } := by
    unfold readChainAcctFromSlot
    unfold accOwner at owner
    rw [owner, lam, len, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
    dsimp only
    rw [key]
    rfl
  change readChainAcctFromSlot post (all.key k) (all.slotPtr k) (all.acct k).executable =
    replaceData (replaceData c.acctOrEmpty (b.key i) dI) (b.key j) dJ (b.key k)
  rw [raw]
  have other : ∀ m : Fin ms.length, b.nonDup m = true → k ≠ m → b.key k ≠ b.key m := fun m hm nm e =>
    nm (Fin.ext (txAccSpecs_nonDup_unique c ms sg k.isLt m.isLt (all.hNonDup k nd) (b.hNonDup m hm) e))
  have keyNe : b.key i ≠ b.key j := fun e => ne (Fin.ext
    (txAccSpecs_nonDup_unique c ms sg i.isLt j.isLt (b.hNonDup i hi) (b.hNonDup j hj) e))
  by_cases ej : k = j
  · rw [ej]
    change { b.acct j with data := readByteArray post (b.dataPtr j) (b.acct j).data.size } = _
    rw [sameJ]
    simp [replaceData, keyNe.symm, TxSlotBundle.acct]
  by_cases ei : k = i
  · rw [ei]
    change { b.acct i with data := readByteArray post (b.dataPtr i) (b.acct i).data.size } = _
    rw [sameI]
    simp [replaceData, keyNe, TxSlotBundle.acct]
  have clean := (all.slot_unchanged_of_memStackOr
    (frame.weaken fun _ => all.inDirtyDataSlots_sub_inDirtySlots) nd
    (by simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false, not_or]
        exact ⟨fun e => ei (Fin.ext e), fun e => ej (Fin.ext e)⟩)).2
  have big := (all.slot_info nd).1
  have same : readByteArray post (all.dataPtr k) (all.acct k).data.size = (all.acct k).data := by
    apply byteArray_ext_of_read_eq (readByteArray_size _ _ _)
    intro m hm
    rw [readByteArray_size] at hm
    have acc : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
    have dp : (dataPtr (all.slotPtr k)).toNat = (all.slotPtr k).toNat + 88 :=
      u64_add_toNat_noWrap (by change _ + 88 < _
                               omega)
    have dp' : (all.dataPtr k).toNat = (all.slotPtr k).toNat + 88 := dp
    rw [byteArrayRead_readByteArray _ _ _ _ hm, ← (all.slot_info nd).2.2.2.2.2.2.2.2.2 m hm]
    symm
    apply clean
    unfold inSpan
    rw [u64_add_ofNat_toNat_noWrap (by omega), UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
    omega
  rw [same]
  simp [replaceData, other i hi ei, other j hj ej, all, TxSlotBundle.acct]
  rfl

open Lean Elab Command in
#eval show CommandElabM Unit from
  liftTermElabM (LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Audit.")

end Percolator.Audit
