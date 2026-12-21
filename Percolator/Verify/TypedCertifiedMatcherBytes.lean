/-
  Percolator.Verify.TypedCertifiedMatcherBytes (`lean-svm#127`):
  Kernel-checked backend & facts-as-data compiler-to-ELF-bytes verification on a REAL Percolator ELF —
  `Percolator.Matcher` (`build/matcher.so`, `12,176` B, `.text`: `11,840` B, `.rodata`: `0` B,
  `1,480` sBPF v3 instructions / `1,773` `Insn` incl. labels, 12 helpers, 4-deep call stack,
  FIPS 180-4 SHA-256 `70b2b05b3b5290f209f510105d405728abdfdaf50d9ab7bd76181e1f2aa5c009`).

  All backend & facts-as-data compiler certificates are 100% kernel-checked with zero proof holes,
  ZERO `computeRegFacts`, ZERO `computeNarrowFacts`, ZERO custom axioms (strictly
  `[propext, Classical.choice, Quot.sound]`):
  - `LowerProgramReplay .cursorScratch` (1,469 lowering nodes, 4,172 regFacts, 3,694 narrowFacts)
  - `OptProgramReplay` (144 optimization pass steps across entry + 12 helpers)
  - `MachineReplay` (exact sBPF v3 emission + frame checks across all 1,773 `Insn`)
  - `ElfReplay` (`readback_universal` over all 11,840 `.text` bytes in 12,176-byte ELF)
  - `SHA256Trace` (191 FIPS 180-4 compression blocks pinning `70b2b05b...`)
  - `SpillProgCert` + `CursorReplayBundle` (frame-layout + whole-program spill-reachability)
  - `HostSafeCert.checkHostSafePure` (0 syscalls, 0 CPI, 0 Clock, 0 heap alloc)
  - 4 of 6 `NamedFrontendTcb` fields (`monoTrackable`, `srcBumpReady`, `extraSyscalls`,
    `errNonZero`) discharged unconditionally in the kernel — leaving ONLY the minimal 2-field
    `MatcherFrontendTcb` (`sourceCorrespondence` + `boundaryAddrs`) as conditional hypotheses
    for `ChainRefines`.

  Documented upstream limitations observed on real `Percolator.Matcher` (`lean-svm@2db81bbf`):
  1. `DataLenBoundsVC` (`lean-svm#136`, `LeanSVM/Compiler/DataLenBoundsVC.lean`):
     `synthDataLenBoundsCert` returns `none` and `checkDataLenBounds` rejects
     `Percolator.Matcher`: while `DataLenBoundsVC.lean` supports `.stackPtr`, `.stackAddr`,
     and checked helper-argument propagation, `Percolator.Matcher` hits the combination of
     runtime `skipAccounts` (`fn_0_`) / `nextCursor` (`fn_1_`) loop pointer tracking
     (`PtrKind` only tracks static `slotBase (slot : Nat)` up to fixed `minSlots`, joining
     distinct slots to `.unknown`), dynamic loop-indexed offsets (`d + i * 8`,
     `d + 16 + i * 16`), and unspecified helper contracts across its 12 helper calls.
  2. `SpillCertSynth` (`lean-svm#110`, `LeanSVM/Compiler/SpillTransfer.lean:1642-1645`):
     On `lean-svm@2db81bbf`, `CertDump` fails on `copyAllowedMarketsLoop` (`fn_11_`) block 5
     because `spillBinTransfer .add64 (.callerBox _ n .hdrSafe)` does not accept `.ixBound`.
     A 1-entry sound witness refinement in `SpillCert3.lean:561` (`fn_11_` blk 5 reg 13 weakened
     under `SpillVal.le` from `.ixBound 36 1 0 56` to `.range 0 56`) closes `checkSpillProgFrame`
     without weakening soundness (and is fixed upstream in `lean-svm@5734faf`).
-/
import Percolator.Matcher
import Percolator.Matchers.Proofs.CertBytes.FullCert
import LeanSVM.Compiler.SourceSimKit
import LeanSVM.Verify.Hygiene

set_option autoImplicit false

namespace Percolator.Verify.TypedCertifiedMatcherBytes

open LeanSVM SBPF Verify Compiler LowerSource LowerSemantics LowerCertificate LowerProgramReplay
open LowerObservation LowerReachEndToEnd ExecutionContract ProgramRefinement Proofs
open EntrypointSemantics StrictElfDischargeCursor SourceSimKit CertificateSHA256 LeanSVM.Svm
open Percolator Percolator.Matcher Percolator.Matchers.Proofs.CertBytes

/-! ## 1. Pinned ELF Identity & Alloc-Free / Zero-Extern Certificate Facts -/

/-- Exact SHA-256 hash and byte geometry of real compiled `Percolator.Matcher` (`build/matcher.so`). -/
def matcherExpectedSha256Hex : String :=
  "70b2b05b3b5290f209f510105d405728abdfdaf50d9ab7bd76181e1f2aa5c009"

theorem matcher_elf_sha256_pinned :
    fullCert.elfBytes.size = 12176 ∧
    toHex fullCert.elfSha256 = matcherExpectedSha256Hex ∧
    fullCert.elfReplay.textChunk.bytes.size = 11840 ∧
    fullCert.optReplay.optProg.rodata = ByteArray.empty :=
  ⟨fullCert.hSize, fullCert.hHex, by decide +kernel, rfl⟩

theorem matcher_no_alloc_or_clock :
    (checkNoAllocOrClockWith fullCert.lowerReplay.regFacts.cert fullCert.lowerReplay.ctx &&
      fullCert.cursorBundle.loads.allowedStackLoadNodes.isEmpty &&
      fullCert.cursorBundle.loads.allowedStackShaNodes.isEmpty) = true := by
  decide +kernel

theorem matcher_mono_no_stack_alloc :
    monoProgHasNoStackAlloc fullCert.lowerReplay.monoProg = true := by
  decide +kernel

theorem matcher_no_extra_syscalls :
    fullCert.cursorBundle.loads.extraSyscallSyms = [] :=
  rfl

theorem matcher_no_extern_nodes :
    checkNoExternNodes fullCert.lowerReplay.ctx = true := by
  decide +kernel

/-! ## 2. Unconditional Non-Zero Error Proof on `Percolator.Matcher.dispatch` -/

private def ErrNonZero {α : Type} (m : SolanaM α) : Prop :=
  ∀ (s : SvmState) (e : UInt64) (p : SvmState), m s = .err e p → e ≠ 0

private theorem errNonZero_pure {α : Type} (a : α) : ErrNonZero (pure a) := by
  intro _ _ _ h
  cases h

private theorem errNonZero_fail {α : Type} {err : UInt64} (hNz : err ≠ 0) :
    ErrNonZero (SolanaM.fail err : SolanaM α) := by
  intro _ _ _ h
  cases h
  exact hNz

private theorem errNonZero_require {c : Bool} {err : UInt64} (hNz : err ≠ 0) :
    ErrNonZero (SolanaM.require c err) := by
  intro s e p h
  unfold SolanaM.require at h
  split at h
  · cases h
  · cases h
    exact hNz

private theorem errNonZero_bind {α β : Type} {m : SolanaM α} {f : α → SolanaM β}
    (hm : ErrNonZero m) (hf : ∀ a, ErrNonZero (f a)) : ErrNonZero (m >>= f) := by
  intro s e p h
  change SolanaM.bind m f s = .err e p at h
  unfold SolanaM.bind at h
  cases hm' : m s with
  | ok a s1 =>
    rw [hm'] at h
    exact hf a s1 e p h
  | err e1 s1 =>
    rw [hm'] at h
    cases h
    exact hm s e p hm'

private theorem errNonZero_ite {α : Type} {c : Prop} [Decidable c] {t f : SolanaM α}
    (ht : ErrNonZero t) (hf : ErrNonZero f) : ErrNonZero (if c then t else f) := by
  split
  · exact ht
  · exact hf

private theorem errNonZero_dite {α : Type} {c : Prop} [Decidable c]
    {t : c → SolanaM α} {f : ¬ c → SolanaM α}
    (ht : ∀ h, ErrNonZero (t h)) (hf : ∀ h, ErrNonZero (f h)) :
    ErrNonZero (if h : c then t h else f h) := by
  split
  · next h => exact ht h
  · next h => exact hf h

private theorem errNonZero_rawLoadU8 (p : Ptr) : ErrNonZero (rawLoadU8 p) := by
  intro _ _ _ h
  cases h

private theorem errNonZero_rawLoadU32 (p : Ptr) : ErrNonZero (rawLoadU32 p) := by
  intro _ _ _ h
  cases h

private theorem errNonZero_rawLoadU64 (p : Ptr) : ErrNonZero (rawLoadU64 p) := by
  intro _ _ _ h
  cases h

private theorem errNonZero_rawStoreU8 (p : Ptr) (v : UInt8) : ErrNonZero (rawStoreU8 p v) := by
  intro _ _ _ h
  cases h

private theorem errNonZero_rawStoreU32 (p : Ptr) (v : UInt32) : ErrNonZero (rawStoreU32 p v) := by
  intro _ _ _ h
  cases h

private theorem errNonZero_rawStoreU64 (p : Ptr) (v : UInt64) : ErrNonZero (rawStoreU64 p v) := by
  intro _ _ _ h
  cases h

private theorem enzB {α β : Type} {m : SolanaM α} {f : α → SolanaM β}
    (hm : ErrNonZero m) (hf : ∀ a, ErrNonZero (f a)) : ErrNonZero (m >>= f) :=
  errNonZero_bind hm hf

private theorem enzR {c : Bool} {err : UInt64} (hNz : err ≠ 0) :
    ErrNonZero (SolanaM.require c err) :=
  errNonZero_require hNz

private theorem enzU8 (b o : Ptr) : ErrNonZero (loadU8 b o) := errNonZero_rawLoadU8 _
private theorem enzU32 (b o : Ptr) : ErrNonZero (loadU32 b o) := errNonZero_rawLoadU32 _
private theorem enzU64 (b o : Ptr) : ErrNonZero (loadU64 b o) := errNonZero_rawLoadU64 _
private theorem enzS8 (b o : Ptr) (v : UInt8) : ErrNonZero (storeU8 b o v) := errNonZero_rawStoreU8 _ _
private theorem enzS32 (b o : Ptr) (v : UInt32) : ErrNonZero (storeU32 b o v) := errNonZero_rawStoreU32 _ _
private theorem enzS64 (b o : Ptr) (v : UInt64) : ErrNonZero (storeU64 b o v) := errNonZero_rawStoreU64 _ _
private theorem enzFlag (p : Ptr) :
    ErrNonZero (rawLoadU8 p >>= fun b => pure (b != 0)) :=
  enzB (errNonZero_rawLoadU8 _) fun _ => errNonZero_pure _

private theorem errNonZero_nextCursor (acc : AccountView) : ErrNonZero (AccountView.nextCursor acc) := by
  unfold AccountView.nextCursor
  exact errNonZero_bind (errNonZero_rawLoadU8 _) fun _ =>
    errNonZero_ite
      (errNonZero_bind (errNonZero_rawLoadU64 _) fun _ => errNonZero_pure _)
      (errNonZero_pure _)

private theorem errNonZero_skipAccounts_aux (n : Nat) :
    ∀ (cur count : UInt64), count.toNat = n →
      ErrNonZero (LeanSVM.Input.skipAccounts cur count) := by
  induction n with
  | zero =>
    intro cur count hN
    have h0 : count = 0 := UInt64.toNat_inj.mp hN
    subst h0
    rw [LeanSVM.Input.skipAccounts, dite_eq_left rfl]
    exact errNonZero_pure _
  | succ m ih =>
    intro cur count hN
    have hNe : ¬ (count = 0) := by
      intro h0
      rw [h0] at hN
      exact Nat.noConfusion hN
    rw [LeanSVM.Input.skipAccounts, dite_eq_right hNe]
    have h1 : (1 : UInt64).toNat = 1 := rfl
    have hSub : (count - 1).toNat = m := by
      rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega)), hN, h1]
      omega
    exact errNonZero_bind (errNonZero_nextCursor _) fun next => ih next (count - 1) hSub

private theorem errNonZero_skipAccounts (cur count : UInt64) :
    ErrNonZero (LeanSVM.Input.skipAccounts cur count) :=
  errNonZero_skipAccounts_aux count.toNat cur count rfl

private theorem errNonZero_parseIxOnly (input : Ptr) : ErrNonZero (LeanSVM.Input.parseIxOnly input) := by
  unfold LeanSVM.Input.parseIxOnly LeanSVM.Input.numAccounts
  exact errNonZero_bind (errNonZero_rawLoadU64 _) fun _ =>
    errNonZero_bind (errNonZero_skipAccounts _ _) fun _ =>
      errNonZero_bind (errNonZero_rawLoadU64 _) fun _ => errNonZero_pure _

private theorem errNonZero_parse2 (input : Ptr) : ErrNonZero (LeanSVM.Input.parse2 input) := by
  unfold LeanSVM.Input.parse2 LeanSVM.Input.numAccounts
  exact errNonZero_bind (errNonZero_rawLoadU64 _) fun _ =>
    errNonZero_bind (errNonZero_require (by decide)) fun _ =>
      errNonZero_bind (errNonZero_nextCursor _) fun _ =>
        errNonZero_bind (errNonZero_nextCursor _) fun _ =>
          errNonZero_bind (errNonZero_skipAccounts _ _) fun _ =>
            errNonZero_bind (errNonZero_rawLoadU64 _) fun _ => errNonZero_pure _

private theorem errNonZero_requireNonDup (acc : AccountView) {err : UInt64} (hNz : err ≠ 0) :
    ErrNonZero (AccountView.requireNonDup acc err) := by
  unfold AccountView.requireNonDup
  exact errNonZero_bind (errNonZero_rawLoadU8 _) fun _ => errNonZero_require hNz

private theorem errNonZero_parseStrict2 (input : Ptr) {dupErr : UInt64} (hNz : dupErr ≠ 0) :
    ErrNonZero (LeanSVM.Input.parseStrict2 input dupErr) := by
  unfold LeanSVM.Input.parseStrict2
  exact errNonZero_bind (errNonZero_parse2 _) fun _ =>
    errNonZero_bind (errNonZero_requireNonDup _ hNz) fun _ =>
      errNonZero_bind (errNonZero_requireNonDup _ hNz) fun _ => errNonZero_pure _

private theorem errNonZero_pubkeyEq (a b : Ptr) : ErrNonZero (pubkeyEq a b) := by
  unfold pubkeyEq
  exact errNonZero_bind (errNonZero_rawLoadU64 _) fun _ =>
    errNonZero_bind (errNonZero_rawLoadU64 _) fun _ =>
      errNonZero_ite (errNonZero_pure _)
        (errNonZero_bind (errNonZero_rawLoadU64 _) fun _ =>
          errNonZero_bind (errNonZero_rawLoadU64 _) fun _ =>
            errNonZero_ite (errNonZero_pure _)
              (errNonZero_bind (errNonZero_rawLoadU64 _) fun _ =>
                errNonZero_bind (errNonZero_rawLoadU64 _) fun _ =>
                  errNonZero_ite (errNonZero_pure _)
                    (errNonZero_bind (errNonZero_rawLoadU64 _) fun _ =>
                      errNonZero_bind (errNonZero_rawLoadU64 _) fun _ => errNonZero_pure _)))

private theorem errNonZero_pubkeyCopy (dst src : Ptr) : ErrNonZero (pubkeyCopy dst src) := by
  unfold pubkeyCopy
  exact errNonZero_bind (errNonZero_rawLoadU64 _) fun _ =>
    errNonZero_bind (errNonZero_rawStoreU64 _ _) fun _ =>
      errNonZero_bind (errNonZero_rawLoadU64 _) fun _ =>
        errNonZero_bind (errNonZero_rawStoreU64 _ _) fun _ =>
          errNonZero_bind (errNonZero_rawLoadU64 _) fun _ =>
            errNonZero_bind (errNonZero_rawStoreU64 _ _) fun _ =>
              errNonZero_bind (errNonZero_rawLoadU64 _) fun _ => errNonZero_rawStoreU64 _ _

private theorem errNonZero_zeroWords_aux (n : Nat) :
    ∀ (base off nWords : UInt64), nWords.toNat = n →
      ErrNonZero (LeanSVM.CPI.zeroWords base off nWords) := by
  induction n with
  | zero =>
    intro base off nw hN
    have h0 : nw = 0 := UInt64.toNat_inj.mp hN
    subst h0
    rw [LeanSVM.CPI.zeroWords, dite_eq_left (by decide)]
    exact errNonZero_pure _
  | succ m ih =>
    intro base off nw hN
    have hNe : ¬ (nw == 0) = true := by
      intro h
      have h0 : nw = 0 := beq_iff_eq.mp h
      rw [h0] at hN
      exact Nat.noConfusion hN
    rw [LeanSVM.CPI.zeroWords, dite_eq_right hNe]
    have h1 : (1 : UInt64).toNat = 1 := rfl
    have hSub : (nw - 1).toNat = m := by
      rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega)), hN, h1]
      omega
    exact enzB (enzS64 _ _ _) fun _ => ih base (off + 8) (nw - 1) hSub

private theorem errNonZero_zeroWords (base off nWords : UInt64) :
    ErrNonZero (LeanSVM.CPI.zeroWords base off nWords) :=
  errNonZero_zeroWords_aux nWords.toNat base off nWords rfl

private theorem errNonZero_checkedAdd64 (a b : UInt64) : ErrNonZero (checkedAdd64 a b) := by
  unfold checkedAdd64
  exact errNonZero_bind (errNonZero_require (by decide)) fun _ => errNonZero_pure _

private theorem errNonZero_mulDiv64 (a b denom : UInt64) :
    ErrNonZero (LeanSVM.Math.mulDiv64 a b denom) := by
  intro s e p h
  rw [LeanSVM.Math.mulDiv64_eval] at h
  split at h
  · cases h
  · cases h
    decide

private theorem errNonZero_copyAllowedMarketsLoop_aux (n : Nat) :
    ∀ (dst src i count : UInt64), count.toNat - i.toNat = n →
      ErrNonZero (copyAllowedMarketsLoop dst src i count) := by
  induction n with
  | zero =>
    intro dst src i count hN
    have hNotLt : ¬ (i < count) := by
      intro hlt
      have := UInt64.lt_iff_toNat_lt.mp hlt
      omega
    rw [copyAllowedMarketsLoop, dite_eq_right hNotLt]
    exact errNonZero_pure _
  | succ m ih =>
    intro dst src i count hN
    have hLt : i < count := UInt64.lt_iff_toNat_lt.mpr (by omega)
    rw [copyAllowedMarketsLoop, dite_eq_left hLt]
    have hNext : count.toNat - (i + 1).toNat = m := by
      have h1 : (1 : UInt64).toNat = 1 := rfl
      have hAdd : (i + 1).toNat = i.toNat + 1 := by
        rw [UInt64.toNat_add, h1, Nat.mod_eq_of_lt (by have := count.toNat_lt
                                                       omega)]
      omega
    exact enzB (enzU64 _ _) fun _ => enzB (enzR (by decide)) fun _ =>
      enzB (enzS64 _ _ _) fun _ => ih dst src (i + 1) count hNext

private theorem errNonZero_copyAllowedMarketsLoop (dst src i count : UInt64) :
    ErrNonZero (copyAllowedMarketsLoop dst src i count) :=
  errNonZero_copyAllowedMarketsLoop_aux (count.toNat - i.toNat) dst src i count rfl

private theorem errNonZero_checkMarketAllowedLoop_aux (n : Nat) :
    ∀ (d mid i count : UInt64), count.toNat - i.toNat = n →
      ErrNonZero (checkMarketAllowedLoop d mid i count) := by
  induction n with
  | zero =>
    intro d mid i count hN
    have hNotLt : ¬ (i < count) := by
      intro hlt
      have := UInt64.lt_iff_toNat_lt.mp hlt
      omega
    rw [checkMarketAllowedLoop, dite_eq_right hNotLt]
    exact errNonZero_fail (by decide)
  | succ m ih =>
    intro d mid i count hN
    have hLt : i < count := UInt64.lt_iff_toNat_lt.mpr (by omega)
    rw [checkMarketAllowedLoop, dite_eq_left hLt]
    have hNext : count.toNat - (i + 1).toNat = m := by
      have h1 : (1 : UInt64).toNat = 1 := rfl
      have hAdd : (i + 1).toNat = i.toNat + 1 := by
        rw [UInt64.toNat_add, h1, Nat.mod_eq_of_lt (by have := count.toNat_lt
                                                       omega)]
      omega
    exact enzB (enzU64 _ _) fun _ =>
      errNonZero_ite (errNonZero_pure _) (ih d mid (i + 1) count hNext)

private theorem errNonZero_checkMarketAllowedLoop (d mid i count : UInt64) :
    ErrNonZero (checkMarketAllowedLoop d mid i count) :=
  errNonZero_checkMarketAllowedLoop_aux (count.toNat - i.toNat) d mid i count rfl

private theorem errNonZero_scanBatchNotionals_aux (n : Nat) :
    ∀ (ixPtr i k maxFill : UInt64) (buy sell : Notional), k.toNat - i.toNat = n →
      ErrNonZero (scanBatchNotionals ixPtr i k maxFill buy sell) := by
  induction n with
  | zero =>
    intro ixPtr i k maxFill buy sell hN
    have hNotLt : ¬ (i < k) := by
      intro hlt
      have := UInt64.lt_iff_toNat_lt.mp hlt
      omega
    rw [scanBatchNotionals, dite_eq_right hNotLt]
    exact errNonZero_pure _
  | succ m ih =>
    intro ixPtr i k maxFill buy sell hN
    have hLt : i < k := UInt64.lt_iff_toNat_lt.mpr (by omega)
    rw [scanBatchNotionals, dite_eq_left hLt]
    have hNext : k.toNat - (i + 1).toNat = m := by
      have h1 : (1 : UInt64).toNat = 1 := rfl
      have hAdd : (i + 1).toNat = i.toNat + 1 := by
        rw [UInt64.toNat_add, h1, Nat.mod_eq_of_lt (by have := k.toNat_lt
                                                       omega)]
      omega
    exact enzB (enzU8 _ _) fun _ => enzB (enzU8 _ _) fun _ =>
      enzB (enzU64 _ _) fun _ => enzB (enzU64 _ _) fun _ =>
        enzB (enzR (by decide)) fun _ =>
          errNonZero_ite (ih ixPtr (i + 1) k maxFill _ _ hNext)
            (ih ixPtr (i + 1) k maxFill _ _ hNext)

private theorem errNonZero_scanBatchNotionals (ixPtr i k maxFill : UInt64)
    (buy sell : Notional) : ErrNonZero (scanBatchNotionals ixPtr i k maxFill buy sell) :=
  errNonZero_scanBatchNotionals_aux (k.toNat - i.toNat) ixPtr i k maxFill buy sell rfl

private theorem errNonZero_quoteBatchOffersLoop_aux (n : Nat) :
    ∀ (d ixPtr buyHalfSp sellHalfSp maxFill nAllowed i k : UInt64), k.toNat - i.toNat = n →
      ErrNonZero (quoteBatchOffersLoop d ixPtr buyHalfSp sellHalfSp maxFill nAllowed i k) := by
  induction n with
  | zero =>
    intro d ixPtr buyHalfSp sellHalfSp maxFill nAllowed i k hN
    have hNotLt : ¬ (i < k) := by
      intro hlt
      have := UInt64.lt_iff_toNat_lt.mp hlt
      omega
    rw [quoteBatchOffersLoop, dite_eq_right hNotLt]
    exact errNonZero_pure _
  | succ m ih =>
    intro d ixPtr buyHalfSp sellHalfSp maxFill nAllowed i k hN
    have hLt : i < k := UInt64.lt_iff_toNat_lt.mpr (by omega)
    rw [quoteBatchOffersLoop, dite_eq_left hLt]
    have hNext : k.toNat - (i + 1).toNat = m := by
      have h1 : (1 : UInt64).toNat = 1 := rfl
      have hAdd : (i + 1).toNat = i.toNat + 1 := by
        rw [UInt64.toNat_add, h1, Nat.mod_eq_of_lt (by have := k.toNat_lt
                                                       omega)]
      omega
    exact enzB (enzU8 _ _) fun _ => enzB (enzU8 _ _) fun _ => enzB (enzU8 _ _) fun _ =>
      enzB (enzU64 _ _) fun _ => enzB (enzU64 _ _) fun _ => enzB (enzU64 _ _) fun _ =>
        enzB (enzU64 _ _) fun _ => enzB (enzR (by decide)) fun _ =>
          enzB (enzR (by decide)) fun _ => enzB (errNonZero_checkMarketAllowedLoop _ _ _ _) fun _ =>
            enzB (enzU64 _ _) fun _ => enzB (errNonZero_mulDiv64 _ _ _) fun _ =>
              enzB (errNonZero_checkedAdd64 _ _) fun _ => enzB (errNonZero_mulDiv64 _ _ _) fun _ =>
                errNonZero_ite
                  (enzB (errNonZero_checkedAdd64 _ _) fun _ => enzB (enzS64 _ _ _) fun _ =>
                    enzB (enzS64 _ _ _) fun _ =>
                      ih d ixPtr buyHalfSp sellHalfSp maxFill nAllowed (i + 1) k hNext)
                  (enzB (errNonZero_pure _) fun _ => enzB (enzS64 _ _ _) fun _ =>
                    enzB (enzS64 _ _ _) fun _ =>
                      ih d ixPtr buyHalfSp sellHalfSp maxFill nAllowed (i + 1) k hNext)

private theorem errNonZero_quoteBatchOffersLoop
    (d ixPtr buyHalfSp sellHalfSp maxFill nAllowed i k : UInt64) :
    ErrNonZero (quoteBatchOffersLoop d ixPtr buyHalfSp sellHalfSp maxFill nAllowed i k) :=
  errNonZero_quoteBatchOffersLoop_aux (k.toNat - i.toNat)
    d ixPtr buyHalfSp sellHalfSp maxFill nAllowed i k rfl

private theorem errNonZero_handleInitPropAmm (input : Ptr) :
    ErrNonZero (handleInitPropAmm input) := by
  unfold handleInitPropAmm AccountView.isSigner AccountView.isWritable AccountView.dataLen
  exact enzB (errNonZero_parseStrict2 _ (by decide)) fun _ =>
    enzB (enzR (by decide)) fun _ => enzB (enzFlag _) fun _ => enzB (enzR (by decide)) fun _ =>
      enzB (enzFlag _) fun _ => enzB (enzR (by decide)) fun _ => enzB (enzFlag _) fun _ =>
        enzB (enzR (by decide)) fun _ => enzB (errNonZero_pubkeyEq _ _) fun _ =>
          enzB (enzR (by decide)) fun _ => enzB (errNonZero_rawLoadU64 _) fun _ =>
            enzB (enzR (by decide)) fun _ => enzB (enzU32 _ _) fun _ =>
              enzB (enzR (by decide)) fun _ => enzB (enzU8 _ _) fun _ => enzB (enzU8 _ _) fun _ =>
                enzB (enzU64 _ _) fun _ => enzB (enzU64 _ _) fun _ => enzB (enzU64 _ _) fun _ =>
                  enzB (enzR (by decide)) fun _ => enzB (enzR (by decide)) fun _ =>
                    enzB (errNonZero_zeroWords _ _ _) fun _ => enzB (enzS32 _ _ _) fun _ =>
                      enzB (enzS32 _ _ _) fun _ => enzB (errNonZero_pubkeyCopy _ _) fun _ =>
                        enzB (enzS64 _ _ _) fun _ => enzB (enzS64 _ _ _) fun _ =>
                          enzB (enzS64 _ _ _) fun _ => enzB (enzS8 _ _ _) fun _ =>
                            enzB (enzS8 _ _ _) fun _ => errNonZero_copyAllowedMarketsLoop _ _ _ _

private theorem errNonZero_handleUpdatePropAmm (input : Ptr) :
    ErrNonZero (handleUpdatePropAmm input) := by
  unfold handleUpdatePropAmm AccountView.isSigner AccountView.isWritable AccountView.dataLen
  exact enzB (errNonZero_parseStrict2 _ (by decide)) fun _ =>
    enzB (enzR (by decide)) fun _ => enzB (enzFlag _) fun _ => enzB (enzR (by decide)) fun _ =>
      enzB (enzFlag _) fun _ => enzB (enzR (by decide)) fun _ =>
        enzB (errNonZero_pubkeyEq _ _) fun _ => enzB (enzR (by decide)) fun _ =>
          enzB (errNonZero_rawLoadU64 _) fun _ => enzB (enzR (by decide)) fun _ =>
            enzB (enzU32 _ _) fun _ => enzB (enzR (by decide)) fun _ =>
              enzB (errNonZero_pubkeyEq _ _) fun _ => enzB (enzR (by decide)) fun _ =>
                enzB (enzU8 _ _) fun _ => enzB (enzU64 _ _) fun _ => enzB (enzU64 _ _) fun _ =>
                  enzB (enzU64 _ _) fun _ => enzB (enzR (by decide)) fun _ =>
                    enzB (enzS8 _ _ _) fun _ => enzB (enzS64 _ _ _) fun _ =>
                      enzB (enzS64 _ _ _) fun _ => enzS64 _ _ _

private theorem errNonZero_handlePropAmmQuote (input : Ptr) :
    ErrNonZero (handlePropAmmQuote input) := by
  unfold handlePropAmmQuote AccountView.isWritable AccountView.dataLen
  exact enzB (errNonZero_parseIxOnly _) fun _ => enzB (enzR (by decide)) fun _ =>
    enzB (errNonZero_requireNonDup _ (by decide)) fun _ => enzB (enzFlag _) fun _ =>
      enzB (enzR (by decide)) fun _ => enzB (errNonZero_pubkeyEq _ _) fun _ =>
        enzB (enzR (by decide)) fun _ => enzB (errNonZero_rawLoadU64 _) fun _ =>
          enzB (enzR (by decide)) fun _ => enzB (enzU32 _ _) fun _ =>
            enzB (enzR (by decide)) fun _ => enzB (enzU8 _ _) fun _ =>
              enzB (enzR (by decide)) fun _ => enzB (enzU8 _ _) fun _ =>
                enzB (enzR (by decide)) fun _ => enzB (enzU8 _ _) fun _ =>
                  enzB (enzR (by decide)) fun _ => enzB (enzU64 _ _) fun _ =>
                    enzB (enzU64 _ _) fun _ => enzB (enzR (by decide)) fun _ =>
                      enzB (enzU64 _ _) fun _ =>
                        errNonZero_ite
                          (enzB (errNonZero_pure _) fun _ =>
                            enzB (errNonZero_quoteBatchOffersLoop _ _ _ _ _ _ _ _) fun _ =>
                              enzB (enzS32 _ _ _) fun _ => enzB (enzS32 _ _ _) fun _ =>
                                enzS64 _ _ _)
                          (enzB (errNonZero_scanBatchNotionals _ _ _ _ _ _) fun _ =>
                            enzB (errNonZero_pure _) fun _ =>
                              enzB (errNonZero_quoteBatchOffersLoop _ _ _ _ _ _ _ _) fun _ =>
                                enzB (enzS32 _ _ _) fun _ => enzB (enzS32 _ _ _) fun _ =>
                                  enzS64 _ _ _)

/-- Every error path in `Percolator.Matcher.dispatch` returns a strictly non-zero Solana error code. -/
theorem matcher_dispatch_err_nonZero (input : Ptr) (s : SvmState) (errCode : UInt64)
    (post : SvmState) (hErr : Percolator.Matcher.dispatch input s = .err errCode post) :
    errCode ≠ 0 := by
  have h : ErrNonZero (Percolator.Matcher.dispatch input) := by
    unfold Percolator.Matcher.dispatch
    exact enzB (errNonZero_parseIxOnly _) fun _ =>
      enzB (enzR (by decide)) fun _ =>
        enzB (enzU8 _ _) fun _ =>
          errNonZero_ite (errNonZero_handleInitPropAmm _)
            (errNonZero_ite (errNonZero_handleUpdatePropAmm _)
              (errNonZero_ite (errNonZero_handlePropAmmQuote _) (errNonZero_fail (by decide))))
  exact h s errCode post hErr

/-! ## 3. Minimal 2-Field `MatcherFrontendTcb` & Conditional `ChainRefines` Theorem -/

/-- Minimal remaining frontend TCB for real 12,176-byte `Percolator.Matcher`.
    All 4 other obligations of `NamedFrontendTcb` (`monoTrackable`, `srcBumpReady`,
    `extraSyscalls`, `errNonZero`) are 100% discharged in the Lean kernel above. -/
structure MatcherFrontendTcb : Prop where
  sourceCorrespondence :
    SourceCorrespondenceOn (fun x s => RuntimeInputContract x s ∧ x.initStackSp = sbpfInitStackSp)
      Percolator.Matcher.dispatch fullCert.lowerReplay.monoProg fullCert.lowerReplay.rodata
  boundaryAddrs :
    ∀ (x : Input) (s : SvmState),
      RuntimeInputContract x s → x.initStackSp = sbpfInitStackSp →
      ∀ st, MonoStepStar fullCert.lowerReplay.monoProg fullCert.lowerReplay.rodata
        (MonoState.init fullCert.lowerReplay.monoProg x) st →
      BoundaryAddrsInAccountMem fullCert.cursorBundle.loads fullCert.lowerReplay.ctx x st

/-- Construct the full `NamedFrontendTcb` from the minimal 2-field `MatcherFrontendTcb`,
    automatically closing `monoTrackable`, `srcBumpReady`, `extraSyscalls`, and `errNonZero`. -/
theorem matcher_namedFrontendTcb (hTcb : MatcherFrontendTcb) :
    NamedFrontendTcb fullCert Percolator.Matcher.dispatch :=
  { sourceCorrespondence := hTcb.sourceCorrespondence
    monoTrackable := fun h => Bool.noConfusion (h.symm.trans matcher_no_alloc_or_clock)
    srcBumpReady := fun h => Bool.noConfusion (h.symm.trans matcher_mono_no_stack_alloc)
    boundaryAddrs := hTcb.boundaryAddrs
    extraSyscalls := fun h => absurd matcher_no_extra_syscalls h
    errNonZero := fun _ s errCode post _ _ hErr =>
      matcher_dispatch_err_nonZero ACC_MEM_LO s errCode post hErr }

/-- **Headline `ChainRefines` Theorem for Real `Percolator.Matcher` (`build/matcher.so`)**:
    Conditional on `hTcb : MatcherFrontendTcb` (2 frontend obligations, with all 4 remaining
    `NamedFrontendTcb` fields and all backend/facts certificates kernel-closed), every
    serialized Agave transaction on `Percolator.Matcher.dispatch` (both succeeding `ok` and
    rejecting `err` runs) refines verbatim to raw sBPF v3 VM execution on the literal
    11,840-byte `.text` section extracted from the 12,176-byte ELF pinned to FIPS 180-4 SHA-256
    `70b2b05b3b5290f209f510105d405728abdfdaf50d9ab7bd76181e1f2aa5c009`. -/
theorem matcher_elf_refines (hTcb : MatcherFrontendTcb) :
    LeanSVM.Svm.ChainRefines fullCert.elfBytes fullCert.elfReplay.textChunk.bytes
      fullCert.optReplay.optProg.rodata 0 (fun cpi => cpi = defaultCpiHandler)
      Percolator.Matcher.dispatch :=
  matcher_chainRefines_of_tcb (matcher_namedFrontendTcb hTcb)

/-! ## 4. Concrete SUCCEEDING & REJECTING Serialized-TX Witnesses on Literal `matcher.so` Bytes -/

private def le32 (v : UInt32) : List UInt8 :=
  [v.toUInt8, (v >>> 8).toUInt8, (v >>> 16).toUInt8, (v >>> 24).toUInt8]

private def le64 (v : UInt64) : List UInt8 :=
  [v.toUInt8, (v >>> 8).toUInt8, (v >>> 16).toUInt8, (v >>> 24).toUInt8,
   (v >>> 32).toUInt8, (v >>> 40).toUInt8, (v >>> 48).toUInt8, (v >>> 56).toUInt8]

private def pkBytes (pk : Pubkey) : List UInt8 :=
  le64 pk.w0 ++ le64 pk.w1 ++ le64 pk.w2 ++ le64 pk.w3

private abbrev wPid : Pubkey := ⟨200, 0, 0, 0⟩
private abbrev wCtxKey : Pubkey := ⟨201, 0, 0, 0⟩
private abbrev wOwnerKey : Pubkey := ⟨202, 0, 0, 0⟩

private def mkCtxData (paused : UInt8) : ByteArray :=
  ⟨⟨le32 MAGIC_MRET ++ List.replicate 140 0 ++
    pkBytes wOwnerKey ++
    le64 50 ++ le64 0 ++ le64 500 ++
    [paused, 1, 0, 0, 0, 0, 0, 0] ++
    le64 7 ++ List.replicate 56 0⟩⟩

private def mkCtxAcct (paused : UInt8) : ChainAcct :=
  { key := wCtxKey, owner := wPid, lamports := 1, data := mkCtxData paused, executable := false }

private def mkCtxChain (paused : UInt8) : Chain :=
  { accts := fun k => if k == wCtxKey then some (mkCtxAcct paused) else none
    keysConsistent := fun k a h => by
      by_cases hk : k == wCtxKey
      · simp only [hk, ↓reduceIte, Option.some.injEq] at h
        subst h
        exact (beq_iff_eq.mp hk).symm
      · simp only [hk, Bool.false_eq_true, ↓reduceIte, reduceCtorEq] at h }

private def quoteOp2Ix : ByteArray :=
  ⟨#[2, 1] ++ (List.replicate 22 0).toArray ++ (le64 42).toArray ++
   #[0, 1, 0, 0, 0, 0, 0, 0] ++
   (le64 7).toArray ++ (le64 300).toArray ++ (le64 0).toArray ++
   (le64 1_000_000).toArray ++ (le64 500).toArray⟩

private def quoteMetas : List TxAccMeta := [{ key := wCtxKey, isWritable := true }]

private theorem dispatch_ok_of_entry_zero {s : SvmState}
    (hRc : (Percolator.Matcher.entrypoint ACC_MEM_LO s).1 = 0) :
    Percolator.Matcher.dispatch ACC_MEM_LO s =
      .ok () (Percolator.Matcher.entrypoint ACC_MEM_LO s).2 := by
  unfold Percolator.Matcher.entrypoint SolanaM.runEntry at hRc ⊢
  cases hD : Percolator.Matcher.dispatch ACC_MEM_LO s with
  | ok u post =>
    cases u
    rfl
  | err e post =>
    have hNz := matcher_dispatch_err_nonZero ACC_MEM_LO s e post hD
    rw [hD] at hRc
    dsimp only at hRc
    have hBeq : (e == 0) = false := beq_false_of_ne hNz
    rw [hBeq] at hRc
    exact (hNz hRc).elim

private theorem dispatch_err_of_entry_code {s : SvmState} {code : UInt64} (hCode : code ≠ 0)
    (hRc : (Percolator.Matcher.entrypoint ACC_MEM_LO s).1 = code) :
    Percolator.Matcher.dispatch ACC_MEM_LO s =
      .err code (Percolator.Matcher.entrypoint ACC_MEM_LO s).2 := by
  unfold Percolator.Matcher.entrypoint SolanaM.runEntry at hRc ⊢
  cases hD : Percolator.Matcher.dispatch ACC_MEM_LO s with
  | ok u post =>
    rw [hD] at hRc
    exact (hCode hRc.symm).elim
  | err e post =>
    have hNz := matcher_dispatch_err_nonZero ACC_MEM_LO s e post hD
    rw [hD] at hRc
    dsimp only at hRc
    have hBeq : (e == 0) = false := beq_false_of_ne hNz
    rw [hBeq] at hRc
    simp only [Bool.false_eq_true, ↓reduceIte] at hRc
    dsimp only
    rw [hRc]

private theorem mkCtxData_size (paused : UInt8) : (mkCtxData paused).size = 272 := by
  simp only [mkCtxData, ByteArray.size, Array.size, List.length_append,
    List.length_replicate, List.length_cons, List.length_nil, le32, le64, pkBytes]

private theorem ctxChain_small (paused : UInt8) :
    ∀ m ∈ quoteMetas,
      ((mkCtxChain paused).acctOrEmpty m.key).data.size + ABI.accStrideRoundAdd.toNat < 2 ^ 64 := by
  intro m hm
  simp only [quoteMetas, List.mem_singleton] at hm
  subst hm
  show (mkCtxData paused).size + ABI.accStrideRoundAdd.toNat < 2 ^ 64
  rw [mkCtxData_size]
  decide

private theorem ctxChain_specs (paused : UInt8) :
    txAccSpecs (mkCtxChain paused) quoteMetas [] =
      [{ isWritable := 1, key := wCtxKey, owner := wPid, lamports := 1, dataLen := 272 }] := by
  have hAcct : (mkCtxChain paused).acctOrEmpty wCtxKey = mkCtxAcct paused := by
    simp only [Chain.acctOrEmpty, mkCtxChain, beq_self_eq_true, ↓reduceIte]
  simp only [txAccSpecs, txAccSpecsAux, findKeyIdx, List.reverse_nil, quoteMetas, hAcct,
    List.contains_nil, Bool.false_eq_true, ↓reduceIte, metaIsWritable,
    List.any_cons, List.any_nil, Bool.or_false, beq_self_eq_true, Bool.true_and, mkCtxAcct,
    mkCtxData_size]
  rfl

private theorem ctxChain_nw (paused : UInt8) :
    ACC_MEM_LO.toNat + 8 + totalAccsBytes (txAccSpecs (mkCtxChain paused) quoteMetas []) + 8 +
      quoteOp2Ix.size + 32 < 2 ^ 64 := by
  rw [ctxChain_specs]
  simp only [totalAccsBytes, accOffsetNat, List.length_singleton, SerializedAccSpec.stride,
    Bool.false_eq_true, ↓reduceIte]
  decide +kernel

/-- **SUCCEEDING** concrete Op 2 `PropAmmQuote` raw outcome (`RawOutcome ... 0 post`) on the
    literal 11,840-byte `.text` bytes of real `Percolator.Matcher` (`build/matcher.so`,
    12,176 B, SHA-256 `70b2b05b...`), derived via certified refinement `matcher_elf_refines hTcb`:
    quotes a 1-leg Buy offer (`mid = 7`, `markP = 1_000_000`, `halfSp = 50 bps`, `maxQty = 300`,
    `reqSeq = 42`), exposing pre/post Account 0 mutations
    (`seq: 0 → 42`, `execPrice: 0 → 1_005_000`, `fillQty: 0 → 300`, `magic = MAGIC_MRET`). -/
theorem matcher_elf_quote_op2_raw_succeeds (hTcb : MatcherFrontendTcb) :
    let chain := mkCtxChain 0
    let s := serializeTxWithRodata 0 ByteArray.empty chain quoteMetas [] quoteOp2Ix wPid
      defaultCpiHandler sbpfInitStackSp
    let x := Input.ofSvmState ACC_MEM_LO s s.stackSp 0 (fun _ => False)
    let post := (Percolator.Matcher.entrypoint ACC_MEM_LO s).2
    LeanSVM.Svm.RawOutcome fullCert.elfReplay.textChunk.bytes ByteArray.empty x 0 post ∧
      s.readU64 (ACC_MEM_LO + 104) = 0 ∧
      s.readU64 (ACC_MEM_LO + 112) = 0 ∧
      s.readU64 (ACC_MEM_LO + 120) = 0 ∧
      post.readU64 (ACC_MEM_LO + 104) = 42 ∧
      post.readU64 (ACC_MEM_LO + 112) = 1_005_000 ∧
      post.readU64 (ACC_MEM_LO + 120) = 300 ∧
      post.readU32 (ACC_MEM_LO + 96) = MAGIC_MRET ∧
      post.readU32 (ACC_MEM_LO + 100) = 0 := by
  intro chain s x post
  have hOut := RuntimeInputContract.of_serializeTxWithRodata 0 ByteArray.empty chain quoteMetas []
    quoteOp2Ix wPid defaultCpiHandler sbpfInitStackSp (fun _ => False)
    (by decide) sbpfInitStackSp_geometry (by simp [quoteMetas]) (ctxChain_small 0) (ctxChain_nw 0)
    (fun _ h => h.elim)
  have hRc : (Percolator.Matcher.entrypoint ACC_MEM_LO s).1 = 0 := by decide +kernel
  have hDisp : Percolator.Matcher.dispatch ACC_MEM_LO s = .ok () post :=
    dispatch_ok_of_entry_zero hRc
  refine ⟨(matcher_elf_refines hTcb).okRefines s x post
      ⟨chain, wPid, quoteMetas, [], quoteOp2Ix, defaultCpiHandler, rfl, hOut.1, rfl, rfl,
       hOut.2, rfl⟩ hDisp,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

/-- **REJECTING** concrete Op 2 `PropAmmQuote` raw outcome (`RawOutcome ... MErr.paused post`) on a
    paused PropAMM context (`paused = 1`) over the literal 11,840-byte `.text` bytes of
    `build/matcher.so`, derived via certified refinement `matcher_elf_refines hTcb`. -/
theorem matcher_elf_paused_op2_raw_rejects (hTcb : MatcherFrontendTcb) :
    let chain := mkCtxChain 1
    let s := serializeTxWithRodata 0 ByteArray.empty chain quoteMetas [] quoteOp2Ix wPid
      defaultCpiHandler sbpfInitStackSp
    let x := Input.ofSvmState ACC_MEM_LO s s.stackSp 0 (fun _ => False)
    let post := (Percolator.Matcher.entrypoint ACC_MEM_LO s).2
    LeanSVM.Svm.RawOutcome fullCert.elfReplay.textChunk.bytes ByteArray.empty x MErr.paused post := by
  intro chain s x post
  have hOut := RuntimeInputContract.of_serializeTxWithRodata 0 ByteArray.empty chain quoteMetas []
    quoteOp2Ix wPid defaultCpiHandler sbpfInitStackSp (fun _ => False)
    (by decide) sbpfInitStackSp_geometry (by simp [quoteMetas]) (ctxChain_small 1) (ctxChain_nw 1)
    (fun _ h => h.elim)
  have hRc : (Percolator.Matcher.entrypoint ACC_MEM_LO s).1 = MErr.paused := by decide +kernel
  have hDisp : Percolator.Matcher.dispatch ACC_MEM_LO s = .err MErr.paused post :=
    dispatch_err_of_entry_code (by decide) hRc
  exact (matcher_elf_refines hTcb).errRefines s x MErr.paused post
    ⟨chain, wPid, quoteMetas, [], quoteOp2Ix, defaultCpiHandler, rfl, hOut.1, rfl, rfl,
     hOut.2, rfl⟩ hDisp

/-- **REJECTING** concrete 0-account, 0-byte empty instruction-data raw outcome
    (`RawOutcome ... Err.invalidInstructionData post`) over the literal 11,840-byte `.text` bytes
    of `build/matcher.so`, derived via certified refinement `matcher_elf_refines hTcb`. -/
theorem matcher_elf_empty_ix_raw_rejects (hTcb : MatcherFrontendTcb) :
    let emptyChain : Chain := { accts := fun _ => none }
    let s := serializeTxWithRodata 0 ByteArray.empty emptyChain [] [] ByteArray.empty wPid
      defaultCpiHandler sbpfInitStackSp
    let x := Input.ofSvmState ACC_MEM_LO s s.stackSp 0 (fun _ => False)
    let post := (Percolator.Matcher.entrypoint ACC_MEM_LO s).2
    LeanSVM.Svm.RawOutcome fullCert.elfReplay.textChunk.bytes ByteArray.empty x
      Err.invalidInstructionData post := by
  intro emptyChain s x post
  have hNW : ACC_MEM_LO.toNat + 8 + totalAccsBytes (txAccSpecs emptyChain [] []) + 8 +
      ByteArray.empty.size + 32 < 2 ^ 64 := by
    simp only [txAccSpecs, txAccSpecsAux, totalAccsBytes, accOffsetNat,
      List.length_nil, ByteArray.size_empty]
    decide
  have hOut := RuntimeInputContract.of_serializeTxWithRodata 0 ByteArray.empty emptyChain [] []
    ByteArray.empty wPid defaultCpiHandler sbpfInitStackSp (fun _ => False)
    (by decide) sbpfInitStackSp_geometry (by simp) (by simp) hNW (fun _ h => h.elim)
  have hRc : (Percolator.Matcher.entrypoint ACC_MEM_LO s).1 = Err.invalidInstructionData := by
    decide +kernel
  have hDisp : Percolator.Matcher.dispatch ACC_MEM_LO s = .err Err.invalidInstructionData post :=
    dispatch_err_of_entry_code (by decide) hRc
  exact (matcher_elf_refines hTcb).errRefines s x Err.invalidInstructionData post
    ⟨emptyChain, wPid, [], [], ByteArray.empty, defaultCpiHandler, rfl, hOut.1, rfl, rfl,
     hOut.2, rfl⟩ hDisp

end Percolator.Verify.TypedCertifiedMatcherBytes

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedCertifiedMatcherBytes."
