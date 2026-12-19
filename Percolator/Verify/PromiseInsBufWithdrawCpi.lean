import LeanSVM.Verify.QueryCpiUpdate
import LeanSVM.Verify.HandlerCertified
import LeanSVM.Verify.CpiCommitted
import LeanSVM.Verify.CpiFunding
import LeanSVM.Verify.CalleeOrdered
import LeanSVM.Verify.CalleePacket
import Percolator.Verify.PromiseInsBufWithdrawFwd
import Percolator.Verify.PromiseCoreCompiledBridge
import Percolator.Verify.TypedCertifiedInsuranceModule

/-!
Unified `Query.CpiUpdate2.verify_cpi` proof for positive-payout Op 2 (`Withdraw`) of `InsuranceModule`,
covering BOTH instant (`withdrawDelaySlots = 0`) and delayed (`withdrawDelaySlots > 0`) pools.

All `after_req` and `after_ok` obligations of `CpiUpdate2.verify_cpi` are discharged directly from
pre-state ledger and transaction facts (`WithdrawEnabled`, `Distinct10`, `LedgerFunds`, `CoreLedger`,
`Registered`) with zero assumed post-state or `CoreRely` premises. SPL writeback is linked through
`Query.CpiUpdate2.CpiWriteback.of_splTokenTransferV1` / `Contract.splTokenTransferV1_ok_iff_splTransfer`.
The unified settlement theorem (`withdraw_cpi_settled`) concludes pool share burn, receipt share
burn, market insurance/buffer debit, DEX vault-balance debit, vault SPL debit, recipient SPL credit
(both `UInt64` and exact `Nat`), `LedgerFunds` preservation, and third-party `Contract.Protects`.
`withdraw_cpi_checked` and `withdraw_checked_settled` transfer both positive-payout and zero-payout
withdrawals to pinned ELF execution under `CheckedArtifact` and `CheckedCursorRuntimeObligations`.
-/
set_option autoImplicit false
namespace Percolator.Verify.PromiseInsBufWithdrawCpi

open LeanSVM LeanSVM.Verify MathSpecs TxForward TxCommitFrame
open LeanSVM.Verify.HandlerContract LeanSVM.Verify.Query
open LeanSVM.Verify.CpiInvokeAuto LeanSVM.Verify.CpiCommitAuto
open LeanSVM.Verify.LinkedCpiAuto LeanSVM.Verify.OpContractAuto
open LeanSVM.Verify.CalleeLinkDepth LeanSVM.Verify.ConstructiveChainAuto
open LeanSVM.Verify.CheckedDispatch (bind_ok)
open LeanSVM.Verify.TxCpiFrameAuto
open LeanSVM.Verify.WireAuto.CpiBufAuto
open LeanSVM.Verify.ExitViewAuto LeanSVM.Verify.CpiSlotEffect LeanSVM.Verify.CpiCallerTransport
open Percolator.Verify.TypedInsCpiForward
open LeanSVM.AccountView (dataPtr keyPtr ownerPtr)
open Percolator Percolator.InsuranceModule
open Percolator.Verify.PromiseInsBufDelayedExitFwd
open Percolator.Verify.PromiseInsBufWithdrawFwd
open Percolator.Verify.PromiseDelayedExitFwdKit
open Percolator.Verify.PromiseLinkedCoreCpi
open Percolator.Verify.AbstractInsuranceSpecs (moduleWrites ins_clock)
open Percolator.Verify.AbstractInsuranceSpecs.Kit (debit)

/-- PDA signing relation for the 2-level withdrawal CPI chain (`InsuranceModule -> Core -> SPL Token`). -/
def withdrawPda (pid core pool vault : Pubkey) : Pubkey → Pubkey → Prop :=
  fun prog signer => (prog = pid ∧ signer = pool) ∨ (prog = core ∧ signer = vault)

/-- Seven account metas forwarded by `InsuranceModule` to `Core.dispatch` (`Op 9` / `Op 25`). -/
def coreWithdrawMetas (dex mkt pool dest mint vault token : Pubkey) : List TxAccMeta :=
  [⟨dex, true⟩, ⟨mkt, true⟩, ⟨pool, false⟩, ⟨dest, true⟩, ⟨mint, false⟩, ⟨vault, true⟩, ⟨token, false⟩]

/-- Core CPI scope invoked by `InsuranceModule` with `pool` signed via PDA seeds. -/
def coreWithdrawScope (core dex mkt pool dest mint vault token : Pubkey) : Scope :=
  ⟨core, coreWithdrawMetas dex mkt pool dest mint vault token, [pool]⟩

/-- Nested SPL Token v1 CPI scope invoked by `Core` with `vault` signed via vault PDA seeds. -/
def splWithdrawScope (vault mint dest : Pubkey) : Scope :=
  ⟨splTokenProgId, [⟨vault, true⟩, ⟨mint, false⟩, ⟨dest, true⟩, ⟨vault, false⟩], [vault]⟩

/-- Functional Core CPI contract for `Op 9` (`WithdrawInsurance`) / `Op 25` (`WithdrawBuffer`):
    debits `mkt` cash, debits `dex` bucket total and `vaultBalance`, then invokes `Contract.splTransfer`. -/
def coreWithdrawBody (k : UInt8) (dex mkt mint vault dest : Pubkey) (midDb : AccountDb)
    (payout : UInt64) : Contract :=
  let bkt := PromiseCoreDebitFwd.bucket k
  .seq (.words mkt [(bkt.cash, byteArrayReadU64 (midDb mkt).data bkt.cash.toNat - payout)])
    (.seq (.words dex
      [(bkt.total, byteArrayReadU64 (midDb dex).data bkt.total.toNat - payout),
       (Dex.vaultBalanceOff, byteArrayReadU64 (midDb dex).data Dex.vaultBalanceOff.toNat - payout)])
      (.invoke (splWithdrawScope vault mint dest) (Contract.splTransfer midDb vault dest payout)))

/-- Definitional agreement between `splWithdrawScope` and `PromiseCoreDebitFwd.coreSplScope`. -/
theorem splWithdrawScope_eq_coreSplScope (vault mint dest : Pubkey) :
    splWithdrawScope vault mint dest = PromiseCoreDebitFwd.coreSplScope vault mint dest := rfl

/-- Definitional agreement between `coreWithdrawBody` and `PromiseCoreDebitFwd.coreDebitContract`. -/
theorem coreWithdrawBody_eq_coreDebitContract (k : UInt8) (dex mkt mint vault dest : Pubkey)
    (midDb : AccountDb) (payout : UInt64) :
    coreWithdrawBody k dex mkt mint vault dest midDb payout =
      PromiseCoreDebitFwd.coreDebitContract k dex mkt mint vault dest midDb payout := rfl

/-- Local+Core-words prefix contract executed before the nested SPL Token CPI. -/
def preSplWithdrawContract (c : Chain) (pid pool receipt owner dex mkt dest mint vault token core : Pubkey)
    (sg : List Pubkey) (ix : ByteArray) (w : WithdrawShape := {}) : Contract :=
  let k := (poolOf c pool).kind
  let loc := withdrawLocalContract c pid pool receipt owner dex mkt dest mint vault token core sg ix w
  let midDb := loc.apply c.acctOrEmpty
  let payout := withdrawPayout c pool receipt mkt ix
  let bkt := PromiseCoreDebitFwd.bucket k
  .seq loc (.seq (.words mkt [(bkt.cash, byteArrayReadU64 (midDb mkt).data bkt.cash.toNat - payout)])
    (.words dex
      [(bkt.total, byteArrayReadU64 (midDb dex).data bkt.total.toNat - payout),
       (Dex.vaultBalanceOff, byteArrayReadU64 (midDb dex).data Dex.vaultBalanceOff.toNat - payout)]))

/-- Full two-level withdrawal contract (`local pool/receipt burn` followed by `Core -> SPL Token` CPI). -/
def withdrawFullContract (c : Chain) (pid pool receipt owner dex mkt dest mint vault token core : Pubkey)
    (sg : List Pubkey) (ix : ByteArray) (w : WithdrawShape := {}) : Contract :=
  let k := (poolOf c pool).kind
  let loc := withdrawLocalContract c pid pool receipt owner dex mkt dest mint vault token core sg ix w
  let midDb := loc.apply c.acctOrEmpty
  let payout := withdrawPayout c pool receipt mkt ix
  .seq loc (.invoke (coreWithdrawScope core dex mkt pool dest mint vault token)
    (coreWithdrawBody k dex mkt mint vault dest midDb payout))

/-- A positive withdrawal payout guarantees the market matches the pool (live, Core-owned, same instance). -/
theorem matching_of_pos_payout {c : Chain} {pool receipt mkt : Pubkey} {ix : ByteArray}
    (pos : 0 < withdrawPayout c pool receipt mkt ix) : matching c pool mkt = true := by
  by_cases hm : matching c pool mkt = true
  · exact hm
  · have hfalse : matching c pool mkt = false := Bool.eq_false_iff.mpr hm
    have hcash : withdrawCash c pool mkt = 0 := by simp [withdrawCash, hfalse]
    have hlive : withdrawLivePayout c pool mkt ix = 0 := by
      simp [withdrawLivePayout, hcash, floorMulDiv]
    have hzero : withdrawPayout c pool receipt mkt ix = 0 := by
      simp only [withdrawPayout, hlive]
      split
      · rfl
      · rename_i hnot
        exact absurd (UInt64.zero_le : 0 ≤ _) hnot
    rw [hzero] at pos
    exact absurd pos (by decide)

private theorem live_of_data_pos {c : Chain} {k : Pubkey} (funded : LedgerFunds c)
    (hsz : 0 < (c.acctOrEmpty k).data.size) : (c.acctOrEmpty k).lamports ≠ 0 := by
  cases ha : c.accts k with
  | none =>
    simp [Chain.acctOrEmpty, ha] at hsz
  | some a =>
    simpa [Chain.acctOrEmpty, ha] using funded.live k a ha

/-- Extract a 10-slot `TxSlotBundle` from `StrictInput.Prefix 10`. -/
def bundle10 {c : Chain} {pid pool receipt owner dex mkt dest mint vault token core : Pubkey}
    {sg : List Pubkey} {ix : ByteArray} {w : WithdrawShape}
    (S : StrictInput.Prefix 10 c (withdrawMetas pool receipt owner dex mkt dest mint vault token core w) sg ix pid) :
    TxSlotBundle c (withdrawMetas pool receipt owner dex mkt dest mint vault token core w) sg ix pid 10 :=
  ⟨S.bounds, by simp [withdrawMetas], fun _ => true, fun k _ => by
    have hnd := S.full ⟨k.val, by
      have := k.isLt
      simp only [withdrawMetas, List.length_cons]
      omega⟩ k.isLt
    exact of_decide_eq_true hnd⟩

section Helpers

private theorem words_apply_other (k x : Pubkey) (ws : Contract.Words) (db : AccountDb) (ne : x ≠ k) :
    (Contract.words k ws).apply db x = db x := by
  induction ws generalizing db with
  | nil => rfl
  | cons _ _ ih =>
    simp only [Contract.words, Contract.apply]
    rw [ih]
    simp only [ne, ↓reduceIte]

private theorem words_apply_one (k : Pubkey) (off val : UInt64) (db : AccountDb) :
    (Contract.words k [(off, val)]).apply db k =
      { db k with data := patch (db k).data off.toNat (u64ToLeBytes val) } := by
  simp [Contract.words, Contract.apply]

private theorem words_apply_two (k : Pubkey) (o1 v1 o2 v2 : UInt64) (db : AccountDb) :
    (Contract.words k [(o1, v1), (o2, v2)]).apply db k =
      { db k with data := patch (patch (db k).data o1.toNat (u64ToLeBytes v1)) o2.toNat (u64ToLeBytes v2) } := by
  simp [Contract.words, Contract.apply]

private theorem words_foreign (k : Pubkey) (ws : Contract.Words) {owner pid : Pubkey} (ne : pid ≠ owner) :
    (Contract.words k ws).Foreign owner pid := by
  induction ws with
  | nil => exact ne
  | cons _ _ ih => exact ⟨ne, ih⟩

private theorem readByteArray_eq_of_bytes {s : SvmState} {p : Ptr} {ba : ByteArray} {n : Nat}
    (hLen : ba.size = n) (hBytes : ∀ j, j < n → s.mem (p + UInt64.ofNat j) = byteArrayRead ba j) :
    readByteArray s p n = ba := by
  apply ByteArray.ext
  apply Array.ext
  · simp only [readByteArray, ByteArray.size, Array.size_ofFn] at hLen ⊢
    exact hLen.symm
  · intro i hi1 hi2
    have hi : i < n := by simpa [readByteArray, ByteArray.size] using hi1
    have hL : (readByteArray s p n).data[i]'hi1 = s.mem (p + UInt64.ofNat i) := by
      simp [readByteArray, Array.getElem_ofFn]
    have hR : byteArrayRead ba i = ba.data[i]'hi2 := by
      have hlt : i < ba.size := hLen.symm ▸ hi
      simp [byteArrayRead, hlt]
      rfl
    exact hL.trans ((hBytes i hi).trans hR)

private theorem u64ToLeBytes_readU64_get (s : SvmState) (p : Ptr) (k : Nat) (hk : k < 8) :
    (u64ToLeBytes (s.readU64 p))[k]? = some (s.mem (p + UInt64.ofNat k)) := by
  have h8 : memReadBytes s.mem p 8 = u64ToLeBytes (s.readU64 p) :=
    memReadBytes_8_eq_u64ToLeBytes s.mem p
  rw [← h8]
  match k, hk with
  | 0, _ => simp [memReadBytes]
  | 1, _ => simp [memReadBytes, show UInt64.ofNat 1 = 1 from rfl]
  | 2, _ => simp [memReadBytes, u64_add_assoc, show (1 : UInt64) + 1 = UInt64.ofNat 2 from rfl]
  | 3, _ => simp [memReadBytes, u64_add_assoc]
  | 4, _ => simp [memReadBytes, u64_add_assoc]
  | 5, _ => simp [memReadBytes, u64_add_assoc]
  | 6, _ => simp [memReadBytes, u64_add_assoc]
  | 7, _ => simp [memReadBytes, u64_add_assoc]

private theorem add_shift_u64 {dp off : Ptr} {j : Nat} (hNW : dp.toNat + j < 2 ^ 64) (hGe : off.toNat ≤ j) :
    dp + UInt64.ofNat j = (dp + off) + UInt64.ofNat (j - off.toNat) := by
  apply UInt64.toNat_inj.mp
  rw [u64_add_toNat_noWrap (by
      rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
      omega),
    u64_add_toNat_noWrap (by
      rw [u64_add_toNat_noWrap (by omega), UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
      omega),
    u64_add_toNat_noWrap (by omega),
    UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega),
    UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
  omega

/-- Reconstruct a single-word-patched `ByteArray` from memory agreement outside `[off, off + 8)`. -/
private theorem readByteArray_patch_one {s : SvmState} {dp : Ptr} {ba : ByteArray} {off v : UInt64}
    (hNW : dp.toNat + ba.size ≤ 2 ^ 64)
    (hWord : s.readU64 (dp + off) = v)
    (hOut : ∀ j, j < ba.size → j < off.toNat ∨ off.toNat + 8 ≤ j →
      s.mem (dp + UInt64.ofNat j) = byteArrayRead ba j) :
    readByteArray s dp ba.size = patch ba off.toNat (u64ToLeBytes v) := by
  refine readByteArray_eq_of_bytes (patch_size ba off.toNat (u64ToLeBytes v)) fun j hj => ?_
  rw [patch_byte hj]
  by_cases hIn : off.toNat ≤ j ∧ j < off.toNat + 8
  · obtain ⟨hGe, hLt⟩ := hIn
    rw [ite_eq_left hGe, ← hWord, u64ToLeBytes_readU64_get s (dp + off) (j - off.toNat) (by omega),
      Option.getD_some, add_shift_u64 (by omega) hGe]
  · have hOutJ : j < off.toNat ∨ off.toNat + 8 ≤ j := by omega
    rw [hOut j hj hOutJ]
    rcases hOutJ with hlt | hge
    · rw [ite_eq_right (by omega)]
      simp [byteArrayRead, hj]
    · rw [ite_eq_left (by omega), List.getElem?_eq_none (by
        simp only [u64ToLeBytes, List.length_cons, List.length_nil]
        omega)]
      simp [byteArrayRead, hj]

/-- Reconstruct a double-word-patched `ByteArray` for two disjoint u64 word writes (`o1`, `o2`). -/
private theorem readByteArray_patch_two {s : SvmState} {dp : Ptr} {ba : ByteArray} {o1 v1 o2 v2 : UInt64}
    (hNW : dp.toNat + ba.size ≤ 2 ^ 64)
    (hW1 : s.readU64 (dp + o1) = v1) (hW2 : s.readU64 (dp + o2) = v2)
    (hOut : ∀ j, j < ba.size →
      (j < o1.toNat ∨ o1.toNat + 8 ≤ j) → (j < o2.toNat ∨ o2.toNat + 8 ≤ j) →
      s.mem (dp + UInt64.ofNat j) = byteArrayRead ba j) :
    readByteArray s dp ba.size = patch (patch ba o1.toNat (u64ToLeBytes v1)) o2.toNat (u64ToLeBytes v2) := by
  have hSz1 : (patch ba o1.toNat (u64ToLeBytes v1)).size = ba.size := patch_size ..
  refine readByteArray_eq_of_bytes ((patch_size ..).trans hSz1) fun j hj => ?_
  rw [patch_byte (hSz1.symm ▸ hj)]
  by_cases hIn2 : o2.toNat ≤ j ∧ j < o2.toNat + 8
  · obtain ⟨hGe, hLt⟩ := hIn2
    rw [ite_eq_left hGe, ← hW2, u64ToLeBytes_readU64_get s (dp + o2) (j - o2.toNat) (by omega),
      Option.getD_some, add_shift_u64 (by omega) hGe]
  · have hOut2 : j < o2.toNat ∨ o2.toNat + 8 ≤ j := by omega
    have hj1 : j < (patch ba o1.toNat (u64ToLeBytes v1)).size := hSz1.symm ▸ hj
    have hStep2 : (if o2.toNat ≤ j then (u64ToLeBytes v2)[j - o2.toNat]?.getD
          ((patch ba o1.toNat (u64ToLeBytes v1))[j]'hj1)
        else ((patch ba o1.toNat (u64ToLeBytes v1))[j]'hj1)) =
        byteArrayRead (patch ba o1.toNat (u64ToLeBytes v1)) j := by
      rcases hOut2 with hlt | hge
      · rw [ite_eq_right (by omega), byteArrayRead, dite_eq_left hj1]
      · rw [ite_eq_left (by omega), List.getElem?_eq_none (by
          simp only [u64ToLeBytes, List.length_cons, List.length_nil]
          omega), Option.getD_none, byteArrayRead, dite_eq_left hj1]
    rw [hStep2, patch_byte hj]
    by_cases hIn1 : o1.toNat ≤ j ∧ j < o1.toNat + 8
    · obtain ⟨hGe, hLt⟩ := hIn1
      rw [ite_eq_left hGe, ← hW1, u64ToLeBytes_readU64_get s (dp + o1) (j - o1.toNat) (by omega),
        Option.getD_some, add_shift_u64 (by omega) hGe]
    · have hOut1 : j < o1.toNat ∨ o1.toNat + 8 ≤ j := by omega
      rw [hOut j hj hOut1 hOut2]
      rcases hOut1 with hlt | hge
      · rw [ite_eq_right (by omega)]
        simp [byteArrayRead, hj]
      · rw [ite_eq_left (by omega), List.getElem?_eq_none (by
          simp only [u64ToLeBytes, List.length_cons, List.length_nil]
          omega)]
        simp [byteArrayRead, hj]

end Helpers

section VerifyCpi

variable {c : Chain} {pid pool receipt owner dex mkt dest mint vault token core : Pubkey}
  {sg : List Pubkey} {ix : ByteArray} {w : WithdrawShape}
  {reg : ProgramRegistry} {d : Nat} {fb : VerifyCpiFullHandler} {linked : List (List UInt8)}
  {caller : Pubkey} {stack : List Pubkey}

local notation "wm" => withdrawMetas pool receipt owner dex mkt dest mint vault token core w
local notation "wargs" => withdrawInput c pid pool receipt owner dex mkt dest mint vault token core sg ix w
local notation "runtime" => linkedCore reg (d + 1) fb (caller :: stack) linked
local notation "wLoc" => withdrawLocalContract c pid pool receipt owner dex mkt dest mint vault token core sg ix w
local notation "wPreSpl" => preSplWithdrawContract c pid pool receipt owner dex mkt dest mint vault token core sg ix w
local notation "wFull" => withdrawFullContract c pid pool receipt owner dex mkt dest mint vault token core sg ix w
local notation "cScope" => coreWithdrawScope core dex mkt pool dest mint vault token
local notation "sScope" => splWithdrawScope vault mint dest
local notation "wPda" => withdrawPda pid core pool vault
local notation "pay" => withdrawPayout c pool receipt mkt ix

private theorem wm_len_ge10 : 10 ≤ (wm).length := by
  simp only [withdrawMetas, List.length_cons]
  omega

private theorem prefix10_distinct
    (S : StrictInput.Prefix 10 c wm sg ix pid) {i j : Fin (wm).length}
    (hi : i.val < 10) (hj : j.val < 10) (hne : i ≠ j) : ((wm)[i.val]'i.isLt).key ≠ ((wm)[j.val]'j.isLt).key :=
  S.slots.key_ne hne (S.full i hi) (S.full j hj)

private theorem canonical_key_ne_of_index_ne
    (S : StrictInput.Prefix 10 c wm sg ix pid) {q : Nat} (hq : q < (wm).length)
    (hndQ : ((txAccSpecs c wm sg)[q]'(txAccSpecs_length c wm sg ▸ hq)).isDup = false)
    {j : Nat} (hj : j < 10) (hne : q ≠ j) :
    ((wm)[q]'hq).key ≠ ((wm)[j]'(Nat.lt_of_lt_of_le hj wm_len_ge10)).key := by
  let b : TxSlotBundle c wm sg ix pid (wm).length :=
    ⟨S.bounds, Nat.le_refl _, fun i => (i.val == q) || decide (i.val < 10), fun i hi => by
      simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at hi
      rcases hi with hEq | hLt
      · subst hEq
        exact hndQ
      · exact of_decide_eq_true (S.full i hLt)⟩
  have hneF : (⟨q, hq⟩ : Fin (wm).length) ≠ ⟨j, Nat.lt_of_lt_of_le hj wm_len_ge10⟩ :=
    fun h => hne (congrArg Fin.val h)
  exact b.key_ne hneF (by simp [b]) (by simp [b, hj])

private theorem key_ne_of_idx (S : StrictInput.Prefix 10 c wm sg ix pid)
    {i j : Nat} (hi : i < 10) (hj : j < 10) (hne : i ≠ j) :
    ((wm)[i]'(Nat.lt_of_lt_of_le hi wm_len_ge10)).key ≠
      ((wm)[j]'(Nat.lt_of_lt_of_le hj wm_len_ge10)).key :=
  prefix10_distinct S (i := ⟨i, Nat.lt_of_lt_of_le hi wm_len_ge10⟩)
    (j := ⟨j, Nat.lt_of_lt_of_le hj wm_len_ge10⟩) hi hj (fun h => hne (congrArg Fin.val h))

/-- Pairwise distinctness bundle for the 10-account Op 2 (`Withdraw`) prefix, derived once from
    `StrictInput.Prefix 10`. -/
structure Distinct10 (pool receipt dex mkt dest mint vault token : Pubkey) : Prop where
  pr : pool ≠ receipt
  d0 : dex ≠ pool
  d1 : dex ≠ receipt
  d6 : dex ≠ mint
  d8 : dex ≠ token
  m0 : mkt ≠ pool
  m1 : mkt ≠ receipt
  m6 : mkt ≠ mint
  m8 : mkt ≠ token
  dst0 : dest ≠ pool
  dst1 : dest ≠ receipt
  dst6 : dest ≠ mint
  dst8 : dest ≠ token
  v0 : vault ≠ pool
  v1 : vault ≠ receipt
  v6 : vault ≠ mint
  v8 : vault ≠ token
  dm : dex ≠ mkt
  vd : vault ≠ dex
  vm : vault ≠ mkt
  dstd : dest ≠ dex
  dstm : dest ≠ mkt
  vdst : vault ≠ dest

theorem distinct10_of_prefix (S : StrictInput.Prefix 10 c wm sg ix pid) :
    Distinct10 pool receipt dex mkt dest mint vault token := by
  have kn (i j : Fin 10) (h : i ≠ j := by decide) :
      ((wm)[i.val]'(Nat.lt_of_lt_of_le i.isLt wm_len_ge10)).key ≠
        ((wm)[j.val]'(Nat.lt_of_lt_of_le j.isLt wm_len_ge10)).key :=
    key_ne_of_idx S i.isLt j.isLt (fun e => h (Fin.ext e))
  exact ⟨kn 0 1, kn 3 0, kn 3 1, kn 3 6, kn 3 8, kn 4 0, kn 4 1, kn 4 6, kn 4 8,
    kn 5 0, kn 5 1, kn 5 6, kn 5 8, kn 7 0, kn 7 1, kn 7 6, kn 7 8,
    kn 3 4, kn 7 3, kn 7 4, kn 5 3, kn 5 4, kn 7 5⟩

private theorem localModel_apply_other
    (en : (wLoc).Enabled (fun _ _ => False) ⟨pid, wm, sg⟩ c.acctOrEmpty)
    {k : Pubkey} (neP : k ≠ pool) (neR : k ≠ receipt) :
    (wLoc).apply c.acctOrEmpty k = c.acctOrEmpty k := by
  obtain ⟨r, hEv⟩ := (Query.CpiUpdate2.localModel_enabled (withdrawAction (poolOf c pool).kind)
    (withdraw_layout _) (c := c) (ms := wm) (sg := sg) (ix := ix) (pid := pid) (withdrawIndex w) c.slot).mp en
  obtain ⟨rd, plan, fs₁, fs₂⟩ := r
  simp only [withdrawLocalContract, Query.CpiUpdate2.localModel, hEv, Query.CpiUpdate2.localContract,
    Contract.apply, show (wargs).key (withdrawAction (poolOf c pool).kind).first = pool from rfl,
    show (wargs).key (withdrawAction (poolOf c pool).kind).second = receipt from rfl]
  rw [words_apply_other _ _ _ _ neR, words_apply_other _ _ _ _ neP]

private theorem grants_and_body_enabled
    (S : StrictInput.Prefix 10 c wm sg ix pid)
    (en : (wLoc).Enabled (fun _ _ => False) ⟨pid, wm, sg⟩ c.acctOrEmpty)
    (posPay : 0 < pay)
    (ledger : CoreLedger (bundle10 S) stack linked pay) :
    (⟨pid, wm, sg⟩ : Scope).grants cScope wPda ∧
    (coreWithdrawBody (poolOf c pool).kind dex mkt mint vault dest ((wLoc).apply c.acctOrEmpty) pay).Enabled
      wPda cScope ((wLoc).apply c.acctOrEmpty) := by
  have hEn := (withdraw_enabled S).mp en
  obtain ⟨wDex, wMkt, wDest, wVault, _⟩ := hEn.posPayoutGates posPay
  have hMatch := matching_of_pos_payout posPay
  have hMktOwn : (c.acctOrEmpty mkt).owner = core := by
    simp only [matching, Bool.and_eq_true, decide_eq_true_eq] at hMatch
    exact hMatch.1.1.1.trans hEn.poolCore.symm
  have hD := distinct10_of_prefix S
  have hMidDex : (wLoc).apply c.acctOrEmpty dex = c.acctOrEmpty dex := localModel_apply_other en hD.d0 hD.d1
  have hMidMkt : (wLoc).apply c.acctOrEmpty mkt = c.acctOrEmpty mkt := localModel_apply_other en hD.m0 hD.m1
  have hMidDst : (wLoc).apply c.acctOrEmpty dest = c.acctOrEmpty dest := localModel_apply_other en hD.dst0 hD.dst1
  have hMidV : (wLoc).apply c.acctOrEmpty vault = c.acctOrEmpty vault := localModel_apply_other en hD.v0 hD.v1
  have hGrantsCore : (⟨pid, wm, sg⟩ : Scope).grants cScope wPda := by
    refine ⟨fun k hk => ?_, fun k hk => ?_⟩
    · simp only [coreWithdrawScope, coreWithdrawMetas, metaIsWritable, List.any_cons, List.any_nil,
        Bool.or_false, Bool.and_false, Bool.and_true, Bool.or_eq_true, beq_iff_eq, Bool.false_eq_true,
        false_or] at hk
      rcases hk with rfl | rfl | rfl | rfl
      · exact wDex
      · exact wMkt
      · exact wDest
      · exact wVault
    · simp only [coreWithdrawScope, List.mem_singleton] at hk
      exact Or.inr (Or.inl ⟨rfl, hk⟩)
  have hWrCore (k : Pubkey) (hk : k = dex ∨ k = mkt ∨ k = dest ∨ k = vault) :
      metaIsWritable (cScope).metas k = true := by
    simp only [coreWithdrawScope, coreWithdrawMetas, metaIsWritable, List.any_cons, List.any_nil,
      Bool.or_false, Bool.and_false, Bool.and_true, Bool.or_eq_true, beq_iff_eq, Bool.false_eq_true,
      false_or]
    rcases hk with rfl | rfl | rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inr (Or.inr (Or.inr rfl))
  have hGrantsSpl : (cScope).grants sScope wPda := by
    refine ⟨fun k hk => ?_, fun k hk => ?_⟩
    · simp only [splWithdrawScope, metaIsWritable, List.any_cons, List.any_nil,
        Bool.or_false, Bool.and_false, Bool.and_true, Bool.or_eq_true, beq_iff_eq, Bool.false_eq_true,
        false_or] at hk
      rcases hk with rfl | rfl
      · exact hWrCore vault (Or.inr (Or.inr (Or.inr rfl)))
      · exact hWrCore dest (Or.inr (Or.inr (Or.inl rfl)))
    · simp only [splWithdrawScope, List.mem_singleton] at hk
      exact Or.inr (Or.inr ⟨rfl, hk⟩)
  let hBkt := PromiseCoreDebitFwd.bucket (poolOf c pool).kind
  have hMktSz : (c.acctOrEmpty mkt).data.size = Market.size.toNat := ledger.mktSize
  have hDexSz : (c.acctOrEmpty dex).data.size = Dex.size.toNat := ledger.dexSize
  have hDexOwn : (c.acctOrEmpty dex).owner = core := ledger.dexOwner
  have hMktFit : Contract.Fits ((wLoc).apply c.acctOrEmpty mkt).data.size
      [(hBkt.cash, byteArrayReadU64 ((wLoc).apply c.acctOrEmpty mkt).data hBkt.cash.toNat - pay)] := by
    intro f hf
    rw [List.mem_singleton.mp hf, hMidMkt, hMktSz]
    exact hBkt.cashFits
  have hMktEn : (Contract.words mkt
      [(hBkt.cash, byteArrayReadU64 ((wLoc).apply c.acctOrEmpty mkt).data hBkt.cash.toNat - pay)]).Enabled
      wPda cScope ((wLoc).apply c.acctOrEmpty) :=
    Contract.words_enabled (hWrCore mkt (Or.inr (Or.inl rfl))) (hMidMkt.symm ▸ hMktOwn) hMktFit
  let db1 := (Contract.words mkt
      [(hBkt.cash, byteArrayReadU64 ((wLoc).apply c.acctOrEmpty mkt).data hBkt.cash.toNat - pay)]).apply
      ((wLoc).apply c.acctOrEmpty)
  have hDb1Dex : db1 dex = c.acctOrEmpty dex := (words_apply_other mkt dex _ _ hD.dm).trans hMidDex
  have hDexFit : Contract.Fits (db1 dex).data.size
      [(hBkt.total, byteArrayReadU64 ((wLoc).apply c.acctOrEmpty dex).data hBkt.total.toNat - pay),
       (Dex.vaultBalanceOff,
        byteArrayReadU64 ((wLoc).apply c.acctOrEmpty dex).data Dex.vaultBalanceOff.toNat - pay)] := by
    intro f hf
    rw [hDb1Dex, hDexSz]
    rcases List.mem_cons.mp hf with rfl | hf
    · exact hBkt.totalFits
    · rw [List.mem_singleton.mp hf]
      dsimp only
      decide
  have hDexEn : (Contract.words dex
      [(hBkt.total, byteArrayReadU64 ((wLoc).apply c.acctOrEmpty dex).data hBkt.total.toNat - pay),
       (Dex.vaultBalanceOff,
        byteArrayReadU64 ((wLoc).apply c.acctOrEmpty dex).data Dex.vaultBalanceOff.toNat - pay)]).Enabled
      wPda cScope db1 :=
    Contract.words_enabled (hWrCore dex (Or.inl rfl)) (hDb1Dex.symm ▸ hDexOwn) hDexFit
  let db2 := (Contract.words dex
      [(hBkt.total, byteArrayReadU64 ((wLoc).apply c.acctOrEmpty dex).data hBkt.total.toNat - pay),
       (Dex.vaultBalanceOff,
        byteArrayReadU64 ((wLoc).apply c.acctOrEmpty dex).data Dex.vaultBalanceOff.toNat - pay)]).apply db1
  have hDb2V : db2 vault = (wLoc).apply c.acctOrEmpty vault := by
    dsimp only [db2, db1]
    rw [words_apply_other dex vault _ _ hD.vd, words_apply_other mkt vault _ _ hD.vm]
  have hDb2Dst : db2 dest = (wLoc).apply c.acctOrEmpty dest := by
    dsimp only [db2, db1]
    rw [words_apply_other dex dest _ _ hD.dstd, words_apply_other mkt dest _ _ hD.dstm]
  have hSplEq : Contract.splTransfer ((wLoc).apply c.acctOrEmpty) vault dest pay =
      Contract.splTransfer db2 vault dest pay := by
    simp only [Contract.splTransfer, hDb2V, hDb2Dst]
  have hTr : SplTransferFacts (c.acctOrEmpty vault) (c.acctOrEmpty mint) (c.acctOrEmpty dest)
      mint vault pay (Dex.readBytes (c.acctOrEmpty dex).data).decimals := ledger.transfer
  have hSplEn : (Contract.splTransfer ((wLoc).apply c.acctOrEmpty) vault dest pay).Enabled wPda sScope db2 := by
    rw [hSplEq, Contract.splTransfer_enabled, hDb2V, hDb2Dst, hMidV, hMidDst]
    refine ⟨hD.vdst, UInt64.le_iff_toNat_le.mpr hTr.debit, hTr.credit, ?_,
      hTr.srcOwner, hTr.srcSize ▸ by decide, ?_, hTr.dstOwner, hTr.dstSize ▸ by decide⟩
    · simp [splWithdrawScope, metaIsWritable]
    · simp [splWithdrawScope, metaIsWritable]
  exact ⟨hGrantsCore, hMktEn, hDexEn, hGrantsSpl, hSplEn⟩

private theorem peek_on_linked (S : StrictInput.Prefix 10 c wm sg ix pid) (sp : UInt64) :
    peekPoolKind ACC_MEM_LO (swapCpi runtime linked { S.slots.sPre with stackSp := sp }) =
      .ok (poolOf c pool).kind (swapCpi runtime linked { S.slots.sPre with stackSp := sp }) := by
  have hv : ValidSerializedInput (swapCpi runtime linked { S.slots.sPre with stackSp := sp })
      ACC_MEM_LO S.slots.specs (UInt64.ofNat ix.size) :=
    LinkedCpiAuto.validSerializedInput_of_mem_eq (s0 := { S.slots.sPre with stackSp := sp })
      rfl (Contract.stack_input sp S.slots.validInput)
  have hReq : ∀ p : WithdrawPos, S.slots.nonDup (withdrawIndex w p) = true := fun p => by
    apply S.full
    cases p
    all_goals simp [withdrawIndex]
  have facts := Query.decodeSlots S.slots (l := 0) (withdrawIndex w) hReq
    (t := swapCpi runtime linked { S.slots.sPre with stackSp := sp }) (fun _ _ => rfl) (Nat.zero_le _)
  have count : decide (UInt64.ofNat S.slots.specs.length ≥ 1) = true := by
    refine decide_eq_true (UInt64.le_iff_toNat_le.mpr ?_)
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt hv.lenLt64, TxSlotBundle.specs, txAccSpecs_length]
    exact Nat.le_trans (by decide) wm_len_ge10
  have hImg0 := (AccountImage.of_input (bundle10 S)
    (st := swapCpi runtime linked { S.slots.sPre with stackSp := sp }) rfl 0 rfl).2
  have len : (UInt64.ofNat (c.acctOrEmpty pool).data.size).toNat = (c.acctOrEmpty pool).data.size := by
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt]
    exact Nat.lt_of_le_of_lt (Nat.le_add_right _ _) (S.bounds.2.1 ⟨pool, w.pool⟩ List.mem_cons_self)
  have dl : (swapCpi runtime linked { S.slots.sPre with stackSp := sp }).readU64
      (accPtr ACC_MEM_LO S.slots.specs 0 + ABI.accDataLenOffset) =
      UInt64.ofNat (c.acctOrEmpty pool).data.size := hImg0.length len.symm
  unfold peekPoolKind
  rw [bind_ok hv.parseIxOnly_valid]
  dsimp only
  rw [bind_ok (fwd_dataLen ..).run, dl]
  simp only [count, Bool.true_and, decide_eq_true_eq, gt_iff_lt, UInt64.lt_iff_toNat_lt, len]
  split
  · exact facts.byte .pool InsPoolOff.poolKind (by
      change InsPoolOff.poolKind.toNat + 1 ≤ (UInt64.ofNat (c.acctOrEmpty pool).data.size).toNat
      rwa [len])
  · rename_i short
    have zero : (poolOf c pool).kind = 0 := dite_eq_right short
    rw [zero]
    rfl

private theorem bind_same_first {α β : Type} (m₁ m₂ : SolanaM α) (f : α → SolanaM β) (s₁ s₂ : SvmState)
    (h : m₁ s₁ = m₂ s₂) : (m₁ >>= f) s₁ = (m₂ >>= f) s₂ := by
  change (match m₁ s₁ with | .ok a s => f a s | .err e s => .err e s) =
    (match m₂ s₂ with | .ok a s => f a s | .err e s => .err e s)
  rw [h]

private theorem withdraw_route_steps {s0 : SvmState} {k : UInt8}
    {cur : Query.Cursor WithdrawPos} {rd : WithdrawRead}
    (hEnough : decide (cur.ix.len ≥ 9) = true)
    (hQ0 : (withdrawQuery k).run cur s0 = .ok rd s0)
    (hQSt : (withdrawQuery k).run cur (swapCpi runtime linked s0) = .ok rd (swapCpi runtime linked s0)) :
    (withdrawAction k).run InsuranceModule.getClockSlot cur (swapCpi runtime linked s0) =
      (withdrawAction k).run (fun s => InsuranceModule.getClockSlot (swapCpi runtime linked s)) cur s0 := by
  unfold Query.CpiUpdate2.run
  have hQ0' : (withdrawAction k).read.run cur s0 = .ok rd s0 := hQ0
  have hQSt' : (withdrawAction k).read.run cur (swapCpi runtime linked s0) =
      .ok rd (swapCpi runtime linked s0) := hQSt
  rw [bind_ok (require_succeeds _ _ _ hEnough), bind_ok (require_succeeds _ _ _ hEnough),
    bind_ok hQSt', bind_ok hQ0']
  exact bind_same_first _ _ _ _ _ rfl

private theorem withdraw_route (S : StrictInput.Prefix 10 c wm sg ix pid) (sp : UInt64)
    (tag : byteArrayRead ix 0 = 2)
    (en : (wLoc).Enabled (fun _ _ => False) ⟨pid, wm, sg⟩ c.acctOrEmpty) :
    let k := (poolOf c pool).kind
    let clock : SolanaM UInt64 := fun s => InsuranceModule.getClockSlot (swapCpi runtime linked s)
    InsuranceModule.dispatch ACC_MEM_LO (swapCpi runtime linked { S.slots.sPre with stackSp := sp }) =
      (withdrawAction k).run clock (Query.slotCursor S.slots (withdrawIndex w))
        { S.slots.sPre with stackSp := sp } := by
  dsimp only
  let k := (poolOf c pool).kind
  let s0 := { S.slots.sPre with stackSp := sp }
  let st := swapCpi runtime linked s0
  obtain ⟨r, hEv⟩ := (Query.CpiUpdate2.localModel_enabled (withdrawAction k) (withdraw_layout k)
    (c := c) (ms := wm) (sg := sg) (ix := ix) (pid := pid) (withdrawIndex w) c.slot).mp en
  obtain ⟨rd, plan, fs₁, fs₂⟩ := r
  obtain ⟨hLen9, hRead, _, _, _⟩ := (Query.CpiUpdate2.eval_ok ..).mp hEv
  have hv0 : ValidSerializedInput s0 ACC_MEM_LO S.slots.specs (UInt64.ofNat ix.size) :=
    Contract.stack_input sp S.slots.validInput
  have hv : ValidSerializedInput st ACC_MEM_LO S.slots.specs (UInt64.ofNat ix.size) :=
    LinkedCpiAuto.validSerializedInput_of_mem_eq (s0 := s0) rfl hv0
  have h10 : 10 ≤ S.slots.specs.length := by
    rw [TxSlotBundle.specs, txAccSpecs_length]
    exact wm_len_ge10
  have hCode : CheckedDispatch.OpcodeInput 2 ACC_MEM_LO st := by
    have hOp := StrictInput.opcode S.bounds tag (by decide : (2 : UInt8) ≠ 0) pid sp
    obtain ⟨n, a0, slice, pidPtr, hP, hL, hB⟩ := hOp
    have hInj := SvmStep.ok.inj (hv0.parseIxOnly_valid.symm.trans hP)
    exact ⟨n, a0, slice, pidPtr, hInj.1 ▸ hv.parseIxOnly_valid, hL, hB⟩
  have hDisp := TypedCertifiedInsuranceModule.dispatch_eq_of_opcode hCode
  have hPeek : peekPoolKind ACC_MEM_LO st = .ok k st :=
    peek_on_linked (reg := reg) (d := d) (fb := fb) (linked := linked) (caller := caller) (stack := stack) S sp
  obtain ⟨hParse, hNc⟩ := fwd_parse10_valid hv h10
  have hCnt : decide (UInt64.ofNat S.slots.specs.length ≥ 10) = true := decide_eq_true (UInt64.le_iff_toNat_le.mpr
    (((UInt64.toNat_ofNat' ..).trans (Nat.mod_eq_of_lt hv.lenLt64)).symm ▸ h10))
  have hNd (j : Nat) (hj : j < 10) :
      InsuranceModule.requireNonDup (accPtr ACC_MEM_LO S.slots.specs j) st = .ok () st :=
    hv.requireNonDup_at (Nat.lt_of_lt_of_le hj h10)
      (of_decide_eq_true (S.full ⟨j, Nat.lt_of_lt_of_le hj wm_len_ge10⟩ hj)) _
  have hFull : ∀ p : WithdrawPos, S.slots.nonDup (withdrawIndex w p) = true := fun p => by
    apply S.full
    cases p
    all_goals simp [withdrawIndex]
  have hDec0 := Query.decodeSlots S.slots (l := 9) (withdrawIndex w) hFull (t := s0) (fun _ _ => rfl) hLen9
  have hDecSt := Query.decodeSlots S.slots (l := 9) (withdrawIndex w) hFull (t := st) (fun _ _ => rfl) hLen9
  have hEnough : decide ((Query.slotCursor S.slots (withdrawIndex w)).ix.len ≥ 9) = true := by
    apply decide_eq_true
    apply UInt64.le_iff_toNat_le.mpr
    have hIxEq : (Query.slotCursor S.slots (withdrawIndex w)).ix.len.toNat = ix.size := S.slots.ixSlice_len_toNat
    rw [hIxEq]
    exact hLen9
  have hQ0 : (withdrawQuery k).run (Query.slotCursor S.slots (withdrawIndex w)) s0 = .ok rd s0 := by
    rw [(withdrawQuery k).valid hDec0 (withdraw_bounded k _ hLen9)]
    change Query.result s0 ((withdrawAction k).read.eval wargs) = _
    rw [hRead]
    rfl
  have hQSt : (withdrawQuery k).run (Query.slotCursor S.slots (withdrawIndex w)) st = .ok rd st := by
    rw [(withdrawQuery k).valid hDecSt (withdraw_bounded k _ hLen9)]
    change Query.result st ((withdrawAction k).read.eval wargs) = _
    rw [hRead]
    rfl
  refine hDisp.trans ?_
  change (peekPoolKind ACC_MEM_LO >>= fun k' => handleWithdrawK k' ACC_MEM_LO) st = _
  rw [bind_ok hPeek]
  unfold handleWithdrawK
  refine (bind_ok hParse).trans ?_
  refine (bind_ok (require_succeeds _ _ _ hCnt)).trans ?_
  iterate 9 refine (bind_ok (hNc _ (by decide))).trans ?_
  iterate 10 refine (bind_ok (hNd _ (by decide))).trans ?_
  have hCurEq : (⟨fun i : WithdrawPos => match i with
      | .pool => accPtr ACC_MEM_LO S.slots.specs 0
      | .receipt => accPtr ACC_MEM_LO S.slots.specs (0 + 1)
      | .owner => accPtr ACC_MEM_LO S.slots.specs (0 + 1 + 1)
      | .dex => accPtr ACC_MEM_LO S.slots.specs (0 + 1 + 1 + 1)
      | .mkt => accPtr ACC_MEM_LO S.slots.specs (0 + 1 + 1 + 1 + 1)
      | .dest => accPtr ACC_MEM_LO S.slots.specs (0 + 1 + 1 + 1 + 1 + 1)
      | .mint => accPtr ACC_MEM_LO S.slots.specs (0 + 1 + 1 + 1 + 1 + 1 + 1)
      | .vault => accPtr ACC_MEM_LO S.slots.specs (0 + 1 + 1 + 1 + 1 + 1 + 1 + 1)
      | .token => accPtr ACC_MEM_LO S.slots.specs (0 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1)
      | .core => accPtr ACC_MEM_LO S.slots.specs (0 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1),
      ⟨afterAccsPtr ACC_MEM_LO S.slots.specs + 8, UInt64.ofNat ix.size⟩,
      afterAccsPtr ACC_MEM_LO S.slots.specs + 8 + UInt64.ofNat ix.size⟩ : Query.Cursor WithdrawPos) =
      Query.slotCursor S.slots (withdrawIndex w) := by
    congr 1
    funext i
    cases i
    all_goals rfl
  exact (congrArg (fun cur => (withdrawAction k).run InsuranceModule.getClockSlot cur st) hCurEq).trans
    (withdraw_route_steps hEnough hQ0 hQSt)

private theorem clock_txAlloc_eq {s t : SvmState} {r : UInt64}
    (h : InsuranceModule.getClockSlot s = .ok r t) : t.txDataAllocated = s.txDataAllocated := by
  unfold InsuranceModule.getClockSlot at h
  obtain ⟨_, s1, h1, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨_, s2, h2, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨_, s3, h3, h4⟩ := (bind_ok_iff ..).mp h
  cases h1
  obtain ⟨_, rfl⟩ := (require_ok_iff ..).mp h3
  obtain ⟨_, rfl⟩ := (loadU64_ok_iff ..).mp h4
  unfold sysGetClock at h2
  split at h2
  · cases h2
    rfl
  · split at h2
    · cases h2
    · cases h2
      rfl

private theorem clock_on_linked (S : StrictInput.Prefix 10 c wm sg ix pid) {sp : UInt64}
    (room : 889 ≤ sp.toNat ∧ sp.toNat ≤ STACK_MEM_HI.toNat) (align : sp.toNat % 8 = 0) :
    let s0 := { S.slots.sPre with stackSp := sp }
    let st := swapCpi runtime linked s0
    let clock : SolanaM UInt64 := fun s => InsuranceModule.getClockSlot (swapCpi runtime linked s)
    ∃ wClk, TxExecState (fun _ => False) clock s0 c.slot wClk ∧
      StackRoom wClk 849 ∧ wClk.stackSp.toNat % 8 = 0 ∧ CfgEq st wClk ∧ wClk.txDataAllocated = 0 := by
  let s0 := { S.slots.sPre with stackSp := sp }
  let st := swapCpi runtime linked s0
  have hSpEq : st.stackSp = sp := rfl
  have hSpLo : 889 ≤ st.stackSp.toNat := hSpEq ▸ room.1
  have hSpHi : st.stackSp.toNat ≤ STACK_MEM_HI.toNat := hSpEq ▸ room.2
  have hAlign : st.stackSp.toNat % 8 = 0 := hSpEq ▸ align
  have hRoomSt : StackRoom st 41 := ⟨by omega, hSpHi⟩
  have ck := (fwd_clock_of InsuranceModule.getClockSlot) st hRoomSt hAlign
  have hWhole : (InsuranceModule.getClockSlot >>= fun _ => pure ()) st = .ok () _ := (bind_ok ck.1.run).trans rfl
  obtain ⟨_, cfg0, _, _, tail⟩ := ins_clock (by omega) hWhole
  have hSp := congrArg UInt64.toNat ck.2
  have hForty : (40 : UInt64).toNat = 40 := rfl
  rw [u64_sub_toNat_noWrap (by omega)] at hSp
  refine ⟨_, ⟨ck.1.run, ck.1.mem, ck.1.spGe, ck.1.slotEq, ck.1.clockUnixTs, ck.1.clockEpoch⟩,
    ⟨by omega, by omega⟩, by omega, (SvmStep.ok.inj tail).2 ▸ cfg0, clock_txAlloc_eq ck.1.run⟩

private theorem mid_mem_frame (S : StrictInput.Prefix 10 c wm sg ix pid)
    (en : (wLoc).Enabled (fun _ _ => False) ⟨pid, wm, sg⟩ c.acctOrEmpty)
    {sp : UInt64} {wClk : SvmState}
    (hClkMem : MemStackOr { S.slots.sPre with stackSp := sp } wClk (fun _ => False))
    (rd : WithdrawRead) (plan : WithdrawPlan) :
    let b := S.slots
    let mid := (withdrawAction (poolOf c pool).kind).midState b (withdrawIndex w) wClk
      (withdrawPoolWrites rd c.slot plan).words (withdrawReceiptWrites rd c.slot plan).words
    MemStackOr (swapCpi runtime linked { b.sPre with stackSp := sp }) mid
      (moduleWrites (b.slotPtr 0) (b.slotPtr 1)) := by
  let b := S.slots
  have hEn := (withdraw_enabled S).mp en
  have hImg0 := (AccountImage.of_input (bundle10 S) (st := S.slots.sPre) rfl 0 rfl).2
  have hImg1 := (AccountImage.of_input (bundle10 S) (st := S.slots.sPre) rfl 1 rfl).2
  have h0Lt : (0 : Nat) < 10 := by decide
  have h1Lt : (1 : Nat) < 10 := by decide
  have hSpLen : 10 ≤ S.slots.specs.length := by
    rw [TxSlotBundle.specs, txAccSpecs_length]
    exact wm_len_ge10
  have hPReg := record S.slots.validInput (Nat.lt_of_lt_of_le h0Lt hSpLen)
    (of_decide_eq_true (S.full ⟨0, Nat.lt_of_lt_of_le h0Lt wm_len_ge10⟩ h0Lt))
    (UInt64.le_iff_toNat_le.mpr (hImg0.size.symm ▸ hEn.poolSize))
  have hRReg := record S.slots.validInput (Nat.lt_of_lt_of_le h1Lt hSpLen)
    (of_decide_eq_true (S.full ⟨1, Nat.lt_of_lt_of_le h1Lt wm_len_ge10⟩ h1Lt))
    (UInt64.le_iff_toNat_le.mpr (hImg1.size.symm ▸ Nat.le_of_eq hEn.recSize.symm))
  dsimp only
  intro ptr hx
  have h1 : wClk.mem ptr = S.slots.sPre.mem ptr := hClkMem ptr fun hm => hx (hm.elim Or.inl False.elim)
  have hPSub : (dataPtr (S.slots.slotPtr 0) + InsPoolOff.totalShares).toNat + (8 : UInt64).toNat ≤ 2 ^ 64 := by
    have hlt := hPReg.span.2
    have hSzEq : InsPool.size.toNat = InsPoolOff.size.toNat := rfl
    have hfit : InsPoolOff.totalShares.toNat + (8 : UInt64).toNat ≤ InsPoolOff.size.toNat := by decide
    have hEq : dataPtr (S.slots.slotPtr 0) = dataPtr (accPtr ACC_MEM_LO S.slots.specs 0) := rfl
    rw [hEq, u64_add_toNat_noWrap (by omega)]
    omega
  have hNP : ¬ SymExec.WSpan (dataPtr (S.slots.slotPtr 0) + InsPoolOff.totalShares) 8 ptr := fun hm =>
    hx (Or.inr (Or.inr ((SymExec.WSpan.iff_inSpan hPSub).mp hm)))
  have hNR : ¬ SymExec.WSpan (dataPtr (S.slots.slotPtr 1)) InsRecOff.size.toNat ptr := fun hm =>
    hx (Or.inr (Or.inl ((SymExec.WSpan.iff_inSpan (Nat.le_of_lt hRReg.span.2)).mp hm)))
  have notR (off : UInt64) (fit : off.toNat + 8 ≤ InsRecOff.size.toNat) :
      ¬ SymExec.WSpan (dataPtr (S.slots.slotPtr 1) + off) 8 ptr :=
    SymExec.WSpan.not_of_shift fun hm => hNR (SymExec.WSpan.mono hm fit)
  dsimp only [Query.CpiUpdate2.midState, withdrawAction, withdrawPoolWrites, withdrawReceiptWrites,
    Writes.put, Writes.nil, Contract.writeWords, TxSlotBundle.dataPtr, withdrawIndex]
  rw [SymExec.mem_writeU64_of_not_wspan _ _ (notR InsRecOff.exitCapPayout (by decide)),
    SymExec.mem_writeU64_of_not_wspan _ _ (notR InsRecOff.withdrawUnlockSlot (by decide)),
    SymExec.mem_writeU64_of_not_wspan _ _ (notR InsRecOff.withdrawRequestSlot (by decide)),
    SymExec.mem_writeU64_of_not_wspan _ _ (notR InsRecOff.pendingWithdrawShares (by decide)),
    SymExec.mem_writeU64_of_not_wspan _ _ (notR InsRecOff.minShares (by decide)),
    SymExec.mem_writeU64_of_not_wspan _ _ (notR InsRecOff.shares (by decide)),
    SymExec.mem_writeU64_of_not_wspan _ _ hNP]
  exact h1

private theorem pay_le_mkt_cash
    (S : StrictInput.Prefix 10 c wm sg ix pid)
    (en : (wLoc).Enabled (fun _ _ => False) ⟨pid, wm, sg⟩ c.acctOrEmpty)
    (posPay : 0 < pay) :
    pay ≤ byteArrayReadU64 (c.acctOrEmpty mkt).data
      (PromiseCoreDebitFwd.bucket (poolOf c pool).kind).cash.toNat := by
  have hEn := (withdraw_enabled S).mp en
  have hMatch := matching_of_pos_payout posPay
  have hLeTot : ixReq ix ≤ (poolOf c pool).totalShares := UInt64.le_trans hEn.reqLeShares hEn.sharesLeTotal
  have hPayLeLive : pay ≤ withdrawLivePayout c pool mkt ix := by
    unfold withdrawPayout
    split
    · exact UInt64.le_refl _
    · exact UInt64.le_of_lt (UInt64.not_le.mp ‹_›)
  have hFit : floorMulDiv (ixReq ix).toNat (withdrawCash c pool mkt).toNat (poolOf c pool).totalShares.toNat < 2 ^ 64 :=
    Nat.lt_of_le_of_lt (floorMulDiv_le_right _ _ _ (UInt64.le_iff_toNat_le.mp hLeTot))
      (withdrawCash c pool mkt).toNat_lt
  have hLiveLeCash : withdrawLivePayout c pool mkt ix ≤ withdrawCash c pool mkt := by
    apply UInt64.le_iff_toNat_le.mpr
    rw [withdrawLivePayout, UInt64.toNat_ofNat', Nat.mod_eq_of_lt hFit]
    exact floorMulDiv_le_right _ _ _ (UInt64.le_iff_toNat_le.mp hLeTot)
  have hCashEq : withdrawCash c pool mkt =
      byteArrayReadU64 (c.acctOrEmpty mkt).data (PromiseCoreDebitFwd.bucket (poolOf c pool).kind).cash.toNat := by
    simp only [withdrawCash, hMatch, ↓reduceIte]
    unfold poolCashOff PromiseCoreDebitFwd.bucket PromiseCoreDebitFwd.insurance PromiseCoreDebitFwd.buffer
    split
    all_goals rfl
  exact hCashEq ▸ UInt64.le_trans hPayLeLive hLiveLeCash

/-- Staged-CPI context right before `cpiWithdrawInsurance`, shared by `withdraw_core_inputs`,
    `withdraw_after_run`, and `withdraw_cpi_writeback` (for both instant and delayed pools). -/
private structure StagedCtx (S : StrictInput.Prefix 10 c wm sg ix pid)
    (sp : UInt64) (v : SvmState) : Prop where
  vRoom : StackRoom v 737
  frameSV : MemStackOr (swapCpi runtime linked { S.slots.sPre with stackSp := sp }) v
    (moduleWrites (S.slots.slotPtr 0) (S.slots.slotPtr 1))
  cfgSV : CfgEq (swapCpi runtime linked { S.slots.sPre with stackSp := sp }) v
  validSt : ValidSerializedInput (swapCpi runtime linked { S.slots.sPre with stackSp := sp })
    ACC_MEM_LO S.slots.specs (UInt64.ofNat ix.size)
  h10 : 10 ≤ S.slots.specs.length
  nd10 : ∀ j (hj : j < 10), (S.slots.specs[j]'(Nat.lt_of_lt_of_le hj h10)).isDup = false
  poolReg : Region ACC_MEM_LO S.slots.specs 0 (S.slots.dataPtr 0) InsPoolOff.size
  recReg : Region ACC_MEM_LO S.slots.specs 1 (S.slots.dataPtr 1) InsRecOff.size
  headers : ∀ j, j < 10 →
    inAccMem (S.slots.slotPtr j) 88 ∧ Avoids (S.slots.slotPtr j) 88
      (moduleWrites (S.slots.slotPtr 0) (S.slots.slotPtr 1))
  txInv : TxInv c wm sg ix pid runtime linked v
  distinct : (List.map (accKey v)
    [S.slots.slotPtr 3, S.slots.slotPtr 4, S.slots.slotPtr 0, S.slots.slotPtr 5,
     S.slots.slotPtr 6, S.slots.slotPtr 7, S.slots.slotPtr 8]).Nodup
  slots : ∀ e ∈ withdrawEntries (S.slots.slotPtr 3) (S.slots.slotPtr 4) (S.slots.slotPtr 0)
    (S.slots.slotPtr 5) (S.slots.slotPtr 6) (S.slots.slotPtr 7) (S.slots.slotPtr 8),
    AgaveAuto.CallerSlotConsistent v e.1 (e.2.1 != 0)

private abbrev withdrawCallViews (S : StrictInput.Prefix 10 c wm sg ix pid) : List AccountView :=
  [S.slots.slotPtr 3, S.slots.slotPtr 4, S.slots.slotPtr 0, S.slots.slotPtr 5,
   S.slots.slotPtr 6, S.slots.slotPtr 7, S.slots.slotPtr 8]

private theorem callIdx (S : StrictInput.Prefix 10 c wm sg ix pid) :
    ∀ z ∈ withdrawCallViews S, ∃ j : Fin 7, S.slots.slotPtr (withdrawRoute j).1.val = z :=
  fun _ hz => List.mem_ofFn.mp
    (show _ ∈ List.ofFn (fun j : Fin 7 => S.slots.slotPtr (withdrawRoute j).1.val) from hz)

private theorem StagedCtx.callHdrs {S : StrictInput.Prefix 10 c wm sg ix pid} {sp : UInt64} {v : SvmState}
    (ctx : StagedCtx (reg := reg) (d := d) (fb := fb) (linked := linked)
      (caller := caller) (stack := stack) S sp v) :
    ∀ z ∈ withdrawCallViews S, inAccMem z 88 := fun z hz =>
  let ⟨j, eq⟩ := callIdx S z hz
  eq ▸ (ctx.headers _ (withdrawRoute j).1.isLt).1

private theorem StagedCtx.geometry {S : StrictInput.Prefix 10 c wm sg ix pid} {sp : UInt64} {v u : SvmState}
    (ctx : StagedCtx (reg := reg) (d := d) (fb := fb) (linked := linked)
      (caller := caller) (stack := stack) S sp v)
    (wire : CpiInvokeSpec v u (withdrawLayout v.stackSp (S.slots.slotPtr 3) (S.slots.slotPtr 4) (S.slots.slotPtr 0)
        (S.slots.slotPtr 5) (S.slots.slotPtr 6) (S.slots.slotPtr 7) (S.slots.slotPtr 8)).call
      (S.slots.slotPtr 9) ⟨v.stackSp - 736 + 544, 9⟩
      (withdrawEntries (S.slots.slotPtr 3) (S.slots.slotPtr 4) (S.slots.slotPtr 0)
        (S.slots.slotPtr 5) (S.slots.slotPtr 6) (S.slots.slotPtr 7) (S.slots.slotPtr 8))
      (withdrawCallViews S)) :
    CpiSlotsGeom
      (expectedCpiInfosList v
        (withdrawLayout v.stackSp (S.slots.slotPtr 3) (S.slots.slotPtr 4) (S.slots.slotPtr 0)
          (S.slots.slotPtr 5) (S.slots.slotPtr 6) (S.slots.slotPtr 7) (S.slots.slotPtr 8)).call.infosPtr
        (withdrawCallViews S))
      (withdrawCallViews S) :=
  serialized_geometry ctx.validSt (v := v) (views := withdrawCallViews S)
    (fun z hz => let ⟨j, eq⟩ := callIdx S z hz
      ⟨_, Nat.lt_of_lt_of_le (withdrawRoute j).1.isLt ctx.h10, ctx.nd10 _ (withdrawRoute j).1.isLt, eq.symm⟩)
    (fun z hz => by
      obtain ⟨j, rfl⟩ := callIdx S z hz
      exact (HdrEq.of_avoids ctx.frameSV (ctx.headers _ (withdrawRoute j).1.isLt).1
        (ctx.headers _ (withdrawRoute j).1.isLt).2).dataLen)
    ctx.distinct wire.infosEnd

private theorem withdraw_core_forwarded
    (S : StrictInput.Prefix 10 c wm sg ix pid)
    {sp : UInt64} {v u cs : SvmState}
    (ctx : StagedCtx (reg := reg) (d := d) (fb := fb) (linked := linked)
      (caller := caller) (stack := stack) S sp v)
    (wire : CpiInvokeSpec v u (withdrawLayout v.stackSp (S.slots.slotPtr 3) (S.slots.slotPtr 4) (S.slots.slotPtr 0)
        (S.slots.slotPtr 5) (S.slots.slotPtr 6) (S.slots.slotPtr 7) (S.slots.slotPtr 8)).call
      (S.slots.slotPtr 9) ⟨v.stackSp - 736 + 544, 9⟩
      (withdrawEntries (S.slots.slotPtr 3) (S.slots.slotPtr 4) (S.slots.slotPtr 0)
        (S.slots.slotPtr 5) (S.slots.slotPtr 6) (S.slots.slotPtr 7) (S.slots.slotPtr 8))
      (withdrawCallViews S))
    (priv : cpiPrivilegesValid u.mem
      ((withdrawLayout v.stackSp (S.slots.slotPtr 3) (S.slots.slotPtr 4) (S.slots.slotPtr 0)
        (S.slots.slotPtr 5) (S.slots.slotPtr 6) (S.slots.slotPtr 7) (S.slots.slotPtr 8)).call.inv u) = true)
    {inner : VerifyCpiHandler} {linked' : List (List UInt8)}
    {ret : (UInt64 → UInt8) → CpiInvocation → Option (List UInt8 × List UInt8)}
    (hRun : marshalCpiCalleeStateWith core u.mem
      ((withdrawLayout v.stackSp (S.slots.slotPtr 3) (S.slots.slotPtr 4) (S.slots.slotPtr 0)
        (S.slots.slotPtr 5) (S.slots.slotPtr 6) (S.slots.slotPtr 7) (S.slots.slotPtr 8)).call.inv u)
      inner linked' ret = some cs)
    (j : Fin 7) :
    let e := withdrawRoute j
    let b10 := bundle10 S
    let st := swapCpi runtime linked { S.slots.sPre with stackSp := sp }
    let L := withdrawLayout v.stackSp (S.slots.slotPtr 3) (S.slots.slotPtr 4) (S.slots.slotPtr 0)
      (S.slots.slotPtr 5) (S.slots.slotPtr 6) (S.slots.slotPtr 7) (S.slots.slotPtr 8)
    Forwarded st u cs (S.slots.slotPtr e.1.val)
      (accPtr ACC_MEM_LO (cpiCalleeAccSpecs u.mem (L.call.inv u)) j.val) e.2.1 e.2.2 ∧
    accKey st (S.slots.slotPtr e.1.val) = b10.key e.1 ∧
    AccountImage st (S.slots.slotPtr e.1.val) (b10.acct e.1) := by
  obtain ⟨hdr, clean⟩ := ctx.headers (withdrawRoute j).1.val (withdrawRoute j).1.isLt
  exact ⟨Forwarded.of_ordered wire ctx.vRoom.2 priv rfl ctx.callHdrs ctx.distinct hRun
    (Forwarded.route_entry (fun r : Fin 10 => S.slots.slotPtr r.val) withdrawRoute rfl j)
    (HdrEq.of_avoids ctx.frameSV hdr clean) ctx.slots,
    AccountImage.of_input (bundle10 S) (st := swapCpi runtime linked { S.slots.sPre with stackSp := sp })
      rfl (withdrawRoute j).1 rfl⟩

private theorem withdraw_core_image
    (S : StrictInput.Prefix 10 c wm sg ix pid)
    {sp : UInt64} {v u cs : SvmState}
    (ctx : StagedCtx (reg := reg) (d := d) (fb := fb) (linked := linked)
      (caller := caller) (stack := stack) S sp v)
    (wire : CpiInvokeSpec v u (withdrawLayout v.stackSp (S.slots.slotPtr 3) (S.slots.slotPtr 4) (S.slots.slotPtr 0)
        (S.slots.slotPtr 5) (S.slots.slotPtr 6) (S.slots.slotPtr 7) (S.slots.slotPtr 8)).call
      (S.slots.slotPtr 9) ⟨v.stackSp - 736 + 544, 9⟩
      (withdrawEntries (S.slots.slotPtr 3) (S.slots.slotPtr 4) (S.slots.slotPtr 0)
        (S.slots.slotPtr 5) (S.slots.slotPtr 6) (S.slots.slotPtr 7) (S.slots.slotPtr 8))
      (withdrawCallViews S))
    (priv : cpiPrivilegesValid u.mem
      ((withdrawLayout v.stackSp (S.slots.slotPtr 3) (S.slots.slotPtr 4) (S.slots.slotPtr 0)
        (S.slots.slotPtr 5) (S.slots.slotPtr 6) (S.slots.slotPtr 7) (S.slots.slotPtr 8)).call.inv u) = true)
    {inner : VerifyCpiHandler} {linked' : List (List UInt8)}
    {ret : (UInt64 → UInt8) → CpiInvocation → Option (List UInt8 × List UInt8)}
    (hRun : marshalCpiCalleeStateWith core u.mem
      ((withdrawLayout v.stackSp (S.slots.slotPtr 3) (S.slots.slotPtr 4) (S.slots.slotPtr 0)
        (S.slots.slotPtr 5) (S.slots.slotPtr 6) (S.slots.slotPtr 7) (S.slots.slotPtr 8)).call.inv u)
      inner linked' ret = some cs)
    (j : Fin 7) (ne0 : (withdrawRoute j).1.val ≠ 0) (ne1 : (withdrawRoute j).1.val ≠ 1)
    {len : UInt64} (sz : ((bundle10 S).acct (withdrawRoute j).1).data.size = len.toNat) :
    let L := withdrawLayout v.stackSp (S.slots.slotPtr 3) (S.slots.slotPtr 4) (S.slots.slotPtr 0)
      (S.slots.slotPtr 5) (S.slots.slotPtr 6) (S.slots.slotPtr 7) (S.slots.slotPtr 8)
    AccountImage cs (accPtr ACC_MEM_LO (cpiCalleeAccSpecs u.mem (L.call.inv u)) j.val)
      ((bundle10 S).acct (withdrawRoute j).1) := by
  obtain ⟨f, _, img⟩ := withdraw_core_forwarded S ctx wire priv hRun j
  let idx := (withdrawRoute j).1
  have regJ := record ctx.validSt (Nat.lt_of_lt_of_le idx.isLt ctx.h10) (ctx.nd10 idx.val idx.isLt)
    (UInt64.le_of_eq (img.length sz).symm)
  have clean := Avoids.spans₂ (regJ.disjoint ctx.recReg ctx.validSt ne1)
    (regJ.disjoint (ctx.poolReg.field (off := InsPoolOff.totalShares) (n := 8) (by decide)) ctx.validSt ne0)
  have hBefore : AccMemUnchanged (swapCpi runtime linked { S.slots.sPre with stackSp := sp }) u
      (S.slots.dataPtr idx.val) len := fun ptr within =>
    (ctx.frameSV.accMemUnchanged regJ.span clean ptr within).trans
      (wire.above ptr (Nat.le_trans ctx.vRoom.2 (Nat.le_trans regJ.span.1 within.1))).symm
  exact f.image img sz ⟨Nat.le_trans (by decide) regJ.span.1, regJ.span.2⟩ hBefore

private theorem dex_fields_eq (ba : ByteArray) :
    (Dex.readBytes ba).magic = byteArrayReadU32 ba 0 ∧
    (Dex.readBytes ba).vaultBump = byteArrayRead ba Dex.vaultBumpOff.toNat ∧
    (Dex.readBytes ba).decimals = byteArrayRead ba Dex.decimalsOff.toNat ∧
    (Dex.readBytes ba).quoteMint = byteArrayReadPubkey ba Dex.quoteMintOff.toNat ∧
    (Dex.readBytes ba).vaultPda = byteArrayReadPubkey ba Dex.vaultPdaOff.toNat ∧
    (Dex.readBytes ba).vaultBalance = byteArrayReadU64 ba Dex.vaultBalanceOff.toNat ∧
    (Dex.readBytes ba).totalInsurance = byteArrayReadU64 ba Dex.totalInsuranceOff.toNat ∧
    (Dex.readBytes ba).totalBuffer = byteArrayReadU64 ba Dex.totalBufferOff.toNat :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem mkt_fields_eq (ba : ByteArray) :
    (Market.readBytes ba).magic = byteArrayReadU32 ba 0 ∧
    (Market.readBytes ba).dex = byteArrayReadPubkey ba Market.dexOff.toNat ∧
    (Market.readBytes ba).insuranceAuth = byteArrayReadPubkey ba Market.insuranceAuthOff.toNat ∧
    (Market.readBytes ba).bufferAuth = byteArrayReadPubkey ba Market.bufferAuthOff.toNat :=
  ⟨rfl, rfl, rfl, rfl⟩

private theorem debit_checks_of_forwarded
    {b : TxSlotBundle c wm sg ix pid 10} {k : UInt8} {s u cs : SvmState} {views : List SerializedAccSpec}
    (ledger : CoreLedger b stack linked pay)
    (hKindEq : k = byteArrayRead (b.acct 0).data InsPoolOff.poolKind.toNat)
    (hMktOwn : (b.acct 4).owner = b.key 9)
    (hMktMag : (Market.readBytes (b.acct 4).data).magic = MAGIC_MARKET)
    (hPayLeCash : pay ≤ byteArrayReadU64 (b.acct 4).data (PromiseCoreDebitFwd.bucket k).cash.toNat)
    (posPay : 0 < pay)
    (layout : CalleeEntry cs views 9) (vlen : views.length = 7)
    (hFwd : ∀ j : Fin 7, let e := withdrawRoute j
      Forwarded s u cs (b.slotPtr e.1.val) (accPtr ACC_MEM_LO views j.val) e.2.1 e.2.2 ∧
      accKey s (b.slotPtr e.1.val) = b.key e.1 ∧
      AccountImage s (b.slotPtr e.1.val) (b.acct e.1))
    (hImgOf : ∀ j : Fin 7, (withdrawRoute j).1.val ≠ 0 → (withdrawRoute j).1.val ≠ 1 → ∀ {len : UInt64},
      (b.acct (withdrawRoute j).1).data.size = len.toNat →
      AccountImage cs (accPtr ACC_MEM_LO views j.val) (b.acct (withdrawRoute j).1))
    (hProgEq : readPubkey cs (afterAccsPtr ACC_MEM_LO views + 8 + 9) = b.key 9)
    (hAmt : cs.readU64 (afterAccsPtr ACC_MEM_LO views + 8 + 1) = pay)
    (callerPid : cs.callerProgramId = pubkeyToBytes (b.key 9))
    (hBudget : cs.txDataAllocated ≤ MAX_TX_DATA_ALLOC)
    (hDirect : ¬ cs.linkedCalleeProgs.contains (pubkeyToBytes splTokenProgId)) :
    PromiseCoreDebitFwd.Checks cs views (PromiseCoreDebitFwd.bucket k) ∧
      PromiseCoreDebitFwd.Payment cs views := by
  have df := dex_fields_eq (b.acct 3).data
  have mf := mkt_fields_eq (b.acct 4).data
  have hLt7 (r : Nat) (hr : r < 7) : r < views.length := vlen.symm ▸ hr
  have hKeyEq (j : Fin 7) : accKey cs (accPtr ACC_MEM_LO views j.val) = b.key (withdrawRoute j).1 :=
    (hFwd j).1.key.trans (hFwd j).2.1
  have hImgDex : AccountImage cs (accPtr ACC_MEM_LO views 0) (b.acct 3) :=
    hImgOf 0 (by decide) (by decide) ledger.dexSize
  have hImgMkt : AccountImage cs (accPtr ACC_MEM_LO views 1) (b.acct 4) :=
    hImgOf 1 (by decide) (by decide) ledger.mktSize
  have hImgDst : AccountImage cs (accPtr ACC_MEM_LO views 3) (b.acct 5) :=
    hImgOf 3 (by decide) (by decide) (len := 165) ledger.transfer.dstSize
  have hImgMint : AccountImage cs (accPtr ACC_MEM_LO views 4) (b.acct 6) :=
    hImgOf 4 (by decide) (by decide) (len := 82) ledger.transfer.mintSize
  have hImgV : AccountImage cs (accPtr ACC_MEM_LO views 5) (b.acct 7) :=
    hImgOf 5 (by decide) (by decide) (len := 165) ledger.transfer.srcSize
  have rDex := hImgDex.recordRegion layout (hLt7 0 (by decide)) ledger.dexSize
  have rMkt := hImgMkt.recordRegion layout (hLt7 1 (by decide)) ledger.mktSize
  have hTokKey : accKey cs (accPtr ACC_MEM_LO views 6) = splTokenProgId :=
    (hKeyEq 6).trans ledger.tokenProg
  have hBktFacts :
      readPubkey cs (dataPtr (accPtr ACC_MEM_LO views 1) + (PromiseCoreDebitFwd.bucket k).authority) = b.key 0 ∧
      cs.readU64 (dataPtr (accPtr ACC_MEM_LO views 1) + (PromiseCoreDebitFwd.bucket k).cash) =
        byteArrayReadU64 (b.acct 4).data (PromiseCoreDebitFwd.bucket k).cash.toNat ∧
      pay ≤ cs.readU64 (dataPtr (accPtr ACC_MEM_LO views 0) + (PromiseCoreDebitFwd.bucket k).total) := by
    have hAuthL : (if k == 0 then byteArrayReadPubkey (b.acct 4).data Market.insuranceAuthOff.toNat
        else byteArrayReadPubkey (b.acct 4).data Market.bufferAuthOff.toNat) = b.key 0 := by
      have hA := ledger.authority
      rw [← hKindEq, mf.2.2.1, mf.2.2.2] at hA
      exact hA
    have hTotL : pay ≤ if k == 0 then byteArrayReadU64 (b.acct 3).data Dex.totalInsuranceOff.toNat
        else byteArrayReadU64 (b.acct 3).data Dex.totalBufferOff.toNat := by
      have hT := ledger.dexTotal
      rw [← hKindEq, df.2.2.2.2.2.2.1, df.2.2.2.2.2.2.2] at hT
      exact hT
    unfold PromiseCoreDebitFwd.bucket PromiseCoreDebitFwd.insurance PromiseCoreDebitFwd.buffer
    by_cases hk0 : k == 0
    · simp only [hk0, ↓reduceIte] at hAuthL hTotL ⊢
      refine ⟨(rb_pubkey_of_mem (hImgMkt.data ledger.mktSize) rMkt.span (off := Market.insuranceAuthOff)
        (by decide)).symm.trans hAuthL,
        (rb_u64_of_mem (hImgMkt.data ledger.mktSize) rMkt.span (off := Market.insuranceOff) (by decide)).symm,
        (rb_u64_of_mem (hImgDex.data ledger.dexSize) rDex.span (off := Dex.totalInsuranceOff) (by decide)) ▸ hTotL⟩
    · simp only [hk0, Bool.false_eq_true, ↓reduceIte] at hAuthL hTotL ⊢
      refine ⟨(rb_pubkey_of_mem (hImgMkt.data ledger.mktSize) rMkt.span (off := Market.bufferAuthOff)
        (by decide)).symm.trans hAuthL,
        (rb_u64_of_mem (hImgMkt.data ledger.mktSize) rMkt.span (off := Market.bufferOff) (by decide)).symm,
        (rb_u64_of_mem (hImgDex.data ledger.dexSize) rDex.span (off := Dex.totalBufferOff) (by decide)) ▸ hTotL⟩
  have hMktMagCs : cs.readU32 (dataPtr (accPtr ACC_MEM_LO views 1)) = MAGIC_MARKET := by
    have eq1 := rb_u32_of_mem (hImgMkt.data ledger.mktSize) rMkt.span (off := 0) (by decide)
    rw [u64_add_0] at eq1
    exact eq1.symm.trans (mf.1.symm.trans hMktMag)
  have hDexMagCs : cs.readU32 (dataPtr (accPtr ACC_MEM_LO views 0)) = MAGIC_DEX := by
    have eq1 := rb_u32_of_mem (hImgDex.data ledger.dexSize) rDex.span (off := 0) (by decide)
    rw [u64_add_0] at eq1
    exact eq1.symm.trans (df.1.symm.trans ledger.dexMagic)
  refine ⟨⟨layout.valid, vlen ▸ Nat.le_refl _, fun j hj => layout.full j (hLt7 j hj), (hFwd 2).1.sign (by decide),
    fun j hj => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
      rcases hj with rfl | rfl | rfl | rfl
      · exact (hFwd 0).1.write (by decide)
      · exact (hFwd 1).1.write (by decide)
      · exact (hFwd 3).1.write (by decide)
      · exact (hFwd 5).1.write (by decide),
    fun j hj => match j, hj with
      | 0, _ => ((hFwd 0).1.owner.trans (hFwd 0).2.2.owner).trans (ledger.dexOwner.trans hProgEq.symm)
      | 1, _ => ((hFwd 1).1.owner.trans (hFwd 1).2.2.owner).trans (hMktOwn.trans hProgEq.symm),
    hImgDex.length ledger.dexSize, hDexMagCs, hImgMkt.length ledger.mktSize, hMktMagCs,
    (hKeyEq 0).trans ((mf.2.1.symm.trans ledger.mktDex).symm.trans
      (rb_pubkey_of_mem (hImgMkt.data ledger.mktSize) rMkt.span (off := Market.dexOff) (by decide))),
    hBktFacts.1.symm ▸ ledger.poolNonzero, (hKeyEq 2).trans hBktFacts.1.symm, hTokKey,
    (hKeyEq 4).trans ((df.2.2.2.1.symm.trans ledger.dexMint).symm.trans
      (rb_pubkey_of_mem (hImgDex.data ledger.dexSize) rDex.span (off := Dex.quoteMintOff) (by decide))),
    (hKeyEq 5).trans ((df.2.2.2.2.1.symm.trans ledger.dexVault).symm.trans
      (rb_pubkey_of_mem (hImgDex.data ledger.dexSize) rDex.span (off := Dex.vaultPdaOff) (by decide))),
    hImgMint.owner.trans ledger.transfer.mintOwner, hImgV.owner.trans ledger.transfer.srcOwner,
    layout.distinctKeys (hLt7 3 (by decide)) (hLt7 5 (by decide)) (by decide), hAmt ▸ posPay,
    hAmt ▸ hBktFacts.2.1.symm ▸ hPayLeCash, hAmt ▸ hBktFacts.2.2,
    hAmt ▸ (rb_u64_of_mem (hImgDex.data ledger.dexSize) rDex.span (off := Dex.vaultBalanceOff) (by decide)) ▸
      (df.2.2.2.2.2.1 ▸ ledger.dexBalance)⟩, ?_⟩
  have k0 : readPubkey cs (keyPtr (accPtr ACC_MEM_LO views 0)) = b.key 3 := hKeyEq 0
  have k4 : accKey cs (accPtr ACC_MEM_LO views 4) = b.key 6 := hKeyEq 4
  have k5 : accKey cs (accPtr ACC_MEM_LO views 5) = b.key 7 := hKeyEq 5
  refine ⟨layout.transfer (hLt7 6 (by decide)) (hLt7 5 (by decide)) (hLt7 4 (by decide)) (hLt7 3 (by decide))
    (hLt7 5 (by decide)) (by decide) hTokKey ((hFwd 5).1.write (by decide)) ((hFwd 3).1.write (by decide))
    hImgV hImgMint hImgDst ?_ hBudget hDirect, ?_, k5.symm ▸ ledger.vaultCurve⟩
  · rw [k4, k5, hAmt,
      (rb_u8_of_mem (hImgDex.data ledger.dexSize) (off := Dex.decimalsOff) (by decide)).symm, ← df.2.2.1]
    exact ledger.transfer
  · rw [k0, (rb_u8_of_mem (hImgDex.data ledger.dexSize) (off := Dex.vaultBumpOff) (by decide)).symm,
      ← df.2.1, callerPid, k5]
    exact ledger.vaultPda

private theorem withdraw_core_inputs
    (S : StrictInput.Prefix 10 c wm sg ix pid)
    (en : (wLoc).Enabled (fun _ _ => False) ⟨pid, wm, sg⟩ c.acctOrEmpty)
    (posPay : 0 < pay)
    (ledger : CoreLedger (bundle10 S) stack linked pay)
    {sp : UInt64} {v u : SvmState}
    (ctx : StagedCtx (reg := reg) (d := d) (fb := fb) (linked := linked)
      (caller := caller) (stack := stack) S sp v)
    (hAlloc : u.txDataAllocated ≤ MAX_TX_DATA_ALLOC)
    (wire : CpiInvokeSpec v u (withdrawLayout v.stackSp (S.slots.slotPtr 3) (S.slots.slotPtr 4) (S.slots.slotPtr 0)
        (S.slots.slotPtr 5) (S.slots.slotPtr 6) (S.slots.slotPtr 7) (S.slots.slotPtr 8)).call
      (S.slots.slotPtr 9) ⟨v.stackSp - 736 + 544, 9⟩
      (withdrawEntries (S.slots.slotPtr 3) (S.slots.slotPtr 4) (S.slots.slotPtr 0)
        (S.slots.slotPtr 5) (S.slots.slotPtr 6) (S.slots.slotPtr 7) (S.slots.slotPtr 8))
      (withdrawCallViews S))
    (bytes : memReadBytes u.mem
      ((withdrawLayout v.stackSp (S.slots.slotPtr 3) (S.slots.slotPtr 4) (S.slots.slotPtr 0)
        (S.slots.slotPtr 5) (S.slots.slotPtr 6) (S.slots.slotPtr 7) (S.slots.slotPtr 8)).call.inv u).dataPtr 9 =
      [poolWithdrawOp (poolOf c pool).kind] ++ u64ToLeBytes pay)
    (priv : cpiPrivilegesValid u.mem
      ((withdrawLayout v.stackSp (S.slots.slotPtr 3) (S.slots.slotPtr 4) (S.slots.slotPtr 0)
        (S.slots.slotPtr 5) (S.slots.slotPtr 6) (S.slots.slotPtr 7) (S.slots.slotPtr 8)).call.inv u) = true) :
    PromiseCoreDebitFwd.Inputs reg d fb caller core stack linked u.mem
      ((withdrawLayout v.stackSp (S.slots.slotPtr 3) (S.slots.slotPtr 4) (S.slots.slotPtr 0)
        (S.slots.slotPtr 5) (S.slots.slotPtr 6) (S.slots.slotPtr 7) (S.slots.slotPtr 8)).call.inv u)
      (poolOf c pool).kind := by
  intro cs hRun
  let L := withdrawLayout v.stackSp (S.slots.slotPtr 3) (S.slots.slotPtr 4) (S.slots.slotPtr 0)
    (S.slots.slotPtr 5) (S.slots.slotPtr 6) (S.slots.slotPtr 7) (S.slots.slotPtr 8)
  have hEn := (withdraw_enabled S).mp en
  have hMatch := matching_of_pos_payout posPay
  have hMktOwn : (c.acctOrEmpty mkt).owner = core := by
    simp only [matching, Bool.and_eq_true, decide_eq_true_eq] at hMatch
    exact hMatch.1.1.1.trans hEn.poolCore.symm
  have hMktMag : (mktOf c mkt).magic = MAGIC_MARKET := by
    simp only [matching, Bool.and_eq_true, beq_iff_eq] at hMatch
    exact hMatch.1.2
  obtain ⟨res, nd⟩ := CpiSlotEffect.ordered wire ctx.vRoom.2 ctx.callHdrs rfl ctx.distinct
  have layout : CalleeEntry cs (cpiCalleeAccSpecs u.mem (L.call.inv u)) 9 := by
    have l := CalleeEntry.of_marshal hRun res nd
    rw [wire.dataLen] at l
    exact l
  have vlen : (cpiCalleeAccSpecs u.mem (L.call.inv u)).length = 7 := by
    rw [cpiCalleeAccSpecs_length res]
    rfl
  obtain ⟨_, _, _, callerPid, txAlloc, _⟩ := marshalCpiCalleeStateWith_elim hRun
  have hProgEq : readPubkey cs (afterAccsPtr ACC_MEM_LO (cpiCalleeAccSpecs u.mem (L.call.inv u)) + 8 + 9) = core := by
    have pg := marshalCpiCalleeState_progId hRun
    rw [wire.dataLen] at pg
    exact pg
  have hAmt : cs.readU64 (afterAccsPtr ACC_MEM_LO (cpiCalleeAccSpecs u.mem (L.call.inv u)) + 8 + 1) = pay :=
    (amount_packet ((marshal_packet hRun (n := 9) (by
      rw [wire.dataLen]
      exact (by decide : 9 ≤ (9 : UInt64).toNat))).trans bytes)).2
  have hDirect : ¬ cs.linkedCalleeProgs.contains (pubkeyToBytes splTokenProgId) := by
    have hLnk : cs.linkedCalleeProgs = linked := by
      unfold marshalCpiCalleeStateWith at hRun
      split at hRun
      · cases hRun
        rfl
      · cases hRun
    exact hLnk ▸ ledger.directToken
  exact debit_checks_of_forwarded (b := bundle10 S) (u := u) ledger rfl
    hMktOwn hMktMag (pay_le_mkt_cash S en posPay) posPay layout vlen
    (withdraw_core_forwarded S ctx wire priv hRun)
    (fun j h0 h1 => withdraw_core_image S ctx wire priv hRun j h0 h1)
    hProgEq hAmt callerPid (txAlloc ▸ hAlloc) hDirect

private theorem withdraw_after_run
    (S : StrictInput.Prefix 10 c wm sg ix pid)
    (en : (wLoc).Enabled (fun _ _ => False) ⟨pid, wm, sg⟩ c.acctOrEmpty)
    (posPay : 0 < pay)
    (ledger : CoreLedger (bundle10 S) stack linked pay)
    (cfg : Registered core reg fb caller stack)
    {sp : UInt64} {wClk : SvmState}
    (hClkRoom : StackRoom wClk 849)
    (hClkMem : MemStackOr { S.slots.sPre with stackSp := sp } wClk (fun _ => False))
    (hClkCfg : CfgEq (swapCpi runtime linked { S.slots.sPre with stackSp := sp }) wClk)
    (hClkAlloc : wClk.txDataAllocated = 0) :
    let k := (poolOf c pool).kind
    let rd := withdrawReadOf c pool receipt dex mkt dest vault token ix wm
    let plan := withdrawPlanOf c pool receipt dex mkt dest vault token ix wm
    let mid := (withdrawAction k).midState S.slots (withdrawIndex w) wClk
      (withdrawPoolWrites rd c.slot plan).words (withdrawReceiptWrites rd c.slot plan).words
    ∃ v u t post,
      StagedCtx (reg := reg) (d := d) (fb := fb) (linked := linked) (caller := caller) (stack := stack) S sp v ∧
      MemStackOr mid v (fun _ => False) ∧
      (withdrawAction k).after rd c.slot plan (Query.slotCursor S.slots (withdrawIndex w)) mid = .ok () post ∧
      post.mem = t.mem ∧
      CpiForwardSpec v u t
        (withdrawLayout v.stackSp (S.slots.slotPtr 3) (S.slots.slotPtr 4) (S.slots.slotPtr 0)
          (S.slots.slotPtr 5) (S.slots.slotPtr 6) (S.slots.slotPtr 7) (S.slots.slotPtr 8)).call
        (S.slots.slotPtr 9) ⟨v.stackSp - 736 + 544, 9⟩
        (withdrawEntries (S.slots.slotPtr 3) (S.slots.slotPtr 4) (S.slots.slotPtr 0)
          (S.slots.slotPtr 5) (S.slots.slotPtr 6) (S.slots.slotPtr 7) (S.slots.slotPtr 8))
        (withdrawCallViews S) 736 ∧
      memReadBytes u.mem
        ((withdrawLayout v.stackSp (S.slots.slotPtr 3) (S.slots.slotPtr 4) (S.slots.slotPtr 0)
          (S.slots.slotPtr 5) (S.slots.slotPtr 6) (S.slots.slotPtr 7) (S.slots.slotPtr 8)).call.inv u).dataPtr 9 =
        [poolWithdrawOp k] ++ u64ToLeBytes pay ∧
      u.linkedCalleeProgs = v.linkedCalleeProgs := by
  let b10 := bundle10 S
  let k := (poolOf c pool).kind
  let rd := withdrawReadOf c pool receipt dex mkt dest vault token ix wm
  let plan := withdrawPlanOf c pool receipt dex mkt dest vault token ix wm
  let st := swapCpi runtime linked { S.slots.sPre with stackSp := sp }
  let mid := (withdrawAction k).midState S.slots (withdrawIndex w) wClk
    (withdrawPoolWrites rd c.slot plan).words (withdrawReceiptWrites rd c.slot plan).words
  have hEn := (withdraw_enabled S).mp en
  have hPoolSz := hEn.poolSize
  have hRecSz := hEn.recSize
  obtain ⟨wDex, wMkt, wDest, wVault, _⟩ := hEn.posPayoutGates posPay
  have hMidFrame : MemStackOr st mid (moduleWrites (S.slots.slotPtr 0) (S.slots.slotPtr 1)) :=
    mid_mem_frame S en hClkMem rd plan
  have hMidRoom : StackRoom mid 793 := hClkRoom.mono (by decide)
  obtain ⟨v, hVRoom, hVFrame, hVCfg, hVTab, hStage⟩ :=
    stage_forward 736 (S.slots.slotPtr 3) (S.slots.slotPtr 4) (S.slots.slotPtr 0) (S.slots.slotPtr 5)
      (S.slots.slotPtr 6) (S.slots.slotPtr 7) (S.slots.slotPtr 8) hMidRoom
  have hVAlloc : v.txDataAllocated = 0 := by
    have h0 := hStage (fun _ => pure ())
    cases h0
    exact hClkAlloc
  have hFrameSV : MemStackOr st v (moduleWrites (S.slots.slotPtr 0) (S.slots.slotPtr 1)) :=
    hMidFrame.trans_same (hVFrame.weaken fun _ h => h.elim)
  have hCfgSV : CfgEq st v := hClkCfg.trans hVCfg
  have hValidSt : ValidSerializedInput st ACC_MEM_LO S.slots.specs (UInt64.ofNat ix.size) :=
    LinkedCpiAuto.validSerializedInput_of_mem_eq (s0 := { S.slots.sPre with stackSp := sp })
      rfl (Contract.stack_input sp S.slots.validInput)
  have h10 : 10 ≤ S.slots.specs.length := by
    rw [TxSlotBundle.specs, txAccSpecs_length]
    exact wm_len_ge10
  have hNd10 (j : Nat) (hj : j < 10) : (S.slots.specs[j]'(Nat.lt_of_lt_of_le hj h10)).isDup = false :=
    of_decide_eq_true (S.full ⟨j, Nat.lt_of_lt_of_le hj wm_len_ge10⟩ hj)
  have hImg0Pre := (AccountImage.of_input b10 (st := st) rfl 0 rfl).2
  have hImg1Pre := (AccountImage.of_input b10 (st := st) rfl 1 rfl).2
  have hPoolLenSt : st.readU64 (S.slots.slotPtr 0 + ABI.accDataLenOffset) ≥ InsPoolOff.size :=
    UInt64.le_iff_toNat_le.mpr (hImg0Pre.size.symm ▸ hPoolSz)
  have hRecLenSt : st.readU64 (S.slots.slotPtr 1 + ABI.accDataLenOffset) = InsRecOff.size :=
    hImg1Pre.length hRecSz
  have hPoolReg := record hValidSt (Nat.lt_of_lt_of_le (by decide : 0 < 10) h10) (hNd10 0 (by decide)) hPoolLenSt
  have hRecReg := record hValidSt (Nat.lt_of_lt_of_le (by decide : 1 < 10) h10) (hNd10 1 (by decide))
    (UInt64.le_of_eq hRecLenSt.symm)
  have hHeaders (j : Nat) (hj : j < 10) :
      inAccMem (S.slots.slotPtr j) 88 ∧ Avoids (S.slots.slotPtr j) 88
        (moduleWrites (S.slots.slotPtr 0) (S.slots.slotPtr 1)) := by
    have lt := Nat.lt_of_lt_of_le hj h10
    have nd := hNd10 j hj
    refine ⟨(slot_bounds hValidSt lt nd).1.mono (Nat.le_add_right ..),
      (header_avoids hValidSt lt nd hRecReg).or ((header_avoids hValidSt lt nd hPoolReg).weaken ?_)⟩
    have nw := hPoolReg.span.2
    exact fun _ hx => inSpan_sub_offset
      (Nat.lt_of_le_of_lt (Nat.add_le_add_left (by decide) _) nw) (by decide) hx
  have hTxInv : TxInv c wm sg ix pid runtime linked v := by
    have hCfgBase : CfgEq (serializeTxWithLinkedCpi c wm sg ix pid runtime linked) v :=
      CfgEq.trans ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ hCfgSV
    refine ⟨S.bounds, hVRoom.2, hCfgBase, ?_⟩
    intro q hdr
    refine hFrameSV q fun bad => ?_
    rcases bad with low | hit
    · exact Nat.not_lt_of_ge (Nat.le_trans (by decide : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat)
        (CpiCallerFrame.CallerHeaderByte.input_le hValidSt hdr)) low
    · apply CpiCallerTransport.not_callerHeaderByte_of_inDirtyDataSlots b10 (dirty := [0, 1]) _ hdr
      rcases hit with rec | pl
      · exact ⟨1, by decide, rfl, rec.1, Nat.lt_of_lt_of_le rec.2 (Nat.add_le_add_left
          (Nat.le_trans (by decide) (Nat.le_add_left ..)) _)⟩
      · have full : inSpan (S.slots.dataPtr 0) InsPoolOff.size q := inSpan_sub_offset
          (Nat.lt_of_le_of_lt (Nat.add_le_add_left (by decide) _) hPoolReg.span.2) (by decide) pl
        exact ⟨0, by decide, rfl, full.1, Nat.lt_of_lt_of_le full.2 (Nat.add_le_add_left
          (Nat.le_trans (by decide) (Nat.le_add_left ..)) _)⟩
  have hDistinct : (List.map (accKey v) (withdrawCallViews S)).Nodup :=
    CpiFunding.callerDistinct b10 hTxInv (indices := [3, 4, 0, 5, 6, 7, 8]) (by decide) (fun _ _ => rfl)
  have hSlots : ∀ e ∈ withdrawEntries (S.slots.slotPtr 3) (S.slots.slotPtr 4) (S.slots.slotPtr 0)
      (S.slots.slotPtr 5) (S.slots.slotPtr 6) (S.slots.slotPtr 7) (S.slots.slotPtr 8),
      AgaveAuto.CallerSlotConsistent v e.1 (e.2.1 != 0) := by
    intro e he
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp (show e ∈ List.ofFn
      (fun r : Fin 7 => (b10.slotPtr (withdrawRoute r).1.val, (withdrawRoute r).2)) from he)
    apply CpiFunding.callerSlot b10 hTxInv (i := (withdrawRoute j).1) rfl
    by_cases write : ((withdrawRoute j).2.1 != 0) = true
    · have ex : (b10.acct (withdrawRoute j).1).executable = false := by
        match j with
        | ⟨0, _⟩ => exact ledger.dexNonExec
        | ⟨1, _⟩ => exact ledger.mktNonExec
        | ⟨3, _⟩ => exact ledger.transfer.dstNonExec
        | ⟨5, _⟩ => exact ledger.transfer.srcNonExec
        | ⟨2, _⟩ | ⟨4, _⟩ | ⟨6, _⟩ => simp [withdrawRoute] at write
      exact Bool.or_eq_true_iff.mpr (.inr (by simp [ex]))
    · exact Bool.or_eq_true_iff.mpr (.inl (by simpa using write))
  have ctx : StagedCtx (reg := reg) (d := d) (fb := fb) (linked := linked)
      (caller := caller) (stack := stack) S sp v :=
    ⟨hVRoom, hFrameSV, hCfgSV, hValidSt, h10, hNd10, hPoolReg, hRecReg, hHeaders, hTxInv, hDistinct, hSlots⟩
  have hSeedClean {off n : UInt64} (fit : off.toNat + n.toNat ≤ InsPoolOff.size.toNat)
      (sep : off.toNat + n.toNat ≤ InsPoolOff.totalShares.toNat ∨ InsPoolOff.totalShares.toNat + 8 ≤ off.toNat) :
      Avoids (S.slots.dataPtr 0 + off) n (moduleWrites (S.slots.slotPtr 0) (S.slots.slotPtr 1)) :=
    Avoids.spans₂ ((hPoolReg.field fit).disjoint hRecReg hValidSt (by decide))
      (FrameAuto.fields_disjoint hPoolReg.span fit (by decide) sep)
  have hPoolKeyV : accKey v (S.slots.slotPtr 0) = pool := CpiFunding.callerKey b10 hTxInv (i := 0) rfl
  have hMktKeyV : readPubkey v (keyPtr (S.slots.slotPtr 4)) = mkt := CpiFunding.callerKey b10 hTxInv (i := 4) rfl
  have hImg0 := (AccountImage.of_input b10 (st := st) rfl 0 rfl).2
  have hPoolSpan : SpanValid (dataPtr (accPtr ACC_MEM_LO S.slots.specs 0)) InsPoolOff.size :=
    inAccMem.spanValid hPoolReg.span (Nat.le_refl _)
  have hPoolMemBytes : ∀ i < InsPoolOff.size.toNat, byteArrayRead (b10.acct 0).data i =
      st.mem (dataPtr (accPtr ACC_MEM_LO S.slots.specs 0) + UInt64.ofNat i) :=
    fun i hi => hImg0.bytes i (Nat.lt_of_lt_of_le hi (hImg0.size ▸ UInt64.le_iff_toNat_le.mp hPoolLenSt))
  have hWrSlot (j : Fin 10) (hw : metaIsWritable wm (b10.key j) = true) :
      SplTokenSpecs.accCallerWritable v (S.slots.slotPtr j.val) = true :=
    (SplTokenSpecs.accCallerWritable_iff_metaIsWritable c wm sg ix pid b10.hB hTxInv.cfg.privileges
      (Nat.lt_of_lt_of_le j.isLt b10.hLen) (b10.hNonDup j rfl)).mpr hw
  have hCaller : ∀ z ∈ withdrawCallViews S, CallerAccount v z := fun z hz =>
    let ⟨j, eq⟩ := callIdx S z hz
    eq ▸ CpiFunding.callerAccount b10 hTxInv (i := (withdrawRoute j).1) rfl
  have hPdaV : pdaDerive (insSeedBytes (poolTag k) (readPubkey v (keyPtr (S.slots.slotPtr 4)))
      (v.readU64 (S.slots.dataPtr 0 + InsPoolOff.cooldownSlots))
      (v.readU64 (S.slots.dataPtr 0 + InsPoolOff.withdrawDelaySlots))
      (v.readU8 (S.slots.dataPtr 0 + InsPoolOff.bump))) v.callerProgramId =
      pubkeyToBytes (accKey v (S.slots.slotPtr 0)) := by
    rw [hPoolKeyV, hMktKeyV, hTxInv.cfg.caller]
    dsimp only [TxSlotBundle.dataPtr, TxSlotBundle.slotPtr]
    rw [readU64_outside_writes hFrameSV (inAccMem_sub hPoolReg.span (off := InsPoolOff.cooldownSlots) (by decide))
        (hSeedClean (by decide) (by decide)),
      readU64_outside_writes hFrameSV (inAccMem_sub hPoolReg.span (off := InsPoolOff.withdrawDelaySlots) (by decide))
        (hSeedClean (by decide) (by decide)),
      readU8_outside_writes hFrameSV (inAccMem_sub hPoolReg.span (off := InsPoolOff.bump) (by decide))
        (hSeedClean (by decide) (by decide)),
      ← rb_u64_of_mem hPoolMemBytes hPoolSpan (off := InsPoolOff.cooldownSlots) (by decide),
      ← rb_u64_of_mem hPoolMemBytes hPoolSpan (off := InsPoolOff.withdrawDelaySlots) (by decide),
      ← rb_u8_of_mem hPoolMemBytes (off := InsPoolOff.bump) (by decide)]
    exact ledger.poolPda
  have hBumpEq : poolBump c pool = v.readU8 (S.slots.dataPtr 0 + InsPoolOff.bump) := by
    dsimp only [TxSlotBundle.dataPtr, TxSlotBundle.slotPtr]
    rw [readU8_outside_writes hFrameSV (inAccMem_sub hPoolReg.span (off := InsPoolOff.bump) (by decide))
      (hSeedClean (by decide) (by decide)),
      ← rb_u8_of_mem hPoolMemBytes (off := InsPoolOff.bump) (by decide)]
    rfl
  let L := withdrawLayout v.stackSp (S.slots.slotPtr 3) (S.slots.slotPtr 4) (S.slots.slotPtr 0)
    (S.slots.slotPtr 5) (S.slots.slotPtr 6) (S.slots.slotPtr 7) (S.slots.slotPtr 8)
  have hPolicy := stack_policy d linked cfg.covered cfg.token cfg.system cfg.policy
  have hAdmitted : ∀ u, u.txDataAllocated = v.txDataAllocated →
      CpiInvokeSpec v u L.call (S.slots.slotPtr 9) ⟨v.stackSp - 736 + 544, 9⟩ L.entries L.views →
      memReadBytes u.mem (L.call.inv u).dataPtr 9 = [poolWithdrawOp k] ++ u64ToLeBytes pay →
      Admitted v u L.call := by
    intro u hAlloc wire bytes
    unfold Admitted
    intro inv priv
    obtain ⟨res, nd⟩ := CpiSlotEffect.ordered wire hVRoom.2 ctx.callHdrs rfl hDistinct
    have geom := ctx.geometry wire
    have hp := hHeaders 9 (by decide)
    have hProgV := (HdrEq.of_avoids hFrameSV hp.1 hp.2).key
    have hPidKey : accKey st (S.slots.slotPtr 9) = core := (AccountImage.of_input b10 (st := st) rfl 9 rfl).1
    have hKeyInv : memReadPubkey u.mem inv.progKeyPtr = core :=
      ((wire.programKey_inAccMem hp.1 hVRoom.2).trans hProgV).trans hPidKey
    have hSizes := info_sizes wire hVRoom.2 ctx.callHdrs (by
      intro z hz
      obtain ⟨j, rfl⟩ := callIdx S z hz
      obtain ⟨hdr, clean⟩ := hHeaders _ (withdrawRoute j).1.isLt
      rw [(HdrEq.of_avoids hFrameSV hdr clean).dataLen]
      have img := (AccountImage.of_input b10 (st := st) rfl (withdrawRoute j).1 rfl).2
      apply UInt64.le_iff_toNat_le.mpr
      rw [show S.slots.slotPtr (withdrawRoute j).1.val = b10.slotPtr (withdrawRoute j).1.val from rfl, img.size]
      match j with
      | ⟨0, _⟩ => exact ledger.dexSize.symm ▸ by decide
      | ⟨1, _⟩ => exact ledger.mktSize.symm ▸ by decide
      | ⟨2, _⟩ => exact ledger.poolMax
      | ⟨3, _⟩ => exact ledger.transfer.dstSize.symm ▸ by decide
      | ⟨4, _⟩ => exact ledger.transfer.mintSize.symm ▸ by decide
      | ⟨5, _⟩ => exact ledger.transfer.srcSize.symm ▸ by decide
      | ⟨6, _⟩ => exact ledger.tokenMax)
    have hStackOk : isIndirectReentrancy inv (caller :: stack) core = false := by
      change ((caller :: stack).contains core && core != caller) = false
      simp only [Bool.and_eq_false_iff, bne_eq_false_iff_eq]
      by_cases eq : core = caller
      · exact .inr eq
      · have hNoRe : core ∉ stack := ledger.noReentry
        exact .inl (by simp [eq, hNoRe])
    obtain ⟨prop, lens, ok, commit, growth, budget⟩ := PromiseCoreDebitFwd.invoke cfg.dispatch hKeyInv priv
      hPolicy wire.dataLen (amount_packet bytes).1 res wire.infos nd geom hStackOk
      (show 7 ≤ 255 by decide) hSizes
      (withdraw_core_inputs S en posPay ledger ctx (by
        rw [hAlloc, hVAlloc]
        decide) wire bytes priv)
    refine ⟨prop, lens, ?_, fun _ => commit, ?_⟩
    · rw [hCfgSV.handler]
      exact ok
    · change u.txDataAllocated ≤ MAX_TX_DATA_ALLOC at budget
      rw [growth, u64_add_0, ← hAlloc]
      exact ⟨UInt64.le_refl _, budget⟩
  obtain ⟨u, t, hCpiOk, hSpec, hBytes, hULinked⟩ := cpiWithdrawInsurance_exists
    (percProg := S.slots.slotPtr 9) (amount := pay) (op := poolWithdrawOp k)
    hVTab (hVRoom.mono (by decide)) (UInt64.lt_iff_toNat_lt.mpr hVRoom.1)
    ctx.callHdrs hCaller hDistinct (hWrSlot 3 wDex) (hWrSlot 4 wMkt) (hWrSlot 5 wDest) (hWrSlot 7 wVault) hSlots
    (inAccMem_sub (hHeaders 4 (by decide)).1 (off := ABI.accKeyOffset) (by decide))
    (inAccMem_sub hPoolReg.span (off := InsPoolOff.cooldownSlots) (by decide))
    (inAccMem_sub hPoolReg.span (off := InsPoolOff.withdrawDelaySlots) (by decide))
    (by
      rw [hTxInv.cfg.caller]
      rfl) hPdaV (hPoolKeyV.symm ▸ ledger.poolCurve) (hTxInv.cfg.untracked rfl) hAdmitted
  obtain ⟨post, hLog, hPostMem⟩ := Contract.logged EVT_INS_WITHDRAW (ixReq ix) pay
    ((poolOf c pool).totalShares - ixReq ix) (withdrawCash c pool mkt) t
  have hAfterRun : (withdrawAction k).after rd c.slot plan (Query.slotCursor S.slots (withdrawIndex w)) mid =
      .ok () post := by
    dsimp only [withdrawAction, withdrawAfter]
    rw [show plan.payout = pay from rfl, ite_eq_left posPay]
    unfold stage at hStage
    refine (hStage _).trans ?_
    change (do
      cpiWithdrawInsurance (S.slots.slotPtr 9) v.stackSp pay (keyPtr (S.slots.slotPtr 4))
        (S.slots.dataPtr 0 + InsPoolOff.cooldownSlots) (S.slots.dataPtr 0 + InsPoolOff.withdrawDelaySlots)
        (poolBump c pool) (poolWithdrawOp k) (poolTag k)
      log64 EVT_INS_WITHDRAW (ixReq ix) pay ((poolOf c pool).totalShares - ixReq ix) (withdrawCash c pool mkt)) v = _
    rw [hBumpEq]
    exact (bind_ok hCpiOk).trans hLog.run
  exact ⟨v, u, t, post, ctx, hVFrame, hAfterRun, hPostMem, hSpec, hBytes, hULinked⟩

private theorem memReadBytes_get (m : Ptr → UInt8) (p : Ptr) (k : Nat) (hk : k < 8) :
    (memReadBytes m p 8)[k]? = some (m (p + UInt64.ofNat k)) := by
  match k, hk with
  | 0, _ => simp [memReadBytes]
  | 1, _ => simp [memReadBytes, show UInt64.ofNat 1 = 1 from rfl]
  | 2, _ => simp [memReadBytes, u64_add_assoc, show (1 : UInt64) + 1 = UInt64.ofNat 2 from rfl]
  | 3, _ => simp [memReadBytes, u64_add_assoc]
  | 4, _ => simp [memReadBytes, u64_add_assoc]
  | 5, _ => simp [memReadBytes, u64_add_assoc]
  | 6, _ => simp [memReadBytes, u64_add_assoc]
  | 7, _ => simp [memReadBytes, u64_add_assoc]

private theorem byte_eq_of_memReadU64_eq {m1 m2 : Ptr → UInt8} {p : Ptr}
    (h : memReadU64 m1 p = memReadU64 m2 p) {k : Nat} (hk : k < 8) :
    m1 (p + UInt64.ofNat k) = m2 (p + UInt64.ofNat k) := by
  have hb : memReadBytes m1 p 8 = memReadBytes m2 p 8 := by
    rw [memReadBytes_8_eq_u64ToLeBytes, memReadBytes_8_eq_u64ToLeBytes, h]
  have hget : (memReadBytes m1 p 8)[k]? = (memReadBytes m2 p 8)[k]? := congrArg (fun l => l[k]?) hb
  rw [memReadBytes_get m1 p k hk, memReadBytes_get m2 p k hk] at hget
  exact Option.some.inj hget

private theorem readChainAcctFromSlot_eq_of_mem {s1 s2 : SvmState} {key : Pubkey} {ptr : Ptr} {exe : Bool}
    (hNW : ptr.toNat + 88 + (s2.readU64 (ptr + ABI.accDataLenOffset)).toNat ≤ 2 ^ 64)
    (hMem : ∀ x : Ptr, ptr.toNat ≤ x.toNat →
      x.toNat < ptr.toNat + 88 + (s2.readU64 (ptr + ABI.accDataLenOffset)).toNat →
      s1.mem x = s2.mem x) :
    readChainAcctFromSlot s1 key ptr exe = readChainAcctFromSlot s2 key ptr exe := by
  have hOwnOff : ABI.accOwnerOffset.toNat = 40 := rfl
  have hLamOff : ABI.accLamportsOffset.toNat = 72 := rfl
  have hLenOff : ABI.accDataLenOffset.toNat = 80 := rfl
  have hDatOff : ABI.accDataOffset.toNat = 88 := rfl
  have hLen : s1.readU64 (ptr + ABI.accDataLenOffset) = s2.readU64 (ptr + ABI.accDataLenOffset) := by
    rw [← memReadU64_eq_readU64, ← memReadU64_eq_readU64]
    refine CpiCommitted.word_eq fun k hk => ?_
    have hAdd : (ptr + ABI.accDataLenOffset + UInt64.ofNat k).toNat = ptr.toNat + 80 + k := by
      rw [u64_add_toNat_noWrap (by
        rw [u64_add_toNat_noWrap (by omega), UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
        omega), u64_add_toNat_noWrap (by omega), UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
      omega
    exact hMem _ (by omega) (by omega)
  have hLam : s1.readU64 (ptr + ABI.accLamportsOffset) = s2.readU64 (ptr + ABI.accLamportsOffset) := by
    rw [← memReadU64_eq_readU64, ← memReadU64_eq_readU64]
    refine CpiCommitted.word_eq fun k hk => ?_
    have hAdd : (ptr + ABI.accLamportsOffset + UInt64.ofNat k).toNat = ptr.toNat + 72 + k := by
      rw [u64_add_toNat_noWrap (by
        rw [u64_add_toNat_noWrap (by omega), UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
        omega), u64_add_toNat_noWrap (by omega), UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
      omega
    exact hMem _ (by omega) (by omega)
  have hOwn : readPubkey s1 (ptr + ABI.accOwnerOffset) = readPubkey s2 (ptr + ABI.accOwnerOffset) := by
    have hBase : (ptr + ABI.accOwnerOffset).toNat = ptr.toNat + 40 := u64_add_toNat_noWrap (by omega)
    have h32 : (32 : UInt64).toNat = 32 := rfl
    exact readPubkey_eq_of_memEqRange (by omega) fun x hx => by
      have h1 := hx.1
      have h2 := hx.2
      exact hMem x (by omega) (by omega)
  have hDat : readByteArray s1 (ptr + ABI.accDataOffset) (s2.readU64 (ptr + ABI.accDataLenOffset)).toNat =
      readByteArray s2 (ptr + ABI.accDataOffset) (s2.readU64 (ptr + ABI.accDataLenOffset)).toNat := by
    apply ByteArray.ext
    apply Array.ext
    · simp [readByteArray]
    · intro i hi1 hi2
      simp only [readByteArray, Array.getElem_ofFn]
      have hi : i < (s2.readU64 (ptr + ABI.accDataLenOffset)).toNat := by
        simpa [readByteArray, ByteArray.size] using hi1
      have hAdd : (ptr + ABI.accDataOffset + UInt64.ofNat i).toNat = ptr.toNat + 88 + i := by
        rw [u64_add_toNat_noWrap (by
          rw [u64_add_toNat_noWrap (by omega), UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
          omega), u64_add_toNat_noWrap (by omega), UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
        omega
      exact hMem _ (by omega) (by omega)
  simp only [readChainAcctFromSlot, AccountView.ownerPtr, AccountView.dataPtr, hLen, hLam, hOwn, hDat]

private theorem acctOrEmpty_key (c : Chain) (k : Pubkey) : (c.acctOrEmpty k).key = k := by
  cases ha : c.accts k with
  | none => simp [Chain.acctOrEmpty, ha]
  | some a =>
    simp only [Chain.acctOrEmpty, ha]
    exact c.keysConsistent k a ha

private theorem not_inSpan_of_spansDisjoint {p n q m x : Ptr}
    (h : spansDisjoint p n q m) (hp : inSpan p n x) (hq : inSpan q m x) : False := by
  unfold spansDisjoint at h
  unfold inSpan at hp hq
  omega

private theorem debitStaged_mem_other {cs : SvmState} {views : List SerializedAccSpec}
    {b : PromiseCoreDebitFwd.Bucket} (hValid : ValidSerializedInput cs ACC_MEM_LO views 9)
    (hLen : 7 ≤ views.length) (hNd : ∀ r (hr : r < 7), (views[r]'(Nat.lt_of_lt_of_le hr hLen)).isDup = false)
    (hDexLen : cs.readU64 (accPtr ACC_MEM_LO views 0 + ABI.accDataLenOffset) = Dex.size)
    (hMktLen : cs.readU64 (accPtr ACC_MEM_LO views 1 + ABI.accDataLenOffset) = Market.size)
    {j : Nat} (hj : j < 7) (hne0 : j ≠ 0) (hne1 : j ≠ 1) {len : UInt64}
    (hLenJ : cs.readU64 (accPtr ACC_MEM_LO views j + ABI.accDataLenOffset) = len)
    {off : Nat} (hoff : off < len.toNat) :
    (PromiseCoreDebitFwd.debitStaged cs views b).mem
      (dataPtr (accPtr ACC_MEM_LO views j) + UInt64.ofNat off) =
      cs.mem (dataPtr (accPtr ACC_MEM_LO views j) + UInt64.ofNat off) := by
  have r0 := record hValid (Nat.lt_of_lt_of_le (by decide : 0 < 7) hLen) (hNd 0 (by decide))
    (UInt64.le_of_eq hDexLen.symm)
  have r1 := record hValid (Nat.lt_of_lt_of_le (by decide : 1 < 7) hLen) (hNd 1 (by decide))
    (UInt64.le_of_eq hMktLen.symm)
  have rJ := record hValid (Nat.lt_of_lt_of_le hj hLen) (hNd j hj) (UInt64.le_of_eq hLenJ.symm)
  have hIn : inSpan (dataPtr (accPtr ACC_MEM_LO views j)) len
      (dataPtr (accPtr ACC_MEM_LO views j) + UInt64.ofNat off) := by
    have hNW := rJ.span.2
    have hAdd : (dataPtr (accPtr ACC_MEM_LO views j) + UInt64.ofNat off).toNat =
        (dataPtr (accPtr ACC_MEM_LO views j)).toNat + off := by
      rw [u64_add_toNat_noWrap (by
        rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
        omega), UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
    exact ⟨by omega, by omega⟩
  have hNot0 (o : UInt64) (fit : o.toNat + 8 ≤ Dex.size.toNat) :
      ¬ SymExec.WSpan (dataPtr (accPtr ACC_MEM_LO views 0) + o) 8
        (dataPtr (accPtr ACC_MEM_LO views j) + UInt64.ofNat off) := by
    intro hw
    have hs : inSpan (dataPtr (accPtr ACC_MEM_LO views 0) + o) 8 _ :=
      (SymExec.WSpan.iff_inSpan (Nat.le_of_lt (r0.field fit).span.2)).mp hw
    exact not_inSpan_of_spansDisjoint (rJ.disjoint (r0.field fit) hValid hne0) hIn hs
  have hNot1 (o : UInt64) (fit : o.toNat + 8 ≤ Market.size.toNat) :
      ¬ SymExec.WSpan (dataPtr (accPtr ACC_MEM_LO views 1) + o) 8
        (dataPtr (accPtr ACC_MEM_LO views j) + UInt64.ofNat off) := by
    intro hw
    have hs : inSpan (dataPtr (accPtr ACC_MEM_LO views 1) + o) 8 _ :=
      (SymExec.WSpan.iff_inSpan (Nat.le_of_lt (r1.field fit).span.2)).mp hw
    exact not_inSpan_of_spansDisjoint (rJ.disjoint (r1.field fit) hValid hne1) hIn hs
  unfold PromiseCoreDebitFwd.debitStaged PromiseCoreDebitFwd.subtract
  rw [SymExec.mem_writeU64_of_not_wspan _ _ (hNot0 Dex.vaultBalanceOff (by decide)),
    SymExec.mem_writeU64_of_not_wspan _ _ (hNot0 b.total b.totalFits),
    SymExec.mem_writeU64_of_not_wspan _ _ (hNot1 b.cash b.cashFits)]

private theorem debitStaged_mem_mkt {cs : SvmState} {views : List SerializedAccSpec}
    {b : PromiseCoreDebitFwd.Bucket} (hValid : ValidSerializedInput cs ACC_MEM_LO views 9)
    (hLen : 7 ≤ views.length) (hNd : ∀ r (hr : r < 7), (views[r]'(Nat.lt_of_lt_of_le hr hLen)).isDup = false)
    (hDexLen : cs.readU64 (accPtr ACC_MEM_LO views 0 + ABI.accDataLenOffset) = Dex.size)
    (hMktLen : cs.readU64 (accPtr ACC_MEM_LO views 1 + ABI.accDataLenOffset) = Market.size) :
    let stg := PromiseCoreDebitFwd.debitStaged cs views b
    let amt := cs.readU64 (afterAccsPtr ACC_MEM_LO views + 8 + 1)
    stg.readU64 (dataPtr (accPtr ACC_MEM_LO views 1) + b.cash) =
      cs.readU64 (dataPtr (accPtr ACC_MEM_LO views 1) + b.cash) - amt ∧
    ∀ off, off < Market.size.toNat → off < b.cash.toNat ∨ b.cash.toNat + 8 ≤ off →
      stg.mem (dataPtr (accPtr ACC_MEM_LO views 1) + UInt64.ofNat off) =
        cs.mem (dataPtr (accPtr ACC_MEM_LO views 1) + UInt64.ofNat off) := by
  have r0 := record hValid (Nat.lt_of_lt_of_le (by decide : 0 < 7) hLen) (hNd 0 (by decide))
    (UInt64.le_of_eq hDexLen.symm)
  have r1 := record hValid (Nat.lt_of_lt_of_le (by decide : 1 < 7) hLen) (hNd 1 (by decide))
    (UInt64.le_of_eq hMktLen.symm)
  have hDisj01 (o : UInt64) (fit : o.toNat + 8 ≤ Dex.size.toNat) (x : Ptr)
      (hx : inSpan (dataPtr (accPtr ACC_MEM_LO views 1)) Market.size x) :
      ¬ SymExec.WSpan (dataPtr (accPtr ACC_MEM_LO views 0) + o) 8 x := fun hw =>
    not_inSpan_of_spansDisjoint (r1.disjoint (r0.field (off := o) (n := 8) fit) hValid (by decide)) hx
      ((SymExec.WSpan.iff_inSpan (Nat.le_of_lt (r0.field (off := o) (n := 8) fit).span.2)).mp hw)
  have hCashSpan := (r1.field (off := b.cash) (n := 8) b.cashFits).span
  have hCashNW : (dataPtr (accPtr ACC_MEM_LO views 1) + b.cash).toNat + 8 ≤ 2 ^ 64 := Nat.le_of_lt hCashSpan.2
  constructor
  · unfold PromiseCoreDebitFwd.debitStaged PromiseCoreDebitFwd.subtract
    rw [← memReadU64_eq_readU64]
    let amt := cs.readU64 (afterAccsPtr ACC_MEM_LO views + 8 + 1)
    let s1 := cs.writeU64 (dataPtr (accPtr ACC_MEM_LO views 1) + b.cash)
      (cs.readU64 (dataPtr (accPtr ACC_MEM_LO views 1) + b.cash) - amt)
    let s2 := s1.writeU64 (dataPtr (accPtr ACC_MEM_LO views 0) + b.total)
      (s1.readU64 (dataPtr (accPtr ACC_MEM_LO views 0) + b.total) - amt)
    let s3 := s2.writeU64 (dataPtr (accPtr ACC_MEM_LO views 0) + Dex.vaultBalanceOff)
      (s2.readU64 (dataPtr (accPtr ACC_MEM_LO views 0) + Dex.vaultBalanceOff) - amt)
    have hEq : memReadU64 s3.mem (dataPtr (accPtr ACC_MEM_LO views 1) + b.cash) =
        memReadU64 s1.mem (dataPtr (accPtr ACC_MEM_LO views 1) + b.cash) := by
      refine CpiCommitted.word_eq fun k hk => ?_
      have hIn1 : inSpan (dataPtr (accPtr ACC_MEM_LO views 1)) Market.size
          (dataPtr (accPtr ACC_MEM_LO views 1) + b.cash + UInt64.ofNat k) := by
        refine inSpan_sub_offset (off := b.cash) (subLen := (8 : UInt64))
          (Nat.lt_of_le_of_lt (Nat.add_le_add_left (Nat.le_trans (Nat.le_add_right _ 8) b.cashFits) _) r1.span.2)
          b.cashFits ?_
        have h8 : (8 : UInt64).toNat = 8 := rfl
        have hAdd : (dataPtr (accPtr ACC_MEM_LO views 1) + b.cash + UInt64.ofNat k).toNat =
            (dataPtr (accPtr ACC_MEM_LO views 1) + b.cash).toNat + k := by
          rw [u64_add_toNat_noWrap (by
            rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
            omega), UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
        exact ⟨by omega, by omega⟩
      dsimp only [s3, s2]
      rw [SymExec.mem_writeU64_of_not_wspan _ _ (hDisj01 Dex.vaultBalanceOff (by decide) _ hIn1),
        SymExec.mem_writeU64_of_not_wspan _ _ (hDisj01 b.total b.totalFits _ hIn1)]
    exact hEq.trans ((memReadU64_eq_readU64 ..).trans (SvmState.readU64_writeU64_same ..))
  · intro off hoff hOut
    have hNW := r1.span.2
    have hAdd : (dataPtr (accPtr ACC_MEM_LO views 1) + UInt64.ofNat off).toNat =
        (dataPtr (accPtr ACC_MEM_LO views 1)).toNat + off := by
      rw [u64_add_toNat_noWrap (by
        rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
        omega), UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
    have hIn1 : inSpan (dataPtr (accPtr ACC_MEM_LO views 1)) Market.size
        (dataPtr (accPtr ACC_MEM_LO views 1) + UInt64.ofNat off) := ⟨by omega, by omega⟩
    have hNotCash : ¬ SymExec.WSpan (dataPtr (accPtr ACC_MEM_LO views 1) + b.cash) 8
        (dataPtr (accPtr ACC_MEM_LO views 1) + UInt64.ofNat off) := by
      intro hw
      have hs := (SymExec.WSpan.iff_inSpan (len := (8 : UInt64)) hCashNW).mp hw
      have hBase : (dataPtr (accPtr ACC_MEM_LO views 1) + b.cash).toNat =
          (dataPtr (accPtr ACC_MEM_LO views 1)).toNat + b.cash.toNat :=
        u64_add_toNat_noWrap (by
          have := b.cashFits
          omega)
      unfold inSpan at hs
      have : (8 : UInt64).toNat = 8 := rfl
      omega
    unfold PromiseCoreDebitFwd.debitStaged PromiseCoreDebitFwd.subtract
    rw [SymExec.mem_writeU64_of_not_wspan _ _ (hDisj01 Dex.vaultBalanceOff (by decide) _ hIn1),
      SymExec.mem_writeU64_of_not_wspan _ _ (hDisj01 b.total b.totalFits _ hIn1),
      SymExec.mem_writeU64_of_not_wspan _ _ hNotCash]

private theorem debitStaged_mem_dex {cs : SvmState} {views : List SerializedAccSpec}
    {b : PromiseCoreDebitFwd.Bucket} (hValid : ValidSerializedInput cs ACC_MEM_LO views 9)
    (hLen : 7 ≤ views.length) (hNd : ∀ r (hr : r < 7), (views[r]'(Nat.lt_of_lt_of_le hr hLen)).isDup = false)
    (hDexLen : cs.readU64 (accPtr ACC_MEM_LO views 0 + ABI.accDataLenOffset) = Dex.size)
    (hMktLen : cs.readU64 (accPtr ACC_MEM_LO views 1 + ABI.accDataLenOffset) = Market.size) :
    let stg := PromiseCoreDebitFwd.debitStaged cs views b
    let amt := cs.readU64 (afterAccsPtr ACC_MEM_LO views + 8 + 1)
    stg.readU64 (dataPtr (accPtr ACC_MEM_LO views 0) + b.total) =
      cs.readU64 (dataPtr (accPtr ACC_MEM_LO views 0) + b.total) - amt ∧
    stg.readU64 (dataPtr (accPtr ACC_MEM_LO views 0) + Dex.vaultBalanceOff) =
      cs.readU64 (dataPtr (accPtr ACC_MEM_LO views 0) + Dex.vaultBalanceOff) - amt ∧
    ∀ off, off < Dex.size.toNat →
      (off < b.total.toNat ∨ b.total.toNat + 8 ≤ off) →
      (off < Dex.vaultBalanceOff.toNat ∨ Dex.vaultBalanceOff.toNat + 8 ≤ off) →
      stg.mem (dataPtr (accPtr ACC_MEM_LO views 0) + UInt64.ofNat off) =
        cs.mem (dataPtr (accPtr ACC_MEM_LO views 0) + UInt64.ofNat off) := by
  have r0 := record hValid (Nat.lt_of_lt_of_le (by decide : 0 < 7) hLen) (hNd 0 (by decide))
    (UInt64.le_of_eq hDexLen.symm)
  have r1 := record hValid (Nat.lt_of_lt_of_le (by decide : 1 < 7) hLen) (hNd 1 (by decide))
    (UInt64.le_of_eq hMktLen.symm)
  have hDisj10 (x : Ptr) (hx : inSpan (dataPtr (accPtr ACC_MEM_LO views 0)) Dex.size x) :
      ¬ SymExec.WSpan (dataPtr (accPtr ACC_MEM_LO views 1) + b.cash) 8 x := fun hw =>
    not_inSpan_of_spansDisjoint (r0.disjoint (r1.field (off := b.cash) (n := 8) b.cashFits) hValid (by decide)) hx
      ((SymExec.WSpan.iff_inSpan (Nat.le_of_lt (r1.field (off := b.cash) (n := 8) b.cashFits).span.2)).mp hw)
  have hTotSpan := (r0.field (off := b.total) (n := 8) b.totalFits).span
  have hBalSpan := (r0.field (off := Dex.vaultBalanceOff) (n := 8) (by decide)).span
  have hTotNW : (dataPtr (accPtr ACC_MEM_LO views 0) + b.total).toNat + 8 ≤ 2 ^ 64 := Nat.le_of_lt hTotSpan.2
  have hBalNW : (dataPtr (accPtr ACC_MEM_LO views 0) + Dex.vaultBalanceOff).toNat + 8 ≤ 2 ^ 64 :=
    Nat.le_of_lt hBalSpan.2
  have hTotBase : (dataPtr (accPtr ACC_MEM_LO views 0) + b.total).toNat =
      (dataPtr (accPtr ACC_MEM_LO views 0)).toNat + b.total.toNat :=
    u64_add_toNat_noWrap (by
      have := r0.span.2
      have := b.totalFits
      omega)
  have hBalBase : (dataPtr (accPtr ACC_MEM_LO views 0) + Dex.vaultBalanceOff).toNat =
      (dataPtr (accPtr ACC_MEM_LO views 0)).toNat + Dex.vaultBalanceOff.toNat :=
    u64_add_toNat_noWrap (by
      have := r0.span.2
      have : Dex.vaultBalanceOff.toNat + 8 ≤ Dex.size.toNat := by decide
      omega)
  have hAv := b.afterVault
  have hRead1 {o : UInt64} (fit : o.toNat + 8 ≤ Dex.size.toNat) :
      (cs.writeU64 (dataPtr (accPtr ACC_MEM_LO views 1) + b.cash)
        (cs.readU64 (dataPtr (accPtr ACC_MEM_LO views 1) + b.cash) -
          cs.readU64 (afterAccsPtr ACC_MEM_LO views + 8 + 1))).readU64 (dataPtr (accPtr ACC_MEM_LO views 0) + o) =
        cs.readU64 (dataPtr (accPtr ACC_MEM_LO views 0) + o) := by
    rw [← memReadU64_eq_readU64, ← memReadU64_eq_readU64]
    refine CpiCommitted.word_eq fun k hk => ?_
    have hIn0 : inSpan (dataPtr (accPtr ACC_MEM_LO views 0)) Dex.size
        (dataPtr (accPtr ACC_MEM_LO views 0) + o + UInt64.ofNat k) := by
      refine inSpan_sub_offset (off := o) (subLen := (8 : UInt64))
        (Nat.lt_of_le_of_lt (Nat.add_le_add_left (Nat.le_trans (Nat.le_add_right _ 8) fit) _) r0.span.2) fit ?_
      have hNW := (r0.field (off := o) (n := 8) fit).span.2
      have h8 : (8 : UInt64).toNat = 8 := rfl
      have hAdd : (dataPtr (accPtr ACC_MEM_LO views 0) + o + UInt64.ofNat k).toNat =
          (dataPtr (accPtr ACC_MEM_LO views 0) + o).toNat + k := by
        rw [u64_add_toNat_noWrap (by
          rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
          omega), UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
      exact ⟨by omega, by omega⟩
    exact SymExec.mem_writeU64_of_not_wspan _ _ (hDisj10 _ hIn0)
  have hReadBal2 (v : UInt64) :
      ((cs.writeU64 (dataPtr (accPtr ACC_MEM_LO views 1) + b.cash)
        (cs.readU64 (dataPtr (accPtr ACC_MEM_LO views 1) + b.cash) -
          cs.readU64 (afterAccsPtr ACC_MEM_LO views + 8 + 1))).writeU64
        (dataPtr (accPtr ACC_MEM_LO views 0) + b.total) v).readU64
          (dataPtr (accPtr ACC_MEM_LO views 0) + Dex.vaultBalanceOff) =
        cs.readU64 (dataPtr (accPtr ACC_MEM_LO views 0) + Dex.vaultBalanceOff) := by
    rw [← hRead1 (o := Dex.vaultBalanceOff) (by decide), ← memReadU64_eq_readU64, ← memReadU64_eq_readU64]
    refine CpiCommitted.word_eq fun k hk => ?_
    refine SymExec.mem_writeU64_of_not_wspan _ _ fun hw => ?_
    have hs := (SymExec.WSpan.iff_inSpan (len := (8 : UInt64)) hTotNW).mp hw
    have hAdd : (dataPtr (accPtr ACC_MEM_LO views 0) + Dex.vaultBalanceOff + UInt64.ofNat k).toNat =
        (dataPtr (accPtr ACC_MEM_LO views 0) + Dex.vaultBalanceOff).toNat + k := by
      rw [u64_add_toNat_noWrap (by
        rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
        omega), UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
    unfold inSpan at hs
    omega
  refine ⟨?_, ?_, ?_⟩
  · unfold PromiseCoreDebitFwd.debitStaged PromiseCoreDebitFwd.subtract
    rw [← memReadU64_eq_readU64]
    let amt := cs.readU64 (afterAccsPtr ACC_MEM_LO views + 8 + 1)
    let s1 := cs.writeU64 (dataPtr (accPtr ACC_MEM_LO views 1) + b.cash)
      (cs.readU64 (dataPtr (accPtr ACC_MEM_LO views 1) + b.cash) - amt)
    let s2 := s1.writeU64 (dataPtr (accPtr ACC_MEM_LO views 0) + b.total)
      (s1.readU64 (dataPtr (accPtr ACC_MEM_LO views 0) + b.total) - amt)
    let s3 := s2.writeU64 (dataPtr (accPtr ACC_MEM_LO views 0) + Dex.vaultBalanceOff)
      (s2.readU64 (dataPtr (accPtr ACC_MEM_LO views 0) + Dex.vaultBalanceOff) - amt)
    have hEq : memReadU64 s3.mem (dataPtr (accPtr ACC_MEM_LO views 0) + b.total) =
        memReadU64 s2.mem (dataPtr (accPtr ACC_MEM_LO views 0) + b.total) := by
      refine CpiCommitted.word_eq fun k hk => SymExec.mem_writeU64_of_not_wspan _ _ fun hw => ?_
      have hs := (SymExec.WSpan.iff_inSpan (len := (8 : UInt64)) hBalNW).mp hw
      have hAdd : (dataPtr (accPtr ACC_MEM_LO views 0) + b.total + UInt64.ofNat k).toNat =
          (dataPtr (accPtr ACC_MEM_LO views 0) + b.total).toNat + k := by
        rw [u64_add_toNat_noWrap (by
          rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
          omega), UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
      unfold inSpan at hs
      have : (8 : UInt64).toNat = 8 := rfl
      omega
    exact hEq.trans ((memReadU64_eq_readU64 ..).trans
      ((SvmState.readU64_writeU64_same ..).trans (by rw [hRead1 b.totalFits])))
  · unfold PromiseCoreDebitFwd.debitStaged PromiseCoreDebitFwd.subtract
    rw [SvmState.readU64_writeU64_same, hReadBal2]
  · intro off hoff hOutTot hOutBal
    have hNW := r0.span.2
    have hAdd : (dataPtr (accPtr ACC_MEM_LO views 0) + UInt64.ofNat off).toNat =
        (dataPtr (accPtr ACC_MEM_LO views 0)).toNat + off := by
      rw [u64_add_toNat_noWrap (by
        rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
        omega), UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
    have hIn0 : inSpan (dataPtr (accPtr ACC_MEM_LO views 0)) Dex.size
        (dataPtr (accPtr ACC_MEM_LO views 0) + UInt64.ofNat off) := ⟨by omega, by omega⟩
    have hNotTot : ¬ SymExec.WSpan (dataPtr (accPtr ACC_MEM_LO views 0) + b.total) 8
        (dataPtr (accPtr ACC_MEM_LO views 0) + UInt64.ofNat off) := fun hw => by
      have hs := (SymExec.WSpan.iff_inSpan (len := (8 : UInt64)) hTotNW).mp hw
      unfold inSpan at hs
      have : (8 : UInt64).toNat = 8 := rfl
      omega
    have hNotBal : ¬ SymExec.WSpan (dataPtr (accPtr ACC_MEM_LO views 0) + Dex.vaultBalanceOff) 8
        (dataPtr (accPtr ACC_MEM_LO views 0) + UInt64.ofNat off) := fun hw => by
      have hs := (SymExec.WSpan.iff_inSpan (len := (8 : UInt64)) hBalNW).mp hw
      unfold inSpan at hs
      have : (8 : UInt64).toNat = 8 := rfl
      omega
    unfold PromiseCoreDebitFwd.debitStaged PromiseCoreDebitFwd.subtract
    rw [SymExec.mem_writeU64_of_not_wspan _ _ hNotBal, SymExec.mem_writeU64_of_not_wspan _ _ hNotTot,
      SymExec.mem_writeU64_of_not_wspan _ _ (hDisj10 _ hIn0)]

private theorem cpiSlot_unchanged_of_prop {u t : SvmState} {call : CpiCallArgs} {ptr : Ptr} {endNat : Nat}
    (hSpecOk : SignedCpiCallSpec call u t) (hProp : ∀ x, ptr.toNat ≤ x.toNat → x.toNat < endNat →
      proposal call u x = u.mem x)
    (x : Ptr) (hLo : ptr.toNat ≤ x.toNat) (hHi : x.toNat < endNat) :
    t.mem x = u.mem x := by
  rw [hSpecOk.writeback]
  split
  · exact hProp x hLo hHi
  · rfl

private theorem writable_slot_committed_readback
    {u t cs tCal : SvmState} {call : CpiCallArgs} {resolved : List CpiAccountInfo}
    {views : List AccountView} {j : Nat} (hj : j < resolved.length)
    (hSpecOk : SignedCpiCallSpec call u t)
    (hCom : cpiModeOf u (call.inv u) = .committed)
    (hPropEq : proposal call u = commitCpiCalleeWritable u.mem (call.inv u) tCal)
    (hRes : resolveCpiInfos u.mem (call.inv u) = some resolved)
    (hNd : (resolved.map (cpiInfoKey u.mem)).Nodup)
    (geom : CpiSlotsGeom resolved views)
    (hInfosEq : (call.inv u).infos = resolved)
    (hW : cpiMetaAllowsWrite u.mem (call.inv u) (resolved[j]'hj) = true)
    (hLenMax : (resolved[j]'hj).dataLen ≤ MAX_ACCOUNT_DATA_LEN)
    (hValidCs : ValidSerializedInput cs ACC_MEM_LO (cpiCalleeAccSpecs u.mem (call.inv u)) 9)
    (hNdCs : ((cpiCalleeAccSpecs u.mem (call.inv u))[j]'(by
      rw [cpiCalleeAccSpecs_length hRes]
      exact hj)).isDup = false)
    (hDataFrame : MemStackOr cs tCal (DataByte ACC_MEM_LO (cpiCalleeAccSpecs u.mem (call.inv u))))
    (hCsLam : cs.readU64 (accPtr ACC_MEM_LO (cpiCalleeAccSpecs u.mem (call.inv u)) j + ABI.accLamportsOffset) =
      u.readU64 (resolved[j]'hj).lamportsPtr)
    (hCsLen : cs.readU64 (accPtr ACC_MEM_LO (cpiCalleeAccSpecs u.mem (call.inv u)) j + ABI.accDataLenOffset) =
      u.readU64 ((resolved[j]'hj).lamportsPtr + 8))
    (hCsOwn : readPubkey cs (accPtr ACC_MEM_LO (cpiCalleeAccSpecs u.mem (call.inv u)) j + ABI.accOwnerOffset) =
      readPubkey u (resolved[j]'hj).ownerPtr) :
    let info := resolved[j]'hj
    let calSlot := accPtr ACC_MEM_LO (cpiCalleeAccSpecs u.mem (call.inv u)) j
    t.readU64 info.lamportsPtr = u.readU64 info.lamportsPtr ∧
    t.readU64 (info.lamportsPtr + 8) = u.readU64 (info.lamportsPtr + 8) ∧
    readPubkey t info.ownerPtr = readPubkey u info.ownerPtr ∧
    ∀ off, off < info.dataLen.toNat →
      t.mem (info.dataPtr + UInt64.ofNat off) = tCal.mem (dataPtr calSlot + UInt64.ofNat off) := by
  let info := resolved[j]'hj
  let cSpecs := cpiCalleeAccSpecs u.mem (call.inv u)
  let calSlot := accPtr ACC_MEM_LO cSpecs j
  have hjSpecs : j < cSpecs.length := by
    rw [cpiCalleeAccSpecs_length hRes]
    exact hj
  have hRB := commitCpiCalleeWritable_slot_readback (cs' := tCal) hRes hNd geom hj hW
  have hHdr := CpiSlotEffect.data_headers hValidCs hDataFrame hjSpecs hNdCs
  have hPropLam : memReadU64 (proposal call u) info.lamportsPtr = memReadU64 u.mem info.lamportsPtr := by
    rw [hPropEq, hRB.1, hHdr.lamports, hCsLam, memReadU64_eq_readU64]
  have hPropLen : memReadU64 (proposal call u) (info.lamportsPtr + 8) = memReadU64 u.mem (info.lamportsPtr + 8) := by
    rw [hPropEq, hRB.2.2.1, hHdr.dataLen, hCsLen, memReadU64_eq_readU64]
  have hActive : info ∈ cpiActiveInfos u.mem (call.inv u) :=
    CpiSlotEffect.resolved_active hRes hj (hInfosEq.symm ▸ List.getElem_mem hj) hSpecOk.privileges hW
  have shJ := geom.shape j hj
  have hAccNW := shJ.accNW
  obtain ⟨owNW, _, _, dtNW, _⟩ := shJ.ptrs
  have hOwnWord (off : Nat) (hoff : off + 8 ≤ 32) :
      memReadU64 (proposal call u) (info.ownerPtr + UInt64.ofNat off) =
        memReadU64 tCal.mem (calSlot + ABI.accOwnerOffset + UInt64.ofNat off) := by
    refine CpiCommitted.word_eq fun k hk => ?_
    have hEq1 : info.ownerPtr + UInt64.ofNat off + UInt64.ofNat k = info.ownerPtr + UInt64.ofNat (off + k) := by
      rw [u64_add_assoc]
      congr 1
      apply UInt64.toNat_inj.mp
      rw [u64_add_toNat_noWrap (by
        rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega), UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
        omega), UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega),
        UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega),
        UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
    have hEq2 : calSlot + ABI.accOwnerOffset + UInt64.ofNat off + UInt64.ofNat k =
        calSlot + ABI.accOwnerOffset + UInt64.ofNat (off + k) := by
      rw [u64_add_assoc]
      congr 1
      apply UInt64.toNat_inj.mp
      rw [u64_add_toNat_noWrap (by
        rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega), UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
        omega), UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega),
        UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega),
        UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
    rw [hEq1, hEq2, hPropEq]
    exact hRB.2.2.2.1 (off + k) (by omega)
  have hOwnEq : memReadPubkey (proposal call u) info.ownerPtr = memReadPubkey u.mem info.ownerPtr := by
    have hP1 : memReadPubkey (proposal call u) info.ownerPtr = readPubkey tCal (calSlot + ABI.accOwnerOffset) := by
      unfold memReadPubkey readPubkey
      congr 1
      · rw [← memReadU64_eq_readU64]
        simpa only [show UInt64.ofNat 0 = 0 from rfl, u64_add_0] using hOwnWord 0 (by decide)
      · rw [← memReadU64_eq_readU64]
        exact hOwnWord 8 (by decide)
      · rw [← memReadU64_eq_readU64]
        exact hOwnWord 16 (by decide)
      · rw [← memReadU64_eq_readU64]
        exact hOwnWord 24 (by decide)
    have hOwnCal : readPubkey tCal (calSlot + ABI.accOwnerOffset) = readPubkey cs (calSlot + ABI.accOwnerOffset) :=
      hHdr.owner
    rw [hP1, hOwnCal, hCsOwn]
    rfl
  have hWordEq (p : Ptr) (hW : memReadU64 (proposal call u) p = memReadU64 u.mem p) :
      t.readU64 p = u.readU64 p := by
    rw [← memReadU64_eq_readU64, ← memReadU64_eq_readU64]
    refine CpiCommitted.word_eq fun k hk => ?_
    rw [hSpecOk.writeback]
    split
    · exact byte_eq_of_memReadU64_eq hW hk
    · rfl
  refine ⟨hWordEq _ hPropLam, hWordEq _ hPropLen, ?_, ?_⟩
  · unfold readPubkey
    have hw0 : memReadU64 (proposal call u) info.ownerPtr = memReadU64 u.mem info.ownerPtr :=
      congrArg Pubkey.w0 hOwnEq
    have hw1 : memReadU64 (proposal call u) (info.ownerPtr + 8) = memReadU64 u.mem (info.ownerPtr + 8) :=
      congrArg Pubkey.w1 hOwnEq
    have hw2 : memReadU64 (proposal call u) (info.ownerPtr + 16) = memReadU64 u.mem (info.ownerPtr + 16) :=
      congrArg Pubkey.w2 hOwnEq
    have hw3 : memReadU64 (proposal call u) (info.ownerPtr + 24) = memReadU64 u.mem (info.ownerPtr + 24) :=
      congrArg Pubkey.w3 hOwnEq
    rw [hWordEq _ hw0, hWordEq _ hw1, hWordEq _ hw2, hWordEq _ hw3]
  · intro off hoff
    have hIn : info.dataPtr + UInt64.ofNat off - info.dataPtr < info.dataLen := by
      rw [UInt64.add_comm, UInt64.add_sub_cancel, UInt64.lt_iff_toNat_lt, UInt64.toNat_ofNat',
        Nat.mod_eq_of_lt (by omega)]
      exact hoff
    rw [hSpecOk.writeback, hCom, ite_eq_left (CpiCommitted.committed_addr_writable hActive hW hLenMax hIn), hPropEq]
    exact hRB.2.2.2.2 off hoff

private theorem expectedCpiInfos7_get (s : SvmState) (p : Ptr) (a0 a1 a2 a3 a4 a5 a6 : AccountView) (j : Fin 7) :
    ∃ ip, (expectedCpiInfosList s p [a0, a1, a2, a3, a4, a5, a6])[j.val]'(by
      simp [expectedCpiInfosList]) = expectedCpiInfo s ip ([a0, a1, a2, a3, a4, a5, a6][j.val]'j.isLt) := by
  match j with
  | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ | ⟨4, _⟩ | ⟨5, _⟩ | ⟨6, _⟩ => exact ⟨_, rfl⟩

private theorem withdrawCallViews_get (S : StrictInput.Prefix 10 c wm sg ix pid) (j : Fin 7) :
    (withdrawCallViews S)[j.val]'(by simp [withdrawCallViews]) =
      S.slots.slotPtr (withdrawRoute j).1.val := by
  match j with
  | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ | ⟨4, _⟩ | ⟨5, _⟩ | ⟨6, _⟩ => rfl

private theorem slot_unchanged_other
    (S : StrictInput.Prefix 10 c wm sg ix pid)
    {sp : UInt64} {mid v u t post tCal : SvmState}
    (ctx : StagedCtx (reg := reg) (d := d) (fb := fb) (linked := linked)
      (caller := caller) (stack := stack) S sp v)
    (hVFrame : MemStackOr mid v (fun _ => False))
    (hPostMem : post.mem = t.mem)
    (hSpec : CpiForwardSpec v u t
      (withdrawLayout v.stackSp (S.slots.slotPtr 3) (S.slots.slotPtr 4) (S.slots.slotPtr 0)
        (S.slots.slotPtr 5) (S.slots.slotPtr 6) (S.slots.slotPtr 7) (S.slots.slotPtr 8)).call
      (S.slots.slotPtr 9) ⟨v.stackSp - 736 + 544, 9⟩
      (withdrawEntries (S.slots.slotPtr 3) (S.slots.slotPtr 4) (S.slots.slotPtr 0)
        (S.slots.slotPtr 5) (S.slots.slotPtr 6) (S.slots.slotPtr 7) (S.slots.slotPtr 8))
      (withdrawCallViews S) 736)
    (hPropEq : proposal (withdrawLayout v.stackSp (S.slots.slotPtr 3) (S.slots.slotPtr 4) (S.slots.slotPtr 0)
        (S.slots.slotPtr 5) (S.slots.slotPtr 6) (S.slots.slotPtr 7) (S.slots.slotPtr 8)).call u =
      commitCpiCalleeWritable u.mem ((withdrawLayout v.stackSp (S.slots.slotPtr 3) (S.slots.slotPtr 4)
        (S.slots.slotPtr 0) (S.slots.slotPtr 5) (S.slots.slotPtr 6) (S.slots.slotPtr 7)
        (S.slots.slotPtr 8)).call.inv u) tCal)
    (hMidEnc : Contract.Encodes c ⟨pid, wm, sg⟩ ((wLoc).apply c.acctOrEmpty) mid)
    {q : Nat} (hq : q < (wm).length)
    (wr : metaIsWritable wm ((wm)[q]'hq).key = true)
    (nd : ((txAccSpecs c wm sg)[q]'(txAccSpecs_length c wm sg ▸ hq)).isDup = false)
    (hq3 : q ≠ 3) (hq4 : q ≠ 4) (hq5 : q ≠ 5) (hq7 : q ≠ 7) :
    let key := ((wm)[q]'hq).key
    let ptr := accPtr ACC_MEM_LO (txAccSpecs c wm sg) q
    metaIsWritable (cScope).metas key = false ∧
    readChainAcctFromSlot post key ptr (c.acctOrEmpty key).executable =
      readChainAcctFromSlot mid key ptr (c.acctOrEmpty key).executable := by
  let L := withdrawLayout v.stackSp (S.slots.slotPtr 3) (S.slots.slotPtr 4) (S.slots.slotPtr 0)
    (S.slots.slotPtr 5) (S.slots.slotPtr 6) (S.slots.slotPtr 7) (S.slots.slotPtr 8)
  let key := ((wm)[q]'hq).key
  let ptr := accPtr ACC_MEM_LO (txAccSpecs c wm sg) q
  have hNe3 : key ≠ dex := canonical_key_ne_of_index_ne S hq nd (by decide) hq3
  have hNe4 : key ≠ mkt := canonical_key_ne_of_index_ne S hq nd (by decide) hq4
  have hNe5 : key ≠ dest := canonical_key_ne_of_index_ne S hq nd (by decide) hq5
  have hNe7 : key ≠ vault := canonical_key_ne_of_index_ne S hq nd (by decide) hq7
  have hRoCore : metaIsWritable (cScope).metas key = false := by
    simp [coreWithdrawScope, coreWithdrawMetas, metaIsWritable, hNe3.symm, hNe4.symm, hNe5.symm, hNe7.symm]
  obtain ⟨res, ndRes⟩ := CpiSlotEffect.ordered hSpec.wire ctx.vRoom.2 ctx.callHdrs rfl ctx.distinct
  have geom := ctx.geometry hSpec.wire
  have hEncQ := hMidEnc q hq wr nd
  have hSizeEq : (mid.readU64 (ptr + ABI.accDataLenOffset)).toNat = (c.acctOrEmpty key).data.size := by
    have hSz := congrArg (fun a : ChainAcct => a.data.size) hEncQ
    simp only [readChainAcctFromSlot, readByteArray_size] at hSz
    exact hSz.trans ((wLoc).metadata c.acctOrEmpty key).2.2.2
  have hSlotInfo := serializeTx_slot_info c wm sg ix pid S.bounds hq nd
  have hPtrLo : ACC_MEM_LO.toNat ≤ ptr.toNat := hSlotInfo.1
  have hPtrEnd : ptr.toNat + 88 + (mid.readU64 (ptr + ABI.accDataLenOffset)).toNat < 2 ^ 64 := by
    rw [hSizeEq]
    dsimp only [key, ptr]
    have hBound := hSlotInfo.2.1
    have : 0 ≤ ABI.maxPermittedDataIncrease.toNat := Nat.zero_le _
    omega
  have hStkLe : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
  refine ⟨hRoCore, readChainAcctFromSlot_eq_of_mem (Nat.le_of_lt hPtrEnd) fun x hxLo hxHi => ?_⟩
  have hxAbove : v.stackSp.toNat ≤ x.toNat := Nat.le_trans ctx.vRoom.2 (Nat.le_trans hStkLe (Nat.le_trans hPtrLo hxLo))
  have hUV : u.mem x = v.mem x := hSpec.wire.above x hxAbove
  have hVM : v.mem x = mid.mem x := hVFrame x fun bad => by
    rcases bad with low | f
    · exact Nat.not_lt_of_ge (Nat.le_trans hStkLe (Nat.le_trans hPtrLo hxLo)) low
    · exact f.elim
  have hRoOfIdx (j : Fin 7) (hEqQ : q = (withdrawRoute j).1.val)
      (hRoJ : cpiMetaAllowsWrite u.mem (L.call.inv u)
        ((expectedCpiInfosList v L.call.infosPtr (withdrawCallViews S))[j.val]'(by
          simp [expectedCpiInfosList])) = false) :
      t.mem x = u.mem x := by
    refine cpiSlot_unchanged_of_prop hSpec.ok (ptr := ptr)
      (endNat := ptr.toNat + 88 + (mid.readU64 (ptr + ABI.accDataLenOffset)).toNat) (fun y hyLo hyHi => ?_) x hxLo hxHi
    rw [hPropEq]
    have hViewEq : (withdrawCallViews S)[j.val]'(by simp [withdrawCallViews]) = ptr := by
      rw [withdrawCallViews_get S j, ← hEqQ]
      rfl
    obtain ⟨ip, hIp⟩ := expectedCpiInfos7_get v L.call.infosPtr (S.slots.slotPtr 3) (S.slots.slotPtr 4)
      (S.slots.slotPtr 0) (S.slots.slotPtr 5) (S.slots.slotPtr 6) (S.slots.slotPtr 7) (S.slots.slotPtr 8) j
    have hLenV : ((expectedCpiInfosList v L.call.infosPtr (withdrawCallViews S))[j.val]'(by
        simp [expectedCpiInfosList])).dataLen.toNat = (c.acctOrEmpty key).data.size := by
      have hVLen : ((expectedCpiInfosList v L.call.infosPtr (withdrawCallViews S))[j.val]'(by
          simp [expectedCpiInfosList])).dataLen =
          v.readU64 (S.slots.slotPtr (withdrawRoute j).1.val + ABI.accDataLenOffset) := by
        rw [hIp, withdrawCallViews_get S j]
        rfl
      rw [hVLen]
      obtain ⟨hdr, clean⟩ := ctx.headers _ (withdrawRoute j).1.isLt
      rw [(HdrEq.of_avoids ctx.frameSV hdr clean).dataLen]
      have hImg := (AccountImage.of_input (bundle10 S)
        (st := swapCpi runtime linked { S.slots.sPre with stackSp := sp })
        rfl (withdrawRoute j).1 rfl).2
      have hSzJ := hImg.size
      subst hEqQ
      exact hSzJ
    exact commitCpiCalleeWritable_ro_slot res ndRes geom (i := j.val) (by simp [expectedCpiInfosList]) hRoJ y
      ⟨by
        rw [hViewEq, hLenV, ← hSizeEq]
        exact hyHi, hViewEq ▸ hyLo⟩
  have hRoMeta (j : Fin 7) (hNotWr : j.val = 2 ∨ j.val = 4 ∨ j.val = 6) :
      cpiMetaAllowsWrite u.mem (L.call.inv u)
        ((expectedCpiInfosList v L.call.infosPtr (withdrawCallViews S))[j.val]'(by
          simp [expectedCpiInfosList])) = false := by
    have hEntWin : ∀ e ∈ withdrawEntries (S.slots.slotPtr 3) (S.slots.slotPtr 4) (S.slots.slotPtr 0)
        (S.slots.slotPtr 5) (S.slots.slotPtr 6) (S.slots.slotPtr 7) (S.slots.slotPtr 8),
        e.2.1 ≠ 0 → AccWindow e.1 := fun e he _ => by
      simp only [withdrawEntries, List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact AccWindow.of_inAccMem88 (ctx.headers 3 (by decide)).1
      · exact AccWindow.of_inAccMem88 (ctx.headers 4 (by decide)).1
      · exact AccWindow.of_inAccMem88 (ctx.headers 0 (by decide)).1
      · exact AccWindow.of_inAccMem88 (ctx.headers 5 (by decide)).1
      · exact AccWindow.of_inAccMem88 (ctx.headers 6 (by decide)).1
      · exact AccWindow.of_inAccMem88 (ctx.headers 7 (by decide)).1
      · exact AccWindow.of_inAccMem88 (ctx.headers 8 (by decide)).1
    obtain ⟨ip, hIp⟩ := expectedCpiInfos7_get v L.call.infosPtr (S.slots.slotPtr 3) (S.slots.slotPtr 4)
      (S.slots.slotPtr 0) (S.slots.slotPtr 5) (S.slots.slotPtr 6) (S.slots.slotPtr 7) (S.slots.slotPtr 8) j
    rw [hIp, withdrawCallViews_get S j]
    refine CpiCommitted.readonly_meta_preserved hSpec.wire ctx.vRoom.2 _
      (AccWindow.of_inAccMem88 (ctx.headers _ (withdrawRoute j).1.isLt).1) hEntWin (fun e he wnz => ?_) ip
    have hKeyV (r : Nat) (hr : r < 10) : accKey v (S.slots.slotPtr r) = (bundle10 S).key ⟨r, hr⟩ :=
      CpiFunding.callerKey (bundle10 S) ctx.txInv (i := ⟨r, hr⟩) rfl
    have hD := distinct10_of_prefix S
    rw [hKeyV (withdrawRoute j).1.val (withdrawRoute j).1.isLt]
    simp only [withdrawEntries, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rw [hKeyV 3 (by decide)]
      rcases hNotWr with h2 | h4 | h6
      · exact (Fin.ext h2 : j = ⟨2, by decide⟩) ▸ hD.d0
      · exact (Fin.ext h4 : j = ⟨4, by decide⟩) ▸ hD.d6
      · exact (Fin.ext h6 : j = ⟨6, by decide⟩) ▸ hD.d8
    · rw [hKeyV 4 (by decide)]
      rcases hNotWr with h2 | h4 | h6
      · exact (Fin.ext h2 : j = ⟨2, by decide⟩) ▸ hD.m0
      · exact (Fin.ext h4 : j = ⟨4, by decide⟩) ▸ hD.m6
      · exact (Fin.ext h6 : j = ⟨6, by decide⟩) ▸ hD.m8
    · exact absurd rfl wnz
    · rw [hKeyV 5 (by decide)]
      rcases hNotWr with h2 | h4 | h6
      · exact (Fin.ext h2 : j = ⟨2, by decide⟩) ▸ hD.dst0
      · exact (Fin.ext h4 : j = ⟨4, by decide⟩) ▸ hD.dst6
      · exact (Fin.ext h6 : j = ⟨6, by decide⟩) ▸ hD.dst8
    · exact absurd rfl wnz
    · rw [hKeyV 7 (by decide)]
      rcases hNotWr with h2 | h4 | h6
      · exact (Fin.ext h2 : j = ⟨2, by decide⟩) ▸ hD.v0
      · exact (Fin.ext h4 : j = ⟨4, by decide⟩) ▸ hD.v6
      · exact (Fin.ext h6 : j = ⟨6, by decide⟩) ▸ hD.v8
    · exact absurd rfl wnz
  have hTU : t.mem x = u.mem x := by
    by_cases hq0 : q = 0
    · exact hRoOfIdx ⟨2, by decide⟩ hq0 (hRoMeta ⟨2, by decide⟩ (Or.inl rfl))
    · by_cases hq6 : q = 6
      · exact hRoOfIdx ⟨4, by decide⟩ hq6 (hRoMeta ⟨4, by decide⟩ (Or.inr (Or.inl rfl)))
      · by_cases hq8 : q = 8
        · exact hRoOfIdx ⟨6, by decide⟩ hq8 (hRoMeta ⟨6, by decide⟩ (Or.inr (Or.inr rfl)))
        · refine cpiSlot_unchanged_of_prop hSpec.ok (ptr := ptr)
            (endNat := ptr.toNat + 88 + (mid.readU64 (ptr + ABI.accDataLenOffset)).toNat)
            (fun y hyLo hyHi => ?_) x hxLo hxHi
          rw [hPropEq]
          refine commitCpiCalleeWritable_outside_views res ndRes geom fun j hj => ?_
          have hj7 : j < 7 := by simpa [expectedCpiInfosList] using hj
          let r : Fin 7 := ⟨j, hj7⟩
          have hkNe : q ≠ (withdrawRoute r).1.val := by
            match r with
            | ⟨0, _⟩ => exact hq3
            | ⟨1, _⟩ => exact hq4
            | ⟨2, _⟩ => exact hq0
            | ⟨3, _⟩ => exact hq5
            | ⟨4, _⟩ => exact hq6
            | ⟨5, _⟩ => exact hq7
            | ⟨6, _⟩ => exact hq8
          have hViewEq : (withdrawCallViews S)[j]'(by
              simp [withdrawCallViews]
              exact hj7) =
              S.slots.slotPtr (withdrawRoute r).1.val := withdrawCallViews_get S r
          obtain ⟨ipR, hIpR⟩ := expectedCpiInfos7_get v L.call.infosPtr (S.slots.slotPtr 3) (S.slots.slotPtr 4)
            (S.slots.slotPtr 0) (S.slots.slotPtr 5) (S.slots.slotPtr 6) (S.slots.slotPtr 7) (S.slots.slotPtr 8) r
          have hLenR : ((expectedCpiInfosList v L.call.infosPtr (withdrawCallViews S))[j]'hj).dataLen.toNat =
              (c.acctOrEmpty ((wm)[(withdrawRoute r).1.val]'(Nat.lt_of_lt_of_le (withdrawRoute r).1.isLt
                wm_len_ge10)).key).data.size := by
            have hVLen : ((expectedCpiInfosList v L.call.infosPtr (withdrawCallViews S))[j]'hj).dataLen =
                v.readU64 (S.slots.slotPtr (withdrawRoute r).1.val + ABI.accDataLenOffset) := by
              rw [hIpR, withdrawCallViews_get S r]
              rfl
            rw [hVLen]
            obtain ⟨hdr, clean⟩ := ctx.headers _ (withdrawRoute r).1.isLt
            rw [(HdrEq.of_avoids ctx.frameSV hdr clean).dataLen]
            exact (AccountImage.of_input (bundle10 S)
              (st := swapCpi runtime linked { S.slots.sPre with stackSp := sp }) rfl (withdrawRoute r).1 rfl).2.size
          have hDisj := serializeTx_nonDup_disj_slots c wm sg ix pid S.bounds hq
            (Nat.lt_of_lt_of_le (withdrawRoute r).1.isLt wm_len_ge10) hkNe nd
            (of_decide_eq_true (S.full ⟨(withdrawRoute r).1.val,
              Nat.lt_of_lt_of_le (withdrawRoute r).1.isLt wm_len_ge10⟩ (withdrawRoute r).1.isLt))
          have hInfoHi := (geom.shape j hj).infoHi
          constructor
          · rw [hViewEq, hLenR]
            have hMaxGe : 0 ≤ ABI.maxPermittedDataIncrease.toNat := Nat.zero_le _
            rw [hSizeEq] at hyHi
            dsimp only [TxSlotBundle.slotPtr, TxSlotBundle.specs, ptr, key] at hDisj hyLo hyHi ⊢
            rcases hDisj with hL | hR
            · exact Or.inl (by omega)
            · exact Or.inr (by omega)
          · exact Or.inr (Nat.le_trans (Nat.le_trans (by omega) hInfoHi)
              (Nat.le_trans hStkLe (Nat.le_trans hPtrLo hyLo)))
  exact hPostMem ▸ hTU.trans (hUV.trans hVM)

private theorem transferBalanceWrites_disj_other {cs tCal : SvmState} {views : List SerializedAccSpec}
    {b : PromiseCoreDebitFwd.Bucket}
    (hValid : ValidSerializedInput cs ACC_MEM_LO views 9) (hLen : 7 ≤ views.length)
    (hNd : ∀ r (hr : r < 7), (views[r]'(Nat.lt_of_lt_of_le hr hLen)).isDup = false)
    (hVLen : cs.readU64 (accPtr ACC_MEM_LO views 5 + ABI.accDataLenOffset) = 165)
    (hDLen : cs.readU64 (accPtr ACC_MEM_LO views 3 + ABI.accDataLenOffset) = 165)
    (hSplFrame : MemStackOr (PromiseCoreDebitFwd.debitStaged cs views b) tCal
      (ConstructiveAuto.transferBalanceWrites (accPtr ACC_MEM_LO views 5) (accPtr ACC_MEM_LO views 3)))
    {j : Nat} (hj : j < 7) (hne5 : j ≠ 5) (hne3 : j ≠ 3) {len : UInt64}
    (hLenJ : cs.readU64 (accPtr ACC_MEM_LO views j + ABI.accDataLenOffset) = len)
    {off : Nat} (hoff : off < len.toNat) :
    tCal.mem (dataPtr (accPtr ACC_MEM_LO views j) + UInt64.ofNat off) =
      (PromiseCoreDebitFwd.debitStaged cs views b).mem
        (dataPtr (accPtr ACC_MEM_LO views j) + UInt64.ofNat off) := by
  have r5 := record hValid (Nat.lt_of_lt_of_le (by decide : 5 < 7) hLen) (hNd 5 (by decide))
    (UInt64.le_of_eq hVLen.symm)
  have r3 := record hValid (Nat.lt_of_lt_of_le (by decide : 3 < 7) hLen) (hNd 3 (by decide))
    (UInt64.le_of_eq hDLen.symm)
  have rJ := record hValid (Nat.lt_of_lt_of_le hj hLen) (hNd j hj) (UInt64.le_of_eq hLenJ.symm)
  have hNW := rJ.span.2
  have hAdd : (dataPtr (accPtr ACC_MEM_LO views j) + UInt64.ofNat off).toNat =
      (dataPtr (accPtr ACC_MEM_LO views j)).toNat + off := by
    rw [u64_add_toNat_noWrap (by
      rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
      omega), UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
  have hIn : inSpan (dataPtr (accPtr ACC_MEM_LO views j)) len
      (dataPtr (accPtr ACC_MEM_LO views j) + UInt64.ofNat off) := ⟨by omega, by omega⟩
  refine hSplFrame _ fun bad => ?_
  rcases bad with low | h5 | h3
  · have : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
    have := rJ.span.1
    omega
  · exact not_inSpan_of_spansDisjoint (rJ.disjoint (r5.field (off := 64) (n := 8) (by decide)) hValid hne5) hIn h5
  · exact not_inSpan_of_spansDisjoint (rJ.disjoint (r3.field (off := 64) (n := 8) (by decide)) hValid hne3) hIn h3

private theorem transferBalanceWrites_disj_self {cs tCal : SvmState} {views : List SerializedAccSpec}
    {b : PromiseCoreDebitFwd.Bucket}
    (hValid : ValidSerializedInput cs ACC_MEM_LO views 9) (hLen : 7 ≤ views.length)
    (hNd : ∀ r (hr : r < 7), (views[r]'(Nat.lt_of_lt_of_le hr hLen)).isDup = false)
    (hVLen : cs.readU64 (accPtr ACC_MEM_LO views 5 + ABI.accDataLenOffset) = 165)
    (hDLen : cs.readU64 (accPtr ACC_MEM_LO views 3 + ABI.accDataLenOffset) = 165)
    (hSplFrame : MemStackOr (PromiseCoreDebitFwd.debitStaged cs views b) tCal
      (ConstructiveAuto.transferBalanceWrites (accPtr ACC_MEM_LO views 5) (accPtr ACC_MEM_LO views 3)))
    {j : Nat} (hj : j = 5 ∨ j = 3) {off : Nat} (hoff : off < 165) (hOut : off < 64 ∨ 72 ≤ off) :
    tCal.mem (dataPtr (accPtr ACC_MEM_LO views j) + UInt64.ofNat off) =
      (PromiseCoreDebitFwd.debitStaged cs views b).mem
        (dataPtr (accPtr ACC_MEM_LO views j) + UInt64.ofNat off) := by
  have r5 := record hValid (Nat.lt_of_lt_of_le (by decide : 5 < 7) hLen) (hNd 5 (by decide))
    (UInt64.le_of_eq hVLen.symm)
  have r3 := record hValid (Nat.lt_of_lt_of_le (by decide : 3 < 7) hLen) (hNd 3 (by decide))
    (UInt64.le_of_eq hDLen.symm)
  have h165 : (165 : UInt64).toNat = 165 := rfl
  have h64 : (64 : UInt64).toNat = 64 := rfl
  rcases hj with rfl | rfl
  · have hNW := r5.span.2
    have hAdd : (dataPtr (accPtr ACC_MEM_LO views 5) + UInt64.ofNat off).toNat =
        (dataPtr (accPtr ACC_MEM_LO views 5)).toNat + off := by
      rw [u64_add_toNat_noWrap (by
        rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
        omega), UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
    have hIn : inSpan (dataPtr (accPtr ACC_MEM_LO views 5)) 165
        (dataPtr (accPtr ACC_MEM_LO views 5) + UInt64.ofNat off) := ⟨by omega, by omega⟩
    refine hSplFrame _ fun bad => ?_
    rcases bad with low | h5 | h3
    · have : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
      have := r5.span.1
      omega
    · have hBase : (dataPtr (accPtr ACC_MEM_LO views 5) + 64).toNat =
          (dataPtr (accPtr ACC_MEM_LO views 5)).toNat + 64 := u64_add_toNat_noWrap (by omega)
      unfold inSpan at h5
      have : (8 : UInt64).toNat = 8 := rfl
      omega
    · exact not_inSpan_of_spansDisjoint
        (r5.disjoint (r3.field (off := 64) (n := 8) (by decide)) hValid (by decide)) hIn h3
  · have hNW := r3.span.2
    have hAdd : (dataPtr (accPtr ACC_MEM_LO views 3) + UInt64.ofNat off).toNat =
        (dataPtr (accPtr ACC_MEM_LO views 3)).toNat + off := by
      rw [u64_add_toNat_noWrap (by
        rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
        omega), UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
    have hIn : inSpan (dataPtr (accPtr ACC_MEM_LO views 3)) 165
        (dataPtr (accPtr ACC_MEM_LO views 3) + UInt64.ofNat off) := ⟨by omega, by omega⟩
    refine hSplFrame _ fun bad => ?_
    rcases bad with low | h5 | h3
    · have : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
      have := r3.span.1
      omega
    · exact not_inSpan_of_spansDisjoint
        (r3.disjoint (r5.field (off := 64) (n := 8) (by decide)) hValid (by decide)) hIn h5
    · have hBase : (dataPtr (accPtr ACC_MEM_LO views 3) + 64).toNat =
          (dataPtr (accPtr ACC_MEM_LO views 3)).toNat + 64 := u64_add_toNat_noWrap (by omega)
      unfold inSpan at h3
      have : (8 : UInt64).toNat = 8 := rfl
      omega

private theorem cpiStep_txAlloc_le {call : CpiCallArgs} {u t : SvmState}
    (h : CpiStep call 0 u t) : u.txDataAllocated ≤ MAX_TX_DATA_ALLOC := by
  unfold CpiStep sysInvokeSignedC at h
  by_cases hBad : (call.ixPtr == 0 || (call.infosLen != 0 && call.infosPtr == 0) || call.infosLen > 255) = true
  · simp -zeta only [hBad, ↓reduceIte] at h
    cases h
  · simp -zeta only [hBad, Bool.false_eq_true, ↓reduceIte] at h
    let inv := decodeCpiInvocation u.mem call.ixPtr call.infosPtr call.infosLen call.seedsPtr call.seedsLen
      u.callerProgramId u.txDataAllocated u.callerSlotPrivileges
      u.slot u.epochStartTimestamp u.epoch u.leaderScheduleEpoch u.unixTimestamp u.rent
      u.callerSlotOrigDataLens
    by_cases hPriv : (!cpiPrivilegesValid u.mem inv || !cpiAccountInfosValid u.mem inv) = true
    · simp only [inv, hPriv, ↓reduceIte] at h
      cases h
    · simp only [inv, hPriv, Bool.false_eq_true, ↓reduceIte] at h
      by_cases hBase : (u.cpiBaselineMem.isSome &&
          !cpiDirectDiffValid (u.cpiBaselineMem.getD u.mem) u.mem u.callerProgramId
            u.cpiBaselineSlots) = true
      · simp only [hBase, ↓reduceIte] at h
        cases h
      · simp only [hBase, Bool.false_eq_true, ↓reduceIte] at h
        cases hCall : u.cpiHandler u.mem inv with
        | mk rc prop =>
          simp only [inv, hCall] at h
          by_cases hRcNe : (rc != 0) = true
          · simp only [hRcNe, ↓reduceIte] at h
            cases h
          · simp only [hRcNe, Bool.false_eq_true, ↓reduceIte] at h
            by_cases hCom : (cpiModeOf u inv == .committed &&
                !cpiCommittedWritebackOk u.mem prop inv) = true
            · simp only [inv, hCom, ↓reduceIte] at h
              cases h
            · simp only [inv, hCom, Bool.false_eq_true, ↓reduceIte] at h
              by_cases hDL : (!cpiDataLensValid u.mem prop inv (cpiActiveInfos u.mem inv)) = true
              · simp only [inv, hDL, ↓reduceIte] at h
                cases h
              · simp only [inv, hDL, Bool.false_eq_true, ↓reduceIte] at h
                by_cases hOver :
                    (u.txDataAllocated + cpiTotalDataIncrease u.mem prop inv (cpiActiveInfos u.mem inv) <
                      u.txDataAllocated ||
                    u.txDataAllocated + cpiTotalDataIncrease u.mem prop inv (cpiActiveInfos u.mem inv) >
                      MAX_TX_DATA_ALLOC) = true
                · simp only [inv, hOver, ↓reduceIte] at h
                  cases h
                · simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at hOver
                  exact UInt64.le_trans (UInt64.not_lt.mp hOver.1) (UInt64.not_lt.mp hOver.2)

private theorem withdraw_slot_committed
    (S : StrictInput.Prefix 10 c wm sg ix pid)
    {sp : UInt64} {v u t post cs tCal : SvmState}
    (ctx : StagedCtx (reg := reg) (d := d) (fb := fb) (linked := linked)
      (caller := caller) (stack := stack) S sp v)
    (hPostMem : post.mem = t.mem)
    (hSpec : CpiForwardSpec v u t
      (withdrawLayout v.stackSp (S.slots.slotPtr 3) (S.slots.slotPtr 4) (S.slots.slotPtr 0)
        (S.slots.slotPtr 5) (S.slots.slotPtr 6) (S.slots.slotPtr 7) (S.slots.slotPtr 8)).call
      (S.slots.slotPtr 9) ⟨v.stackSp - 736 + 544, 9⟩
      (withdrawEntries (S.slots.slotPtr 3) (S.slots.slotPtr 4) (S.slots.slotPtr 0)
        (S.slots.slotPtr 5) (S.slots.slotPtr 6) (S.slots.slotPtr 7) (S.slots.slotPtr 8))
      (withdrawCallViews S) 736)
    {inner : VerifyCpiHandler} {linked' : List (List UInt8)}
    {ret : (UInt64 → UInt8) → CpiInvocation → Option (List UInt8 × List UInt8)}
    (hRun : marshalCpiCalleeStateWith core u.mem
      ((withdrawLayout v.stackSp (S.slots.slotPtr 3) (S.slots.slotPtr 4) (S.slots.slotPtr 0)
        (S.slots.slotPtr 5) (S.slots.slotPtr 6) (S.slots.slotPtr 7) (S.slots.slotPtr 8)).call.inv u)
      inner linked' ret = some cs)
    (hPropEq : proposal (withdrawLayout v.stackSp (S.slots.slotPtr 3) (S.slots.slotPtr 4) (S.slots.slotPtr 0)
        (S.slots.slotPtr 5) (S.slots.slotPtr 6) (S.slots.slotPtr 7) (S.slots.slotPtr 8)).call u =
      commitCpiCalleeWritable u.mem ((withdrawLayout v.stackSp (S.slots.slotPtr 3) (S.slots.slotPtr 4)
        (S.slots.slotPtr 0) (S.slots.slotPtr 5) (S.slots.slotPtr 6) (S.slots.slotPtr 7)
        (S.slots.slotPtr 8)).call.inv u) tCal)
    (hCom : cpiModeOf u ((withdrawLayout v.stackSp (S.slots.slotPtr 3) (S.slots.slotPtr 4) (S.slots.slotPtr 0)
        (S.slots.slotPtr 5) (S.slots.slotPtr 6) (S.slots.slotPtr 7) (S.slots.slotPtr 8)).call.inv u) = .committed)
    (hValidCs : ValidSerializedInput cs ACC_MEM_LO
      (cpiCalleeAccSpecs u.mem ((withdrawLayout v.stackSp (S.slots.slotPtr 3) (S.slots.slotPtr 4) (S.slots.slotPtr 0)
        (S.slots.slotPtr 5) (S.slots.slotPtr 6) (S.slots.slotPtr 7) (S.slots.slotPtr 8)).call.inv u)) 9)
    (hDataFrame : MemStackOr cs tCal (DataByte ACC_MEM_LO
      (cpiCalleeAccSpecs u.mem ((withdrawLayout v.stackSp (S.slots.slotPtr 3) (S.slots.slotPtr 4) (S.slots.slotPtr 0)
        (S.slots.slotPtr 5) (S.slots.slotPtr 6) (S.slots.slotPtr 7) (S.slots.slotPtr 8)).call.inv u))))
    (j : Fin 7)
    (hNdCs : ((cpiCalleeAccSpecs u.mem ((withdrawLayout v.stackSp (S.slots.slotPtr 3) (S.slots.slotPtr 4)
        (S.slots.slotPtr 0) (S.slots.slotPtr 5) (S.slots.slotPtr 6) (S.slots.slotPtr 7)
        (S.slots.slotPtr 8)).call.inv u))[j.val]'(by
      obtain ⟨res, _⟩ := CpiSlotEffect.ordered hSpec.wire ctx.vRoom.2 ctx.callHdrs rfl ctx.distinct
      rw [cpiCalleeAccSpecs_length res]
      simp [expectedCpiInfosList])).isDup = false)
    (hIdx : (expectedCpiMetasList (withdrawEntries (S.slots.slotPtr 3) (S.slots.slotPtr 4) (S.slots.slotPtr 0)
        (S.slots.slotPtr 5) (S.slots.slotPtr 6) (S.slots.slotPtr 7) (S.slots.slotPtr 8)))[j.val]? =
      some (expectedCpiMeta (S.slots.slotPtr (withdrawRoute j).1.val) 1 0))
    (hwMeta : metaIsWritable wm ((bundle10 S).key (withdrawRoute j).1) = true)
    {len : UInt64} (hSz : ((bundle10 S).acct (withdrawRoute j).1).data.size = len.toNat)
    (hLenMax : len ≤ MAX_ACCOUNT_DATA_LEN) (hNe0 : (withdrawRoute j).1.val ≠ 0)
    (hNe1 : (withdrawRoute j).1.val ≠ 1) :
    let b10 := bundle10 S
    let L := withdrawLayout v.stackSp (S.slots.slotPtr 3) (S.slots.slotPtr 4) (S.slots.slotPtr 0)
      (S.slots.slotPtr 5) (S.slots.slotPtr 6) (S.slots.slotPtr 7) (S.slots.slotPtr 8)
    let cSpecs := cpiCalleeAccSpecs u.mem (L.call.inv u)
    let idx := (withdrawRoute j).1
    let slot := S.slots.slotPtr idx.val
    let calSlot := accPtr ACC_MEM_LO cSpecs j.val
    post.readU64 (slot + ABI.accLamportsOffset) = (b10.acct idx).lamports ∧
    post.readU64 (slot + ABI.accDataLenOffset) = len ∧
    readPubkey post (slot + ABI.accOwnerOffset) = (b10.acct idx).owner ∧
    ∀ off, off < len.toNat → post.mem (dataPtr slot + UInt64.ofNat off) =
      tCal.mem (dataPtr calSlot + UInt64.ofNat off) := by
  let b10 := bundle10 S
  let st := swapCpi runtime linked { S.slots.sPre with stackSp := sp }
  let L := withdrawLayout v.stackSp (S.slots.slotPtr 3) (S.slots.slotPtr 4) (S.slots.slotPtr 0)
    (S.slots.slotPtr 5) (S.slots.slotPtr 6) (S.slots.slotPtr 7) (S.slots.slotPtr 8)
  let inv := L.call.inv u
  let cSpecs := cpiCalleeAccSpecs u.mem inv
  let idx := (withdrawRoute j).1
  let slot := S.slots.slotPtr idx.val
  let calSlot := accPtr ACC_MEM_LO cSpecs j.val
  obtain ⟨res, nd⟩ := CpiSlotEffect.ordered hSpec.wire ctx.vRoom.2 ctx.callHdrs rfl ctx.distinct
  have geom := ctx.geometry hSpec.wire
  have hWrCaller : SplTokenSpecs.accCallerWritable v slot = true :=
    (SplTokenSpecs.accCallerWritable_iff_metaIsWritable c wm sg ix pid b10.hB ctx.txInv.cfg.privileges
      (Nat.lt_of_lt_of_le idx.isLt b10.hLen) (b10.hNonDup idx rfl)).mpr hwMeta
  have hjRes : j.val < (expectedCpiInfosList v L.call.infosPtr (withdrawCallViews S)).length := by
    simp [expectedCpiInfosList]
  obtain ⟨ip, hIp⟩ := expectedCpiInfos7_get v L.call.infosPtr (S.slots.slotPtr 3) (S.slots.slotPtr 4)
    (S.slots.slotPtr 0) (S.slots.slotPtr 5) (S.slots.slotPtr 6) (S.slots.slotPtr 7) (S.slots.slotPtr 8) j
  rw [withdrawCallViews_get S j] at hIp
  have hW := hSpec.ok.writable_view (i := j.val) (w := 1) (sg := 0) (infoPtr := ip) hSpec.wire ctx.vRoom.2
    (AccWindow.of_inAccMem (ctx.headers idx.val idx.isLt).1) hIdx (by decide) hWrCaller
  rw [← hIp] at hW
  have hHdrV := HdrEq.of_avoids ctx.frameSV (ctx.headers idx.val idx.isLt).1 (ctx.headers idx.val idx.isLt).2
  have hImgSt := (AccountImage.of_input b10 (st := st) rfl idx rfl).2
  have hLenV : v.readU64 (slot + ABI.accDataLenOffset) = len := hHdrV.dataLen.trans (hImgSt.length hSz)
  have hInfoDataLen : ((expectedCpiInfosList v L.call.infosPtr (withdrawCallViews S))[j.val]'hjRes).dataLen = len := by
    rw [hIp]
    exact hLenV
  have hImgCs := withdraw_core_image S ctx hSpec.wire hSpec.ok.privileges hRun j hNe0 hNe1 hSz
  have hUVMem : MemStackOr v u (fun _ => False) := fun p hp =>
    hSpec.wire.above p (Nat.le_trans ctx.vRoom.2 (Nat.le_of_not_lt fun hlt => hp (Or.inl hlt)))
  have hUVHdr : HdrEq v u slot :=
    HdrEq.of_avoids hUVMem (ctx.headers idx.val idx.isLt).1 (fun _ _ f => f.elim)
  have hStLam : st.readU64 (slot + ABI.accLamportsOffset) = (b10.acct idx).lamports :=
    (b10.slot_info (i := idx) rfl).2.2.2.2.2.1
  have hSlotLam : ((expectedCpiInfosList v L.call.infosPtr (withdrawCallViews S))[j.val]'hjRes).lamportsPtr =
      slot + ABI.accLamportsOffset := by
    rw [hIp]
    rfl
  have hSlotLen : ((expectedCpiInfosList v L.call.infosPtr (withdrawCallViews S))[j.val]'hjRes).lamportsPtr + 8 =
      slot + ABI.accDataLenOffset := by
    rw [hIp]
    exact u64_add_assoc slot ABI.accLamportsOffset 8
  have hSlotOwn : ((expectedCpiInfosList v L.call.infosPtr (withdrawCallViews S))[j.val]'hjRes).ownerPtr =
      slot + ABI.accOwnerOffset := by
    rw [hIp]
    rfl
  have hSlotDat : ((expectedCpiInfosList v L.call.infosPtr (withdrawCallViews S))[j.val]'hjRes).dataPtr =
      dataPtr slot := by
    rw [hIp]
    rfl
  have hjSpecs : j.val < cSpecs.length := by
    rw [cpiCalleeAccSpecs_length res]
    exact hjRes
  have hCsLamEq : cs.readU64 (calSlot + ABI.accLamportsOffset) =
      u.readU64 ((expectedCpiInfosList v L.call.infosPtr (withdrawCallViews S))[j.val]'hjRes).lamportsPtr := by
    have hVSlot := hValidCs.slotsValid j.val hjSpecs
    unfold ValidAccSlot at hVSlot
    rw [hNdCs] at hVSlot
    simp only [Bool.false_eq_true, ↓reduceIte] at hVSlot
    have hSpecOf : cSpecs =
        cpiCalleeAccSpecsOf u.mem inv (expectedCpiInfosList v L.call.infosPtr (withdrawCallViews S)) := by
      dsimp only [cSpecs, cpiCalleeAccSpecs]
      rw [res]
    have hSpecAt : cSpecs[j.val]'hjSpecs =
        cpiCalleeAccSpec u.mem inv ((expectedCpiInfosList v L.call.infosPtr (withdrawCallViews S))[j.val]'hjRes) := by
      have hNdOf : ((cpiCalleeAccSpecsOf u.mem inv
          (expectedCpiInfosList v L.call.infosPtr (withdrawCallViews S)))[j.val]'(by
          rw [← hSpecOf]
          exact hjSpecs)).isDup = false := by
        have hC : cSpecs[j.val]'hjSpecs = (cpiCalleeAccSpecsOf u.mem inv
            (expectedCpiInfosList v L.call.infosPtr (withdrawCallViews S)))[j.val]'(by
              rw [← hSpecOf]
              exact hjSpecs) := by
          simp only [hSpecOf]
        rw [← hC]
        exact hNdCs
      simpa only [hSpecOf] using cpiCalleeAccSpecsOf_nonDup_eq u.mem inv
        (expectedCpiInfosList v L.call.infosPtr (withdrawCallViews S)) hjRes hNdOf
    rw [hVSlot.2.2.2.2.2.2.1, hSpecAt]
    exact memReadU64_eq_readU64 ..
  have hSlotEq : slot = b10.slotPtr idx.val := rfl
  have hStLen : st.readU64 (slot + ABI.accDataLenOffset) = len := hSlotEq.symm ▸ hImgSt.length hSz
  have hCsLen : cs.readU64 (calSlot + ABI.accDataLenOffset) = len := hImgCs.length hSz
  have hStOwn : accOwner st slot = (b10.acct idx).owner := hSlotEq.symm ▸ hImgSt.owner
  have hCsOwn : accOwner cs calSlot = (b10.acct idx).owner := hImgCs.owner
  have hCsLenU : cs.readU64 (calSlot + ABI.accDataLenOffset) = u.readU64 (slot + ABI.accDataLenOffset) :=
    hCsLen.trans (hStLen.symm.trans (hHdrV.dataLen.symm.trans hUVHdr.dataLen.symm))
  have hCsOwnU : readPubkey cs (calSlot + ABI.accOwnerOffset) = readPubkey u (slot + ABI.accOwnerOffset) :=
    hCsOwn.trans (hStOwn.symm.trans (hHdrV.owner.symm.trans hUVHdr.owner.symm))
  obtain ⟨hLamT, hLenT, hOwnT, hDatT⟩ := writable_slot_committed_readback
    (call := L.call) (resolved := expectedCpiInfosList v L.call.infosPtr (withdrawCallViews S))
    (views := withdrawCallViews S) hjRes hSpec.ok hCom hPropEq res nd geom
    hSpec.wire.infos hW (by
      rw [hInfoDataLen]
      exact hLenMax) hValidCs hNdCs hDataFrame hCsLamEq
    (by
      rw [hSlotLen]
      exact hCsLenU)
    (by
      rw [hSlotOwn]
      exact hCsOwnU)
  rw [hSlotLam] at hLamT
  rw [hSlotLen] at hLenT
  rw [hSlotOwn] at hOwnT
  rw [hSlotDat, hInfoDataLen] at hDatT
  have hPostLam : post.readU64 (slot + ABI.accLamportsOffset) = t.readU64 (slot + ABI.accLamportsOffset) := by
    rw [← memReadU64_eq_readU64, ← memReadU64_eq_readU64, hPostMem]
  have hPostLen : post.readU64 (slot + ABI.accDataLenOffset) = t.readU64 (slot + ABI.accDataLenOffset) := by
    rw [← memReadU64_eq_readU64, ← memReadU64_eq_readU64, hPostMem]
  have hPostOwn : readPubkey post (slot + ABI.accOwnerOffset) = readPubkey t (slot + ABI.accOwnerOffset) := by
    unfold readPubkey
    rw [← memReadU64_eq_readU64, ← memReadU64_eq_readU64, ← memReadU64_eq_readU64, ← memReadU64_eq_readU64,
      ← memReadU64_eq_readU64, ← memReadU64_eq_readU64, ← memReadU64_eq_readU64, ← memReadU64_eq_readU64, hPostMem]
  refine ⟨hPostLam.trans (hLamT.trans (hUVHdr.lamports.trans (hHdrV.lamports.trans hStLam))),
    hPostLen.trans (hLenT.trans (hUVHdr.dataLen.trans hLenV)),
    hPostOwn.trans (hOwnT.trans (hUVHdr.owner.trans (hHdrV.owner.trans hStOwn))),
    fun off hoff => (congrFun hPostMem _).trans (hDatT off hoff)⟩

private theorem dataPtr_add_ofNat_eq {p o : UInt64} {r : Nat}
    (hr : r < 8) (hFit : o.toNat + 8 < 2 ^ 64) :
    p + o + UInt64.ofNat r = p + UInt64.ofNat (o.toNat + r) := by
  rw [u64_add_assoc]
  congr 1
  apply UInt64.toNat_inj.mp
  rw [u64_add_toNat_noWrap (by
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
    omega), UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega),
    UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]

private theorem slot_dataPtr_noWrap
    (S : StrictInput.Prefix 10 c wm sg ix pid) (i : Nat) (hi : i < 10) :
    (dataPtr (S.slots.slotPtr i)).toNat +
      (c.acctOrEmpty ((wm)[i]'(Nat.lt_of_lt_of_le hi wm_len_ge10)).key).data.size ≤ 2 ^ 64 := by
  have hi' : i < (wm).length := Nat.lt_of_lt_of_le hi wm_len_ge10
  have hInfo := serializeTx_slot_info c wm sg ix pid S.bounds hi' (of_decide_eq_true (S.full ⟨i, hi'⟩ hi))
  have : ABI.accDataOffset.toNat = 88 := rfl
  have : 0 ≤ ABI.maxPermittedDataIncrease.toNat := Nat.zero_le _
  dsimp only [TxSlotBundle.slotPtr, TxSlotBundle.specs]
  have hEq : (dataPtr (accPtr ACC_MEM_LO (txAccSpecs c wm sg) i)).toNat =
      (accPtr ACC_MEM_LO (txAccSpecs c wm sg) i).toNat + 88 :=
    u64_add_toNat_noWrap (by omega)
  omega

private theorem withdraw_spl_slots_post
    (S : StrictInput.Prefix 10 c wm sg ix pid)
    (en : (wLoc).Enabled (fun _ _ => False) ⟨pid, wm, sg⟩ c.acctOrEmpty)
    (posPay : 0 < pay)
    (ledger : CoreLedger (bundle10 S) stack linked pay)
    {sp : UInt64} {v u t post cs tCal : SvmState}
    (ctx : StagedCtx (reg := reg) (d := d) (fb := fb) (linked := linked)
      (caller := caller) (stack := stack) S sp v)
    (hPostMem : post.mem = t.mem)
    (hSpec : CpiForwardSpec v u t
      (withdrawLayout v.stackSp (S.slots.slotPtr 3) (S.slots.slotPtr 4) (S.slots.slotPtr 0)
        (S.slots.slotPtr 5) (S.slots.slotPtr 6) (S.slots.slotPtr 7) (S.slots.slotPtr 8)).call
      (S.slots.slotPtr 9) ⟨v.stackSp - 736 + 544, 9⟩
      (withdrawEntries (S.slots.slotPtr 3) (S.slots.slotPtr 4) (S.slots.slotPtr 0)
        (S.slots.slotPtr 5) (S.slots.slotPtr 6) (S.slots.slotPtr 7) (S.slots.slotPtr 8))
      (withdrawCallViews S) 736)
    {cpiH : (UInt64 → UInt8) → CpiInvocation → UInt64 × (UInt64 → UInt8)}
    {retH : (UInt64 → UInt8) → CpiInvocation → Option (List UInt8 × List UInt8)}
    (hRun : marshalCpiCalleeStateWith core u.mem
      ((withdrawLayout v.stackSp (S.slots.slotPtr 3) (S.slots.slotPtr 4) (S.slots.slotPtr 0)
        (S.slots.slotPtr 5) (S.slots.slotPtr 6) (S.slots.slotPtr 7) (S.slots.slotPtr 8)).call.inv u)
      cpiH linked retH = some cs)
    (hPropEq : proposal
      (withdrawLayout v.stackSp (S.slots.slotPtr 3) (S.slots.slotPtr 4) (S.slots.slotPtr 0)
        (S.slots.slotPtr 5) (S.slots.slotPtr 6) (S.slots.slotPtr 7) (S.slots.slotPtr 8)).call u =
      commitCpiCalleeWritable u.mem
        ((withdrawLayout v.stackSp (S.slots.slotPtr 3) (S.slots.slotPtr 4) (S.slots.slotPtr 0)
          (S.slots.slotPtr 5) (S.slots.slotPtr 6) (S.slots.slotPtr 7) (S.slots.slotPtr 8)).call.inv u) tCal)
    (hCom : cpiModeOf u
      ((withdrawLayout v.stackSp (S.slots.slotPtr 3) (S.slots.slotPtr 4) (S.slots.slotPtr 0)
        (S.slots.slotPtr 5) (S.slots.slotPtr 6) (S.slots.slotPtr 7) (S.slots.slotPtr 8)).call.inv u) =
      .committed)
    (hChecks : PromiseCoreDebitFwd.Checks cs
      (cpiCalleeAccSpecs u.mem
        ((withdrawLayout v.stackSp (S.slots.slotPtr 3) (S.slots.slotPtr 4) (S.slots.slotPtr 0)
          (S.slots.slotPtr 5) (S.slots.slotPtr 6) (S.slots.slotPtr 7) (S.slots.slotPtr 8)).call.inv u))
      (PromiseCoreDebitFwd.bucket (poolOf c pool).kind))
    (hDataFrame : MemStackOr cs tCal (DataByte ACC_MEM_LO
      (cpiCalleeAccSpecs u.mem
        ((withdrawLayout v.stackSp (S.slots.slotPtr 3) (S.slots.slotPtr 4) (S.slots.slotPtr 0)
          (S.slots.slotPtr 5) (S.slots.slotPtr 6) (S.slots.slotPtr 7) (S.slots.slotPtr 8)).call.inv u))))
    (hSplFrame : MemStackOr
      (PromiseCoreDebitFwd.debitStaged cs
        (cpiCalleeAccSpecs u.mem
          ((withdrawLayout v.stackSp (S.slots.slotPtr 3) (S.slots.slotPtr 4) (S.slots.slotPtr 0)
            (S.slots.slotPtr 5) (S.slots.slotPtr 6) (S.slots.slotPtr 7) (S.slots.slotPtr 8)).call.inv u))
        (PromiseCoreDebitFwd.bucket (poolOf c pool).kind))
      tCal
      (ConstructiveAuto.transferBalanceWrites
        (accPtr ACC_MEM_LO
          (cpiCalleeAccSpecs u.mem
            ((withdrawLayout v.stackSp (S.slots.slotPtr 3) (S.slots.slotPtr 4) (S.slots.slotPtr 0)
              (S.slots.slotPtr 5) (S.slots.slotPtr 6) (S.slots.slotPtr 7) (S.slots.slotPtr 8)).call.inv u)) 5)
        (accPtr ACC_MEM_LO
          (cpiCalleeAccSpecs u.mem
            ((withdrawLayout v.stackSp (S.slots.slotPtr 3) (S.slots.slotPtr 4) (S.slots.slotPtr 0)
              (S.slots.slotPtr 5) (S.slots.slotPtr 6) (S.slots.slotPtr 7) (S.slots.slotPtr 8)).call.inv u)) 3)))
    (hDebitV : splBalance tCal
        (accPtr ACC_MEM_LO
          (cpiCalleeAccSpecs u.mem
            ((withdrawLayout v.stackSp (S.slots.slotPtr 3) (S.slots.slotPtr 4) (S.slots.slotPtr 0)
              (S.slots.slotPtr 5) (S.slots.slotPtr 6) (S.slots.slotPtr 7) (S.slots.slotPtr 8)).call.inv u)) 5) =
      splBalance
        (PromiseCoreDebitFwd.debitStaged cs
          (cpiCalleeAccSpecs u.mem
            ((withdrawLayout v.stackSp (S.slots.slotPtr 3) (S.slots.slotPtr 4) (S.slots.slotPtr 0)
              (S.slots.slotPtr 5) (S.slots.slotPtr 6) (S.slots.slotPtr 7) (S.slots.slotPtr 8)).call.inv u))
          (PromiseCoreDebitFwd.bucket (poolOf c pool).kind))
        (accPtr ACC_MEM_LO
          (cpiCalleeAccSpecs u.mem
            ((withdrawLayout v.stackSp (S.slots.slotPtr 3) (S.slots.slotPtr 4) (S.slots.slotPtr 0)
              (S.slots.slotPtr 5) (S.slots.slotPtr 6) (S.slots.slotPtr 7) (S.slots.slotPtr 8)).call.inv u)) 5) -
      cs.readU64
        (afterAccsPtr ACC_MEM_LO
          (cpiCalleeAccSpecs u.mem
            ((withdrawLayout v.stackSp (S.slots.slotPtr 3) (S.slots.slotPtr 4) (S.slots.slotPtr 0)
              (S.slots.slotPtr 5) (S.slots.slotPtr 6) (S.slots.slotPtr 7) (S.slots.slotPtr 8)).call.inv u)) + 8 + 1))
    (hCreditD : splBalance tCal
        (accPtr ACC_MEM_LO
          (cpiCalleeAccSpecs u.mem
            ((withdrawLayout v.stackSp (S.slots.slotPtr 3) (S.slots.slotPtr 4) (S.slots.slotPtr 0)
              (S.slots.slotPtr 5) (S.slots.slotPtr 6) (S.slots.slotPtr 7) (S.slots.slotPtr 8)).call.inv u)) 3) =
      splBalance
        (PromiseCoreDebitFwd.debitStaged cs
          (cpiCalleeAccSpecs u.mem
            ((withdrawLayout v.stackSp (S.slots.slotPtr 3) (S.slots.slotPtr 4) (S.slots.slotPtr 0)
              (S.slots.slotPtr 5) (S.slots.slotPtr 6) (S.slots.slotPtr 7) (S.slots.slotPtr 8)).call.inv u))
          (PromiseCoreDebitFwd.bucket (poolOf c pool).kind))
        (accPtr ACC_MEM_LO
          (cpiCalleeAccSpecs u.mem
            ((withdrawLayout v.stackSp (S.slots.slotPtr 3) (S.slots.slotPtr 4) (S.slots.slotPtr 0)
              (S.slots.slotPtr 5) (S.slots.slotPtr 6) (S.slots.slotPtr 7) (S.slots.slotPtr 8)).call.inv u)) 3) +
      cs.readU64
        (afterAccsPtr ACC_MEM_LO
          (cpiCalleeAccSpecs u.mem
            ((withdrawLayout v.stackSp (S.slots.slotPtr 3) (S.slots.slotPtr 4) (S.slots.slotPtr 0)
              (S.slots.slotPtr 5) (S.slots.slotPtr 6) (S.slots.slotPtr 7) (S.slots.slotPtr 8)).call.inv u)) + 8 + 1))
    (hAmtCs : cs.readU64
        (afterAccsPtr ACC_MEM_LO
          (cpiCalleeAccSpecs u.mem
            ((withdrawLayout v.stackSp (S.slots.slotPtr 3) (S.slots.slotPtr 4) (S.slots.slotPtr 0)
              (S.slots.slotPtr 5) (S.slots.slotPtr 6) (S.slots.slotPtr 7) (S.slots.slotPtr 8)).call.inv u)) + 8 + 1) =
      pay) :
    readChainAcctFromSlot post vault (S.slots.slotPtr 7) (c.acctOrEmpty vault).executable =
      { (wPreSpl).apply c.acctOrEmpty vault with
        data := patch ((wPreSpl).apply c.acctOrEmpty vault).data 64
          (u64ToLeBytes ((c.acctOrEmpty vault).splAmount - pay)) } ∧
    readChainAcctFromSlot post dest (S.slots.slotPtr 5) (c.acctOrEmpty dest).executable =
      { (wPreSpl).apply c.acctOrEmpty dest with
        data := patch ((wPreSpl).apply c.acctOrEmpty dest).data 64
          (u64ToLeBytes ((c.acctOrEmpty dest).splAmount + pay)) } := by
  let L := withdrawLayout v.stackSp (S.slots.slotPtr 3) (S.slots.slotPtr 4) (S.slots.slotPtr 0)
    (S.slots.slotPtr 5) (S.slots.slotPtr 6) (S.slots.slotPtr 7) (S.slots.slotPtr 8)
  let cSpecs := cpiCalleeAccSpecs u.mem (L.call.inv u)
  let bkt := PromiseCoreDebitFwd.bucket (poolOf c pool).kind
  obtain ⟨_, _, wDest, wVault, _⟩ := ((withdraw_enabled S).mp en).posPayoutGates posPay
  obtain ⟨res, nd⟩ := CpiSlotEffect.ordered hSpec.wire ctx.vRoom.2 ctx.callHdrs rfl ctx.distinct
  have hImgDex := withdraw_core_image S ctx hSpec.wire hSpec.ok.privileges hRun 0 (by decide) (by decide) ledger.dexSize
  have hImgMkt := withdraw_core_image S ctx hSpec.wire hSpec.ok.privileges hRun 1 (by decide) (by decide) ledger.mktSize
  have hImgDst := withdraw_core_image S ctx hSpec.wire hSpec.ok.privileges hRun 3 (by decide) (by decide)
    (len := 165) ledger.transfer.dstSize
  have hImgV := withdraw_core_image S ctx hSpec.wire hSpec.ok.privileges hRun 5 (by decide) (by decide)
    (len := 165) ledger.transfer.srcSize
  have hCsDexLen : cs.readU64 (accPtr ACC_MEM_LO cSpecs 0 + ABI.accDataLenOffset) = Dex.size :=
    hImgDex.length ledger.dexSize
  have hCsMktLen : cs.readU64 (accPtr ACC_MEM_LO cSpecs 1 + ABI.accDataLenOffset) = Market.size :=
    hImgMkt.length ledger.mktSize
  have hCsVLen : cs.readU64 (accPtr ACC_MEM_LO cSpecs 5 + ABI.accDataLenOffset) = 165 :=
    hImgV.length ledger.transfer.srcSize
  have hCsDLen : cs.readU64 (accPtr ACC_MEM_LO cSpecs 3 + ABI.accDataLenOffset) = 165 :=
    hImgDst.length ledger.transfer.dstSize
  have hCalLayout : CalleeEntry cs cSpecs 9 := by
    have l := CalleeEntry.of_marshal hRun res nd
    rw [hSpec.wire.dataLen] at l
    exact l
  have hVlen7 : cSpecs.length = 7 := by
    rw [cpiCalleeAccSpecs_length res]
    rfl
  have hSzD165 : ((bundle10 S).acct (withdrawRoute 3).1).data.size = (165 : UInt64).toNat := ledger.transfer.dstSize
  have hSzV165 : ((bundle10 S).acct (withdrawRoute 5).1).data.size = (165 : UInt64).toNat := ledger.transfer.srcSize
  have rCalDst := hImgDst.recordRegion hCalLayout (hVlen7.symm ▸ (by decide : 3 < 7)) hSzD165
  have rCalV := hImgV.recordRegion hCalLayout (hVlen7.symm ▸ (by decide : 5 < 7)) hSzV165
  have hD := distinct10_of_prefix S
  have hPreSplV : (wPreSpl).apply c.acctOrEmpty vault = c.acctOrEmpty vault := by
    simp only [preSplWithdrawContract, Contract.apply, words_apply_other dex vault _ _ hD.vd,
      words_apply_other mkt vault _ _ hD.vm, localModel_apply_other en hD.v0 hD.v1]
  have hPreSplDst : (wPreSpl).apply c.acctOrEmpty dest = c.acctOrEmpty dest := by
    simp only [preSplWithdrawContract, Contract.apply, words_apply_other dex dest _ _ hD.dstd,
      words_apply_other mkt dest _ _ hD.dstm, localModel_apply_other en hD.dst0 hD.dst1]
  have hOff64 : SPL_TOKEN_AMOUNT_OFF.toNat = 64 := rfl
  have h165 : (165 : UInt64).toNat = 165 := rfl
  have hVaultPost : readChainAcctFromSlot post vault (S.slots.slotPtr 7) (c.acctOrEmpty vault).executable =
      { (wPreSpl).apply c.acctOrEmpty vault with
        data := patch ((wPreSpl).apply c.acctOrEmpty vault).data 64
          (u64ToLeBytes ((c.acctOrEmpty vault).splAmount - pay)) } := by
    obtain ⟨hLam0, hLen0, hOwn0, hDat0⟩ := withdraw_slot_committed S ctx hPostMem hSpec hRun hPropEq hCom
      hChecks.valid hDataFrame 5 (hChecks.nd 5 (by decide)) rfl wVault (len := 165) ledger.transfer.srcSize
      (by decide) (by decide) (by decide)
    have hLam : post.readU64 (S.slots.slotPtr 7 + ABI.accLamportsOffset) = (c.acctOrEmpty vault).lamports := hLam0
    have hLen : post.readU64 (S.slots.slotPtr 7 + ABI.accDataLenOffset) = 165 := hLen0
    have hOwn : readPubkey post (ownerPtr (S.slots.slotPtr 7)) = (c.acctOrEmpty vault).owner := hOwn0
    have hDat : ∀ off < 165,
        post.mem (dataPtr (S.slots.slotPtr 7) + UInt64.ofNat off) =
          tCal.mem (dataPtr (accPtr ACC_MEM_LO cSpecs 5) + UInt64.ofNat off) := hDat0
    have hNW7 : (dataPtr (S.slots.slotPtr 7)).toNat + (c.acctOrEmpty vault).data.size ≤ 2 ^ 64 :=
      slot_dataPtr_noWrap S 7 (by decide)
    have hWordBal : post.readU64 (dataPtr (S.slots.slotPtr 7) + 64) = (c.acctOrEmpty vault).splAmount - pay := by
      have h1 : post.readU64 (dataPtr (S.slots.slotPtr 7) + 64) = splBalance tCal (accPtr ACC_MEM_LO cSpecs 5) := by
        rw [← memReadU64_eq_readU64, splBalance, ← memReadU64_eq_readU64]
        refine CpiCommitted.word_eq fun r hr => ?_
        rw [dataPtr_add_ofNat_eq hr (by decide), dataPtr_add_ofNat_eq hr (by decide)]
        exact hDat (64 + r) (by omega)
      have hStgBal : splBalance (PromiseCoreDebitFwd.debitStaged cs cSpecs bkt) (accPtr ACC_MEM_LO cSpecs 5) =
          cs.readU64 (dataPtr (accPtr ACC_MEM_LO cSpecs 5) + 64) := by
        rw [splBalance, ← memReadU64_eq_readU64, ← memReadU64_eq_readU64]
        refine CpiCommitted.word_eq fun r hr => ?_
        rw [dataPtr_add_ofNat_eq hr (by decide)]
        exact debitStaged_mem_other hChecks.valid hChecks.len hChecks.nd hCsDexLen hCsMktLen
          (by decide) (by decide) (by decide) hCsVLen (by omega)
      rw [h1, hDebitV, hStgBal, hAmtCs]
      exact congrArg (· - pay)
        (rb_u64_of_mem (hImgV.data hSzV165) rCalV.span (off := 64) (by decide)).symm
    have hDataEq : readByteArray post (dataPtr (S.slots.slotPtr 7)) 165 =
        patch (c.acctOrEmpty vault).data 64 (u64ToLeBytes ((c.acctOrEmpty vault).splAmount - pay)) := by
      have hSzV : (c.acctOrEmpty vault).data.size = 165 := ledger.transfer.srcSize
      rw [← hSzV]
      refine readByteArray_patch_one hNW7 hWordBal fun off hoff hOut => ?_
      rw [hSzV] at hoff
      rw [hDat off hoff,
        transferBalanceWrites_disj_self hChecks.valid hChecks.len hChecks.nd hCsVLen hCsDLen
          hSplFrame (Or.inl rfl) hoff hOut,
        debitStaged_mem_other hChecks.valid hChecks.len hChecks.nd hCsDexLen hCsMktLen
          (by decide) (by decide) (by decide) hCsVLen hoff]
      exact (hImgV.data hSzV165 off hoff).symm
    rw [hPreSplV]
    simp only [readChainAcctFromSlot, hLam, hLen, hOwn, h165, hDataEq]
    cases hEq : c.acctOrEmpty vault
    · simp only [ChainAcct.mk.injEq, and_true]
      have hK := acctOrEmpty_key c vault
      rw [hEq] at hK
      exact hK.symm
  have hDestPost : readChainAcctFromSlot post dest (S.slots.slotPtr 5) (c.acctOrEmpty dest).executable =
      { (wPreSpl).apply c.acctOrEmpty dest with
        data := patch ((wPreSpl).apply c.acctOrEmpty dest).data 64
          (u64ToLeBytes ((c.acctOrEmpty dest).splAmount + pay)) } := by
    obtain ⟨hLam0, hLen0, hOwn0, hDat0⟩ := withdraw_slot_committed S ctx hPostMem hSpec hRun hPropEq hCom
      hChecks.valid hDataFrame 3 (hChecks.nd 3 (by decide)) rfl wDest (len := 165) ledger.transfer.dstSize
      (by decide) (by decide) (by decide)
    have hLam : post.readU64 (S.slots.slotPtr 5 + ABI.accLamportsOffset) = (c.acctOrEmpty dest).lamports := hLam0
    have hLen : post.readU64 (S.slots.slotPtr 5 + ABI.accDataLenOffset) = 165 := hLen0
    have hOwn : readPubkey post (ownerPtr (S.slots.slotPtr 5)) = (c.acctOrEmpty dest).owner := hOwn0
    have hDat : ∀ off < 165,
        post.mem (dataPtr (S.slots.slotPtr 5) + UInt64.ofNat off) =
          tCal.mem (dataPtr (accPtr ACC_MEM_LO cSpecs 3) + UInt64.ofNat off) := hDat0
    have hNW5 : (dataPtr (S.slots.slotPtr 5)).toNat + (c.acctOrEmpty dest).data.size ≤ 2 ^ 64 :=
      slot_dataPtr_noWrap S 5 (by decide)
    have hWordBal : post.readU64 (dataPtr (S.slots.slotPtr 5) + 64) = (c.acctOrEmpty dest).splAmount + pay := by
      have h1 : post.readU64 (dataPtr (S.slots.slotPtr 5) + 64) = splBalance tCal (accPtr ACC_MEM_LO cSpecs 3) := by
        rw [← memReadU64_eq_readU64, splBalance, ← memReadU64_eq_readU64]
        refine CpiCommitted.word_eq fun r hr => ?_
        rw [dataPtr_add_ofNat_eq hr (by decide), dataPtr_add_ofNat_eq hr (by decide)]
        exact hDat (64 + r) (by omega)
      have hStgBal : splBalance (PromiseCoreDebitFwd.debitStaged cs cSpecs bkt) (accPtr ACC_MEM_LO cSpecs 3) =
          cs.readU64 (dataPtr (accPtr ACC_MEM_LO cSpecs 3) + 64) := by
        rw [splBalance, ← memReadU64_eq_readU64, ← memReadU64_eq_readU64]
        refine CpiCommitted.word_eq fun r hr => ?_
        rw [dataPtr_add_ofNat_eq hr (by decide)]
        exact debitStaged_mem_other hChecks.valid hChecks.len hChecks.nd hCsDexLen hCsMktLen
          (by decide) (by decide) (by decide) hCsDLen (by omega)
      rw [h1, hCreditD, hStgBal, hAmtCs]
      exact congrArg (· + pay)
        (rb_u64_of_mem (hImgDst.data hSzD165) rCalDst.span (off := 64) (by decide)).symm
    have hDataEq : readByteArray post (dataPtr (S.slots.slotPtr 5)) 165 =
        patch (c.acctOrEmpty dest).data 64 (u64ToLeBytes ((c.acctOrEmpty dest).splAmount + pay)) := by
      have hSzD : (c.acctOrEmpty dest).data.size = 165 := ledger.transfer.dstSize
      rw [← hSzD]
      refine readByteArray_patch_one hNW5 hWordBal fun off hoff hOut => ?_
      rw [hSzD] at hoff
      rw [hDat off hoff,
        transferBalanceWrites_disj_self hChecks.valid hChecks.len hChecks.nd hCsVLen hCsDLen
          hSplFrame (Or.inr rfl) hoff hOut,
        debitStaged_mem_other hChecks.valid hChecks.len hChecks.nd hCsDexLen hCsMktLen
          (by decide) (by decide) (by decide) hCsDLen hoff]
      exact (hImgDst.data hSzD165 off hoff).symm
    rw [hPreSplDst]
    simp only [readChainAcctFromSlot, hLam, hLen, hOwn, h165, hDataEq]
    cases hEq : c.acctOrEmpty dest
    · simp only [ChainAcct.mk.injEq, and_true]
      have hK := acctOrEmpty_key c dest
      rw [hEq] at hK
      exact hK.symm
  exact ⟨hVaultPost, hDestPost⟩

private theorem withdraw_writable_slots_post
    (S : StrictInput.Prefix 10 c wm sg ix pid)
    (en : (wLoc).Enabled (fun _ _ => False) ⟨pid, wm, sg⟩ c.acctOrEmpty)
    (posPay : 0 < pay)
    (ledger : CoreLedger (bundle10 S) stack linked pay)
    (cfg : Registered core reg fb caller stack)
    (member : pubkeyToBytes core ∈ linked)
    {sp : UInt64} {v u t post : SvmState}
    (ctx : StagedCtx (reg := reg) (d := d) (fb := fb) (linked := linked)
      (caller := caller) (stack := stack) S sp v)
    (hPostMem : post.mem = t.mem)
    (hSpec : CpiForwardSpec v u t
      (withdrawLayout v.stackSp (S.slots.slotPtr 3) (S.slots.slotPtr 4) (S.slots.slotPtr 0)
        (S.slots.slotPtr 5) (S.slots.slotPtr 6) (S.slots.slotPtr 7) (S.slots.slotPtr 8)).call
      (S.slots.slotPtr 9) ⟨v.stackSp - 736 + 544, 9⟩
      (withdrawEntries (S.slots.slotPtr 3) (S.slots.slotPtr 4) (S.slots.slotPtr 0)
        (S.slots.slotPtr 5) (S.slots.slotPtr 6) (S.slots.slotPtr 7) (S.slots.slotPtr 8))
      (withdrawCallViews S) 736)
    (hBytes : memReadBytes u.mem
      ((withdrawLayout v.stackSp (S.slots.slotPtr 3) (S.slots.slotPtr 4) (S.slots.slotPtr 0)
        (S.slots.slotPtr 5) (S.slots.slotPtr 6) (S.slots.slotPtr 7) (S.slots.slotPtr 8)).call.inv u).dataPtr 9 =
      [poolWithdrawOp (poolOf c pool).kind] ++ u64ToLeBytes pay)
    (hULinked : u.linkedCalleeProgs = v.linkedCalleeProgs) :
    let L := withdrawLayout v.stackSp (S.slots.slotPtr 3) (S.slots.slotPtr 4) (S.slots.slotPtr 0)
      (S.slots.slotPtr 5) (S.slots.slotPtr 6) (S.slots.slotPtr 7) (S.slots.slotPtr 8)
    (∃ tCal, proposal L.call u = commitCpiCalleeWritable u.mem (L.call.inv u) tCal) ∧
    readChainAcctFromSlot post mkt (S.slots.slotPtr 4) (c.acctOrEmpty mkt).executable =
      (wPreSpl).apply c.acctOrEmpty mkt ∧
    readChainAcctFromSlot post dex (S.slots.slotPtr 3) (c.acctOrEmpty dex).executable =
      (wPreSpl).apply c.acctOrEmpty dex ∧
    readChainAcctFromSlot post vault (S.slots.slotPtr 7) (c.acctOrEmpty vault).executable =
      { (wPreSpl).apply c.acctOrEmpty vault with
        data := patch ((wPreSpl).apply c.acctOrEmpty vault).data 64
          (u64ToLeBytes ((c.acctOrEmpty vault).splAmount - pay)) } ∧
    readChainAcctFromSlot post dest (S.slots.slotPtr 5) (c.acctOrEmpty dest).executable =
      { (wPreSpl).apply c.acctOrEmpty dest with
        data := patch ((wPreSpl).apply c.acctOrEmpty dest).data 64
          (u64ToLeBytes ((c.acctOrEmpty dest).splAmount + pay)) } := by
  let b10 := bundle10 S
  let st := swapCpi runtime linked { S.slots.sPre with stackSp := sp }
  let L := withdrawLayout v.stackSp (S.slots.slotPtr 3) (S.slots.slotPtr 4) (S.slots.slotPtr 0)
    (S.slots.slotPtr 5) (S.slots.slotPtr 6) (S.slots.slotPtr 7) (S.slots.slotPtr 8)
  let inv := L.call.inv u
  let cSpecs := cpiCalleeAccSpecs u.mem inv
  let k := (poolOf c pool).kind
  let bkt := PromiseCoreDebitFwd.bucket k
  obtain ⟨wDex, wMkt, wDest, wVault, _⟩ := ((withdraw_enabled S).mp en).posPayoutGates posPay
  obtain ⟨res, nd⟩ := CpiSlotEffect.ordered hSpec.wire ctx.vRoom.2 ctx.callHdrs rfl ctx.distinct
  have hp := ctx.headers 9 (by decide)
  have hProgV := (HdrEq.of_avoids ctx.frameSV hp.1 hp.2).key
  have hPidKey : accKey st (S.slots.slotPtr 9) = core := (AccountImage.of_input b10 (st := st) rfl 9 rfl).1
  have hKeyInv : memReadPubkey u.mem inv.progKeyPtr = core :=
    ((hSpec.wire.programKey_inAccMem hp.1 ctx.vRoom.2).trans hProgV).trans hPidKey
  have hSizes := info_sizes hSpec.wire ctx.vRoom.2 ctx.callHdrs (by
    intro z hz
    obtain ⟨j, rfl⟩ := callIdx S z hz
    obtain ⟨hdr, clean⟩ := ctx.headers _ (withdrawRoute j).1.isLt
    rw [(HdrEq.of_avoids ctx.frameSV hdr clean).dataLen]
    have img := (AccountImage.of_input b10 (st := st) rfl (withdrawRoute j).1 rfl).2
    apply UInt64.le_iff_toNat_le.mpr
    rw [show S.slots.slotPtr (withdrawRoute j).1.val = b10.slotPtr (withdrawRoute j).1.val from rfl, img.size]
    match j with
    | ⟨0, _⟩ => exact ledger.dexSize.symm ▸ by decide
    | ⟨1, _⟩ => exact ledger.mktSize.symm ▸ by decide
    | ⟨2, _⟩ => exact ledger.poolMax
    | ⟨3, _⟩ => exact ledger.transfer.dstSize.symm ▸ by decide
    | ⟨4, _⟩ => exact ledger.transfer.mintSize.symm ▸ by decide
    | ⟨5, _⟩ => exact ledger.transfer.srcSize.symm ▸ by decide
    | ⟨6, _⟩ => exact ledger.tokenMax)
  have hBounds := marshal_bounds res nd (by simp [expectedCpiInfosList])
    (hSpec.wire.dataLen ▸ (by decide : (9 : UInt64) ≤ MAX_ACCOUNT_DATA_LEN))
    (fun i hi => (hSizes i (hSpec.wire.infos.symm ▸ hi)).2)
  have hChild : ∃ cs, marshalCpiCalleeStateWith core u.mem inv
      (fun m i => (nested reg (d + 1) fb (caller :: stack) linked core inv m i).1)
      linked (fun m i => (nested reg (d + 1) fb (caller :: stack) linked core inv m i).2) = some cs := by
    unfold marshalCpiCalleeStateWith
    rw [(cpiCalleeMarshalBoundsBool_eq_true_iff ..).mpr hBounds, ite_eq_left rfl]
    exact ⟨_, rfl⟩
  obtain ⟨cs, hRun⟩ := hChild
  have hAllocU : u.txDataAllocated ≤ MAX_TX_DATA_ALLOC := cpiStep_txAlloc_le hSpec.ok.run
  obtain ⟨hChecks, hPay⟩ := withdraw_core_inputs S en posPay ledger ctx hAllocU hSpec.wire hBytes hSpec.ok.privileges
    cs hRun
  have hPolicy := stack_policy d linked cfg.covered cfg.token cfg.system cfg.policy
  have hStackOk : isIndirectReentrancy inv (caller :: stack) core = false := by
    change ((caller :: stack).contains core && core != caller) = false
    simp only [Bool.and_eq_false_iff, bne_eq_false_iff_eq]
    by_cases eq : core = caller
    · exact .inr eq
    · have hNoRe : core ∉ stack := ledger.noReentry
      exact .inl (by simp [eq, hNoRe])
  obtain ⟨tCal, hRunOk, hDataFrame, hSplFrame, hDebitV, hCreditD⟩ :=
    PromiseCoreDebitFwd.linked_paid_exact res nd cfg.dispatch hKeyInv hStackOk hSpec.ok.privileges hRun
      hPolicy hSpec.wire.dataLen (amount_packet hBytes).1 hChecks hPay
  have hPropEq : proposal L.call u = commitCpiCalleeWritable u.mem inv tCal := by
    have h1 := hSpec.ok.success
    rw [hSpec.wire.handler, ctx.cfgSV.handler] at h1
    exact (Prod.mk.inj (h1.symm.trans hRunOk)).2
  have hCom : cpiModeOf u inv = .committed :=
    cpiModeOf_committed ((isProgInv_iff_readPubkey core u inv).mpr hKeyInv)
      (hULinked ▸ ctx.cfgSV.linked ▸ member)
  have hAmtCs : cs.readU64 (afterAccsPtr ACC_MEM_LO cSpecs + 8 + 1) = pay :=
    (amount_packet ((marshal_packet hRun (n := 9) (by
      rw [hSpec.wire.dataLen]
      exact (by decide : 9 ≤ (9 : UInt64).toNat))).trans hBytes)).2
  have hImgDex := withdraw_core_image S ctx hSpec.wire hSpec.ok.privileges hRun 0 (by decide) (by decide) ledger.dexSize
  have hImgMkt := withdraw_core_image S ctx hSpec.wire hSpec.ok.privileges hRun 1 (by decide) (by decide) ledger.mktSize
  have hImgDst := withdraw_core_image S ctx hSpec.wire hSpec.ok.privileges hRun 3 (by decide) (by decide)
    (len := 165) ledger.transfer.dstSize
  have hImgV := withdraw_core_image S ctx hSpec.wire hSpec.ok.privileges hRun 5 (by decide) (by decide)
    (len := 165) ledger.transfer.srcSize
  have hSlotCommitted (j : Fin 7) (hIdx : (expectedCpiMetasList L.entries)[j.val]? =
      some (expectedCpiMeta (S.slots.slotPtr (withdrawRoute j).1.val) 1 0))
      (hwMeta : metaIsWritable wm (b10.key (withdrawRoute j).1) = true)
      {len : UInt64} (hSz : (b10.acct (withdrawRoute j).1).data.size = len.toNat)
      (hLenMax : len ≤ MAX_ACCOUNT_DATA_LEN) (hNe0 : (withdrawRoute j).1.val ≠ 0)
      (hNe1 : (withdrawRoute j).1.val ≠ 1) :=
    withdraw_slot_committed S ctx hPostMem hSpec hRun hPropEq hCom hChecks.valid hDataFrame j
      (hChecks.nd j.val j.isLt) hIdx hwMeta hSz hLenMax hNe0 hNe1
  have hD := distinct10_of_prefix S
  have hMidDex : (wLoc).apply c.acctOrEmpty dex = c.acctOrEmpty dex := localModel_apply_other en hD.d0 hD.d1
  have hMidMkt : (wLoc).apply c.acctOrEmpty mkt = c.acctOrEmpty mkt := localModel_apply_other en hD.m0 hD.m1
  have hPreSplMkt : (wPreSpl).apply c.acctOrEmpty mkt =
      { c.acctOrEmpty mkt with
        data := patch (c.acctOrEmpty mkt).data bkt.cash.toNat
          (u64ToLeBytes (byteArrayReadU64 (c.acctOrEmpty mkt).data bkt.cash.toNat - pay)) } := by
    dsimp only [bkt, k]
    simp only [preSplWithdrawContract, Contract.apply, words_apply_other dex mkt _ _ hD.dm.symm,
      words_apply_one, hMidMkt]
  have hPreSplDex : (wPreSpl).apply c.acctOrEmpty dex =
      { c.acctOrEmpty dex with
        data := patch (patch (c.acctOrEmpty dex).data bkt.total.toNat
          (u64ToLeBytes (byteArrayReadU64 (c.acctOrEmpty dex).data bkt.total.toNat - pay)))
          Dex.vaultBalanceOff.toNat
          (u64ToLeBytes (byteArrayReadU64 (c.acctOrEmpty dex).data Dex.vaultBalanceOff.toNat - pay)) } := by
    dsimp only [bkt, k]
    simp only [preSplWithdrawContract, Contract.apply, words_apply_two,
      words_apply_other mkt dex _ _ hD.dm, hMidDex]
  have hCsDexLen : cs.readU64 (accPtr ACC_MEM_LO cSpecs 0 + ABI.accDataLenOffset) = Dex.size :=
    hImgDex.length ledger.dexSize
  have hCsMktLen : cs.readU64 (accPtr ACC_MEM_LO cSpecs 1 + ABI.accDataLenOffset) = Market.size :=
    hImgMkt.length ledger.mktSize
  have hCsVLen : cs.readU64 (accPtr ACC_MEM_LO cSpecs 5 + ABI.accDataLenOffset) = 165 :=
    hImgV.length ledger.transfer.srcSize
  have hCsDLen : cs.readU64 (accPtr ACC_MEM_LO cSpecs 3 + ABI.accDataLenOffset) = 165 :=
    hImgDst.length ledger.transfer.dstSize
  have hCalLayout : CalleeEntry cs cSpecs 9 := by
    have l := CalleeEntry.of_marshal hRun res nd
    rw [hSpec.wire.dataLen] at l
    exact l
  have hVlen7 : cSpecs.length = 7 := by
    rw [cpiCalleeAccSpecs_length res]
    rfl
  have rCalDex := hImgDex.recordRegion hCalLayout (hVlen7.symm ▸ (by decide : 0 < 7)) ledger.dexSize
  have rCalMkt := hImgMkt.recordRegion hCalLayout (hVlen7.symm ▸ (by decide : 1 < 7)) ledger.mktSize
  have hMktSzLt : Market.size.toNat < 2 ^ 64 := by decide
  have hDexSzLt : Dex.size.toNat < 2 ^ 64 := by decide
  have hMktPost : readChainAcctFromSlot post mkt (S.slots.slotPtr 4) (c.acctOrEmpty mkt).executable =
      (wPreSpl).apply c.acctOrEmpty mkt := by
    obtain ⟨hLam0, hLen0, hOwn0, hDat0⟩ := hSlotCommitted 1 rfl wMkt ledger.mktSize (by decide) (by decide) (by decide)
    have hLam : post.readU64 (S.slots.slotPtr 4 + ABI.accLamportsOffset) = (c.acctOrEmpty mkt).lamports := hLam0
    have hLen : post.readU64 (S.slots.slotPtr 4 + ABI.accDataLenOffset) = Market.size := hLen0
    have hOwn : readPubkey post (ownerPtr (S.slots.slotPtr 4)) = (c.acctOrEmpty mkt).owner := hOwn0
    have hDat : ∀ off < Market.size.toNat,
        post.mem (dataPtr (S.slots.slotPtr 4) + UInt64.ofNat off) =
          tCal.mem (dataPtr (accPtr ACC_MEM_LO cSpecs 1) + UInt64.ofNat off) := hDat0
    have hStg := debitStaged_mem_mkt (b := bkt) hChecks.valid hChecks.len hChecks.nd hCsDexLen hCsMktLen
    have hNW4 : (dataPtr (S.slots.slotPtr 4)).toNat + (c.acctOrEmpty mkt).data.size ≤ 2 ^ 64 :=
      slot_dataPtr_noWrap S 4 (by decide)
    have hWordCash : post.readU64 (dataPtr (S.slots.slotPtr 4) + bkt.cash) =
        byteArrayReadU64 (c.acctOrEmpty mkt).data bkt.cash.toNat - pay := by
      have h1 : post.readU64 (dataPtr (S.slots.slotPtr 4) + bkt.cash) =
          (PromiseCoreDebitFwd.debitStaged cs cSpecs bkt).readU64
            (dataPtr (accPtr ACC_MEM_LO cSpecs 1) + bkt.cash) := by
        rw [← memReadU64_eq_readU64, ← memReadU64_eq_readU64]
        refine CpiCommitted.word_eq fun r hr => ?_
        have hFit := bkt.cashFits
        rw [dataPtr_add_ofNat_eq hr (by omega), dataPtr_add_ofNat_eq hr (by omega),
          hDat (bkt.cash.toNat + r) (by omega)]
        exact transferBalanceWrites_disj_other hChecks.valid hChecks.len hChecks.nd hCsVLen hCsDLen
          hSplFrame (by decide) (by decide) (by decide) hCsMktLen (by omega)
      rw [h1, hStg.1, hAmtCs]
      congr 1
      exact (rb_u64_of_mem (hImgMkt.data ledger.mktSize) rCalMkt.span bkt.cashFits).symm
    have hDataEq : readByteArray post (dataPtr (S.slots.slotPtr 4)) Market.size.toNat =
        patch (c.acctOrEmpty mkt).data bkt.cash.toNat
          (u64ToLeBytes (byteArrayReadU64 (c.acctOrEmpty mkt).data bkt.cash.toNat - pay)) := by
      have hSzM : (c.acctOrEmpty mkt).data.size = Market.size.toNat := ledger.mktSize
      rw [← hSzM]
      refine readByteArray_patch_one hNW4 hWordCash fun off hoff hOut => ?_
      rw [hSzM] at hoff
      rw [hDat off hoff,
        transferBalanceWrites_disj_other hChecks.valid hChecks.len hChecks.nd hCsVLen hCsDLen
          hSplFrame (by decide) (by decide) (by decide) hCsMktLen hoff,
        hStg.2 off hoff hOut]
      exact (hImgMkt.data ledger.mktSize off hoff).symm
    rw [hPreSplMkt]
    simp only [readChainAcctFromSlot, hLam, hLen, hOwn, hDataEq]
    cases hEq : c.acctOrEmpty mkt
    · simp only [ChainAcct.mk.injEq, and_true]
      have hK := acctOrEmpty_key c mkt
      rw [hEq] at hK
      exact hK.symm
  have hDexPost : readChainAcctFromSlot post dex (S.slots.slotPtr 3) (c.acctOrEmpty dex).executable =
      (wPreSpl).apply c.acctOrEmpty dex := by
    obtain ⟨hLam0, hLen0, hOwn0, hDat0⟩ := hSlotCommitted 0 rfl wDex ledger.dexSize (by decide) (by decide) (by decide)
    have hLam : post.readU64 (S.slots.slotPtr 3 + ABI.accLamportsOffset) = (c.acctOrEmpty dex).lamports := hLam0
    have hLen : post.readU64 (S.slots.slotPtr 3 + ABI.accDataLenOffset) = Dex.size := hLen0
    have hOwn : readPubkey post (ownerPtr (S.slots.slotPtr 3)) = (c.acctOrEmpty dex).owner := hOwn0
    have hDat : ∀ off < Dex.size.toNat,
        post.mem (dataPtr (S.slots.slotPtr 3) + UInt64.ofNat off) =
          tCal.mem (dataPtr (accPtr ACC_MEM_LO cSpecs 0) + UInt64.ofNat off) := hDat0
    have hStg := debitStaged_mem_dex (b := bkt) hChecks.valid hChecks.len hChecks.nd hCsDexLen hCsMktLen
    have hNW3 : (dataPtr (S.slots.slotPtr 3)).toNat + (c.acctOrEmpty dex).data.size ≤ 2 ^ 64 :=
      slot_dataPtr_noWrap S 3 (by decide)
    have hWordDex (o : UInt64) (fit : o.toNat + 8 ≤ Dex.size.toNat) :
        post.readU64 (dataPtr (S.slots.slotPtr 3) + o) =
          (PromiseCoreDebitFwd.debitStaged cs cSpecs bkt).readU64 (dataPtr (accPtr ACC_MEM_LO cSpecs 0) + o) := by
      rw [← memReadU64_eq_readU64, ← memReadU64_eq_readU64]
      refine CpiCommitted.word_eq fun r hr => ?_
      rw [dataPtr_add_ofNat_eq hr (by omega), dataPtr_add_ofNat_eq hr (by omega),
        hDat (o.toNat + r) (by omega)]
      exact transferBalanceWrites_disj_other hChecks.valid hChecks.len hChecks.nd hCsVLen hCsDLen
        hSplFrame (by decide) (by decide) (by decide) hCsDexLen (by omega)
    have hW1 : post.readU64 (dataPtr (S.slots.slotPtr 3) + bkt.total) =
        byteArrayReadU64 (c.acctOrEmpty dex).data bkt.total.toNat - pay := by
      rw [hWordDex bkt.total bkt.totalFits, hStg.1, hAmtCs]
      congr 1
      exact (rb_u64_of_mem (hImgDex.data ledger.dexSize) rCalDex.span bkt.totalFits).symm
    have hW2 : post.readU64 (dataPtr (S.slots.slotPtr 3) + Dex.vaultBalanceOff) =
        byteArrayReadU64 (c.acctOrEmpty dex).data Dex.vaultBalanceOff.toNat - pay := by
      rw [hWordDex Dex.vaultBalanceOff (by decide), hStg.2.1, hAmtCs]
      congr 1
      exact (rb_u64_of_mem (hImgDex.data ledger.dexSize) rCalDex.span (off := Dex.vaultBalanceOff) (by decide)).symm
    have hDataEq : readByteArray post (dataPtr (S.slots.slotPtr 3)) Dex.size.toNat =
        patch (patch (c.acctOrEmpty dex).data bkt.total.toNat
          (u64ToLeBytes (byteArrayReadU64 (c.acctOrEmpty dex).data bkt.total.toNat - pay)))
          Dex.vaultBalanceOff.toNat
          (u64ToLeBytes (byteArrayReadU64 (c.acctOrEmpty dex).data Dex.vaultBalanceOff.toNat - pay)) := by
      have hSzD : (c.acctOrEmpty dex).data.size = Dex.size.toNat := ledger.dexSize
      rw [← hSzD]
      refine readByteArray_patch_two hNW3 hW1 hW2 fun off hoff hOut1 hOut2 => ?_
      rw [hSzD] at hoff
      rw [hDat off hoff,
        transferBalanceWrites_disj_other hChecks.valid hChecks.len hChecks.nd hCsVLen hCsDLen
          hSplFrame (by decide) (by decide) (by decide) hCsDexLen hoff,
        hStg.2.2 off hoff hOut1 hOut2]
      exact (hImgDex.data ledger.dexSize off hoff).symm
    rw [hPreSplDex]
    simp only [readChainAcctFromSlot, hLam, hLen, hOwn, hDataEq]
    cases hEq : c.acctOrEmpty dex
    · simp only [ChainAcct.mk.injEq, and_true]
      have hK := acctOrEmpty_key c dex
      rw [hEq] at hK
      exact hK.symm
  obtain ⟨hVaultPost, hDestPost⟩ := withdraw_spl_slots_post S en posPay ledger ctx hPostMem hSpec hRun
    hPropEq hCom hChecks hDataFrame hSplFrame hDebitV hCreditD hAmtCs
  exact ⟨⟨tCal, hPropEq⟩, hMktPost, hDexPost, hVaultPost, hDestPost⟩

/-- Exact two-level CPI writeback proof for Op 2 (`Withdraw`), linking `PromiseCoreDebitFwd.linked_paid_exact`
    to `Query.CpiUpdate2.CpiWriteback.of_splTokenTransferV1` / `Contract.splTokenTransferV1_ok_iff_splTransfer`
    for both instant (`delay = 0`) and delayed (`delay > 0`) pools. -/
theorem withdraw_cpi_writeback
    (S : StrictInput.Prefix 10 c wm sg ix pid)
    (en : (wLoc).Enabled (fun _ _ => False) ⟨pid, wm, sg⟩ c.acctOrEmpty)
    (posPay : 0 < pay)
    (ledger : CoreLedger (bundle10 S) stack linked pay)
    (cfg : Registered core reg fb caller stack)
    (member : pubkeyToBytes core ∈ linked)
    {sp : UInt64} {mid v u t post : SvmState}
    (ctx : StagedCtx (reg := reg) (d := d) (fb := fb) (linked := linked)
      (caller := caller) (stack := stack) S sp v)
    (hMidEnc : Contract.Encodes c ⟨pid, wm, sg⟩ ((wLoc).apply c.acctOrEmpty) mid)
    (hVFrame : MemStackOr mid v (fun _ => False))
    (hPostMem : post.mem = t.mem)
    (hSpec : CpiForwardSpec v u t
      (withdrawLayout v.stackSp (S.slots.slotPtr 3) (S.slots.slotPtr 4) (S.slots.slotPtr 0)
        (S.slots.slotPtr 5) (S.slots.slotPtr 6) (S.slots.slotPtr 7) (S.slots.slotPtr 8)).call
      (S.slots.slotPtr 9) ⟨v.stackSp - 736 + 544, 9⟩
      (withdrawEntries (S.slots.slotPtr 3) (S.slots.slotPtr 4) (S.slots.slotPtr 0)
        (S.slots.slotPtr 5) (S.slots.slotPtr 6) (S.slots.slotPtr 7) (S.slots.slotPtr 8))
      (withdrawCallViews S) 736)
    (hBytes : memReadBytes u.mem
      ((withdrawLayout v.stackSp (S.slots.slotPtr 3) (S.slots.slotPtr 4) (S.slots.slotPtr 0)
        (S.slots.slotPtr 5) (S.slots.slotPtr 6) (S.slots.slotPtr 7) (S.slots.slotPtr 8)).call.inv u).dataPtr 9 =
      [poolWithdrawOp (poolOf c pool).kind] ++ u64ToLeBytes pay)
    (hULinked : u.linkedCalleeProgs = v.linkedCalleeProgs) :
    Query.CpiUpdate2.CpiWriteback c ⟨pid, wm, sg⟩ cScope wLoc
      (coreWithdrawBody (poolOf c pool).kind dex mkt mint vault dest ((wLoc).apply c.acctOrEmpty) pay) mid post := by
  let k := (poolOf c pool).kind
  obtain ⟨⟨tCal, hPropEq⟩, hMktPost, hDexPost, hVaultPost, hDestPost⟩ :=
    withdraw_writable_slots_post S en posPay ledger cfg member ctx hPostMem hSpec hBytes hULinked
  have hD := distinct10_of_prefix S
  have hMidV : (wLoc).apply c.acctOrEmpty vault = c.acctOrEmpty vault := localModel_apply_other en hD.v0 hD.v1
  have hMidDst : (wLoc).apply c.acctOrEmpty dest = c.acctOrEmpty dest := localModel_apply_other en hD.dst0 hD.dst1
  have hPreSplV : (wPreSpl).apply c.acctOrEmpty vault = c.acctOrEmpty vault := by
    simp only [preSplWithdrawContract, Contract.apply, words_apply_other dex vault _ _ hD.vd,
      words_apply_other mkt vault _ _ hD.vm, hMidV]
  have hPreSplDst : (wPreSpl).apply c.acctOrEmpty dest = c.acctOrEmpty dest := by
    simp only [preSplWithdrawContract, Contract.apply, words_apply_other dex dest _ _ hD.dstd,
      words_apply_other mkt dest _ _ hD.dstm, hMidDst]
  -- Link vault/dest writebacks through `CpiWriteback.of_splTokenTransferV1` / `splTokenTransferV1_ok_iff_splTransfer`.
  have hKeyV : ((wPreSpl).apply c.acctOrEmpty vault).key = vault := hPreSplV.symm ▸ acctOrEmpty_key c vault
  have hKeyDst : ((wPreSpl).apply c.acctOrEmpty dest).key = dest := hPreSplDst.symm ▸ acctOrEmpty_key c dest
  have hInitV : ((wPreSpl).apply c.acctOrEmpty vault).isInitSplTokenV1 :=
    hPreSplV.symm ▸ ⟨ledger.transfer.srcOwner, ledger.transfer.srcSize, ledger.transfer.srcInit⟩
  have hInitDst : ((wPreSpl).apply c.acctOrEmpty dest).isInitSplTokenV1 :=
    hPreSplDst.symm ▸ ⟨ledger.transfer.dstOwner, ledger.transfer.dstSize, ledger.transfer.dstInit⟩
  have hMintEq : ((wPreSpl).apply c.acctOrEmpty vault).splMint = ((wPreSpl).apply c.acctOrEmpty dest).splMint := by
    rw [hPreSplV, hPreSplDst]
    exact ledger.transfer.srcMint.trans ledger.transfer.dstMint.symm
  have hAuthV : vault = ((wPreSpl).apply c.acctOrEmpty vault).splOwner := by
    rw [hPreSplV]
    exact ledger.transfer.srcAuthority.symm
  have hVaultSz : (c.acctOrEmpty vault).data.size = 165 := ledger.transfer.srcSize
  have hDestSz : (c.acctOrEmpty dest).data.size = 165 := ledger.transfer.dstSize
  have hDeb : pay ≤ (c.acctOrEmpty vault).splAmount := UInt64.le_iff_toNat_le.mpr ledger.transfer.debit
  have hCred : (c.acctOrEmpty dest).splAmount.toNat + (pay).toNat < 2 ^ 64 := ledger.transfer.credit
  obtain ⟨s', d', hSplOk⟩ := (Contract.splTokenTransferV1_ok_iff_splTransfer hKeyV hKeyDst hD.vdst hInitV hInitDst
    hMintEq hAuthV).mpr ⟨by
      rw [hPreSplV]
      exact hDeb, by
      rw [hPreSplDst]
      exact hCred⟩
  obtain ⟨hS'Eq, hD'Eq, _, _⟩ := Contract.splTokenTransferV1_eq_splTransfer_of_ok hKeyV hKeyDst hD.vdst hInitV hInitDst
    hMintEq hAuthV hSplOk
  have hS'Amt : s'.amount = (c.acctOrEmpty vault).splAmount - pay := by
    rw [hS'Eq]
    have hAp := Contract.splTransfer_apply_src (db := (wPreSpl).apply c.acctOrEmpty) (amount := pay) hD.vdst
    rw [hAp, Contract.toSplTokenAccountV1_patch64 _ _ (by
      rw [hPreSplV, hVaultSz]
      decide)]
    simp only [hPreSplV]
  have hD'Amt : d'.amount = (c.acctOrEmpty dest).splAmount + pay := by
    rw [hD'Eq]
    have hAp := Contract.splTransfer_apply_dst (db := (wPreSpl).apply c.acctOrEmpty) (amount := pay) hD.vdst
    rw [hAp, Contract.toSplTokenAccountV1_patch64 _ _ (by
      rw [hPreSplDst, hDestSz]
      decide)]
    simp only [hPreSplDst]
  let midPre : SvmState := { post with
    mem := fun x =>
      if ((S.slots.slotPtr 7).toNat ≤ x.toNat ∧ x.toNat < (S.slots.slotPtr 7).toNat + 88 + 165) ∨
         ((S.slots.slotPtr 5).toNat ≤ x.toNat ∧ x.toNat < (S.slots.slotPtr 5).toNat + 88 + 165)
      then mid.mem x else post.mem x }
  have hMidPrePostOther (q : Nat) (hq : q < (wm).length)
      (wrQ : metaIsWritable wm ((wm)[q]'hq).key = true)
      (ndQ : ((txAccSpecs c wm sg)[q]'(txAccSpecs_length c wm sg ▸ hq)).isDup = false)
      (hq7 : q ≠ 7) (hq5 : q ≠ 5) :
      readChainAcctFromSlot midPre ((wm)[q]'hq).key (accPtr ACC_MEM_LO (txAccSpecs c wm sg) q)
          (c.acctOrEmpty ((wm)[q]'hq).key).executable =
        readChainAcctFromSlot post ((wm)[q]'hq).key (accPtr ACC_MEM_LO (txAccSpecs c wm sg) q)
          (c.acctOrEmpty ((wm)[q]'hq).key).executable := by
    have hSlotInfo := serializeTx_slot_info c wm sg ix pid S.bounds hq ndQ
    have hMidSz : (mid.readU64 (accPtr ACC_MEM_LO (txAccSpecs c wm sg) q + ABI.accDataLenOffset)).toNat =
        (c.acctOrEmpty ((wm)[q]'hq).key).data.size := by
      have hSz := congrArg (fun a : ChainAcct => a.data.size) (hMidEnc q hq wrQ ndQ)
      simp only [readChainAcctFromSlot, readByteArray_size] at hSz
      exact hSz.trans ((wLoc).metadata c.acctOrEmpty _).2.2.2
    have hPostSz : (post.readU64 (accPtr ACC_MEM_LO (txAccSpecs c wm sg) q + ABI.accDataLenOffset)).toNat =
        (c.acctOrEmpty ((wm)[q]'hq).key).data.size := by
      by_cases hq3 : q = 3
      · subst hq3
        have hSz := congrArg (fun a : ChainAcct => a.data.size) hDexPost
        simp only [readChainAcctFromSlot, readByteArray_size] at hSz
        exact hSz.trans ((wPreSpl).metadata c.acctOrEmpty dex).2.2.2
      · by_cases hq4 : q = 4
        · subst hq4
          have hSz := congrArg (fun a : ChainAcct => a.data.size) hMktPost
          simp only [readChainAcctFromSlot, readByteArray_size] at hSz
          exact hSz.trans ((wPreSpl).metadata c.acctOrEmpty mkt).2.2.2
        · have hUnch := (slot_unchanged_other S ctx hVFrame hPostMem hSpec hPropEq hMidEnc hq wrQ ndQ
            hq3 hq4 hq5 hq7).2
          have hSz := congrArg (fun a : ChainAcct => a.data.size) hUnch
          simp only [readChainAcctFromSlot, readByteArray_size] at hSz
          exact hSz.trans hMidSz
    have hDisj7 := serializeTx_nonDup_disj_slots c wm sg ix pid S.bounds hq
      (Nat.lt_of_lt_of_le (by decide : 7 < 10) wm_len_ge10) hq7 ndQ
      (of_decide_eq_true (S.full ⟨7, Nat.lt_of_lt_of_le (by decide : 7 < 10) wm_len_ge10⟩ (by decide : 7 < 10)))
    have hDisj5 := serializeTx_nonDup_disj_slots c wm sg ix pid S.bounds hq
      (Nat.lt_of_lt_of_le (by decide : 5 < 10) wm_len_ge10) hq5 ndQ
      (of_decide_eq_true (S.full ⟨5, Nat.lt_of_lt_of_le (by decide : 5 < 10) wm_len_ge10⟩ (by decide : 5 < 10)))
    refine readChainAcctFromSlot_eq_of_mem (by
      rw [hPostSz]
      have := hSlotInfo.2.1
      have : 0 ≤ ABI.maxPermittedDataIncrease.toNat := Nat.zero_le _
      omega) fun x hxLo hxHi => ?_
    rw [hPostSz] at hxHi
    have hNot7 : ¬ ((S.slots.slotPtr 7).toNat ≤ x.toNat ∧ x.toNat < (S.slots.slotPtr 7).toNat + 88 + 165) := by
      have : 0 ≤ ABI.maxPermittedDataIncrease.toNat := Nat.zero_le _
      dsimp only [TxSlotBundle.slotPtr, TxSlotBundle.specs]
      have hV7 : (c.acctOrEmpty ((wm)[7]'(Nat.lt_of_lt_of_le (by decide : 7 < 10) wm_len_ge10)).key).data.size = 165 :=
        hVaultSz
      rw [hV7] at hDisj7
      rcases hDisj7 with hL | hR
      · omega
      · omega
    have hNot5 : ¬ ((S.slots.slotPtr 5).toNat ≤ x.toNat ∧ x.toNat < (S.slots.slotPtr 5).toNat + 88 + 165) := by
      have : 0 ≤ ABI.maxPermittedDataIncrease.toNat := Nat.zero_le _
      dsimp only [TxSlotBundle.slotPtr, TxSlotBundle.specs]
      have hD5 : (c.acctOrEmpty ((wm)[5]'(Nat.lt_of_lt_of_le (by decide : 5 < 10) wm_len_ge10)).key).data.size = 165 :=
        hDestSz
      rw [hD5] at hDisj5
      rcases hDisj5 with hL | hR
      · omega
      · omega
    simp only [midPre, hNot7, hNot5, or_self, ↓reduceIte]
  have hMidPreEnc : Contract.Encodes c ⟨pid, wm, sg⟩ ((wPreSpl).apply c.acctOrEmpty) midPre := by
    intro q hq
    dsimp only at hq ⊢
    intro wrQ ndQ
    have hSlotInfo := serializeTx_slot_info c wm sg ix pid S.bounds hq ndQ
    have hMidSz : (mid.readU64 (accPtr ACC_MEM_LO (txAccSpecs c wm sg) q + ABI.accDataLenOffset)).toNat =
        (c.acctOrEmpty ((wm)[q]'hq).key).data.size := by
      have hSz := congrArg (fun a : ChainAcct => a.data.size) (hMidEnc q hq wrQ ndQ)
      simp only [readChainAcctFromSlot, readByteArray_size] at hSz
      exact hSz.trans ((wLoc).metadata c.acctOrEmpty _).2.2.2
    by_cases hq7 : q = 7
    · subst hq7
      have hEqMid : readChainAcctFromSlot midPre vault (S.slots.slotPtr 7) (c.acctOrEmpty vault).executable =
          readChainAcctFromSlot mid vault (S.slots.slotPtr 7) (c.acctOrEmpty vault).executable := by
        refine readChainAcctFromSlot_eq_of_mem (by
          dsimp only [TxSlotBundle.slotPtr, TxSlotBundle.specs]
          rw [hMidSz]
          have := hSlotInfo.2.1
          have : 0 ≤ ABI.maxPermittedDataIncrease.toNat := Nat.zero_le _
          omega) fun x hxLo hxHi => ?_
        dsimp only [TxSlotBundle.slotPtr, TxSlotBundle.specs] at hxLo hxHi
        rw [hMidSz, show (c.acctOrEmpty ((wm)[7]'hq).key).data.size = 165 from hVaultSz] at hxHi
        simp only [midPre, TxSlotBundle.slotPtr, TxSlotBundle.specs, hxLo, hxHi, and_self, true_or, ↓reduceIte]
      exact hEqMid.trans ((hMidEnc 7 hq wrQ ndQ).trans (hMidV.trans hPreSplV.symm))
    · by_cases hq5 : q = 5
      · subst hq5
        have hEqMid : readChainAcctFromSlot midPre dest (S.slots.slotPtr 5) (c.acctOrEmpty dest).executable =
            readChainAcctFromSlot mid dest (S.slots.slotPtr 5) (c.acctOrEmpty dest).executable := by
          refine readChainAcctFromSlot_eq_of_mem (by
            dsimp only [TxSlotBundle.slotPtr, TxSlotBundle.specs]
            rw [hMidSz]
            have := hSlotInfo.2.1
            have : 0 ≤ ABI.maxPermittedDataIncrease.toNat := Nat.zero_le _
            omega) fun x hxLo hxHi => ?_
          dsimp only [TxSlotBundle.slotPtr, TxSlotBundle.specs] at hxLo hxHi
          rw [hMidSz, show (c.acctOrEmpty ((wm)[5]'hq).key).data.size = 165 from hDestSz] at hxHi
          simp only [midPre, TxSlotBundle.slotPtr, TxSlotBundle.specs, hxLo, hxHi, and_self, or_true, ↓reduceIte]
        exact hEqMid.trans ((hMidEnc 5 hq wrQ ndQ).trans (hMidDst.trans hPreSplDst.symm))
      · rw [hMidPrePostOther q hq wrQ ndQ hq7 hq5]
        by_cases hq3 : q = 3
        · subst hq3
          exact hDexPost
        · by_cases hq4 : q = 4
          · subst hq4
            exact hMktPost
          · have hUnch := (slot_unchanged_other S ctx hVFrame hPostMem hSpec hPropEq hMidEnc hq wrQ ndQ
              hq3 hq4 hq5 hq7).2
            have hNeD := canonical_key_ne_of_index_ne S hq ndQ (by decide : 3 < 10) hq3
            have hNeM := canonical_key_ne_of_index_ne S hq ndQ (by decide : 4 < 10) hq4
            refine hUnch.trans ((hMidEnc q hq wrQ ndQ).trans ?_)
            simp only [preSplWithdrawContract, Contract.apply, words_apply_other dex _ _ _ hNeD,
              words_apply_other mkt _ _ _ hNeM]
  have hSplWb := Query.CpiUpdate2.CpiWriteback.of_splTokenTransferV1 (child := sScope) hMidPreEnc hKeyV hKeyDst hD.vdst
    hInitV hInitDst hMintEq hAuthV hSplOk (fun q hq wrQ ndQ => by
      dsimp only at hq wrQ ndQ ⊢
      by_cases hq7 : q = 7
      · subst hq7
        exact Or.inl ⟨rfl, hS'Amt.symm ▸ hVaultPost⟩
      · by_cases hq5 : q = 5
        · subst hq5
          exact Or.inr (Or.inl ⟨rfl, hD'Amt.symm ▸ hDestPost⟩)
        · have hNe7 := canonical_key_ne_of_index_ne S hq ndQ (by decide : 7 < 10) hq7
          have hNe5 := canonical_key_ne_of_index_ne S hq ndQ (by decide : 5 < 10) hq5
          exact Or.inr (Or.inr ⟨hNe7, hNe5, (hMidPrePostOther q hq wrQ ndQ hq7 hq5).symm⟩))
  have hBodyEq : ∀ key,
      (coreWithdrawBody k dex mkt mint vault dest ((wLoc).apply c.acctOrEmpty) pay).apply
        ((wLoc).apply c.acctOrEmpty) key =
      (Contract.splTransfer ((wPreSpl).apply c.acctOrEmpty) vault dest pay).apply
        ((wPreSpl).apply c.acctOrEmpty) key := by
    intro key
    have hSplEq : Contract.splTransfer ((wLoc).apply c.acctOrEmpty) vault dest pay =
        Contract.splTransfer ((wPreSpl).apply c.acctOrEmpty) vault dest pay := by
      simp only [Contract.splTransfer, hMidV, hMidDst, hPreSplV, hPreSplDst]
    simp only [coreWithdrawBody, preSplWithdrawContract, Contract.apply, hSplEq]
    rfl
  intro q hq
  dsimp only at hq ⊢
  intro wrQ ndQ
  by_cases hq3 : q = 3
  · subst hq3
    right
    change readChainAcctFromSlot post dex (S.slots.slotPtr 3) (c.acctOrEmpty dex).executable =
      (coreWithdrawBody k dex mkt mint vault dest ((wLoc).apply c.acctOrEmpty) pay).apply
        ((wLoc).apply c.acctOrEmpty) dex
    rw [hBodyEq, Contract.splTransfer_apply_other hD.vd.symm hD.dstd.symm]
    exact hDexPost
  · by_cases hq4 : q = 4
    · subst hq4
      right
      change readChainAcctFromSlot post mkt (S.slots.slotPtr 4) (c.acctOrEmpty mkt).executable =
        (coreWithdrawBody k dex mkt mint vault dest ((wLoc).apply c.acctOrEmpty) pay).apply
          ((wLoc).apply c.acctOrEmpty) mkt
      rw [hBodyEq, Contract.splTransfer_apply_other hD.vm.symm hD.dstm.symm]
      exact hMktPost
    · by_cases hq5 : q = 5
      · subst hq5
        right
        rcases hSplWb 5 hq wrQ ndQ with ⟨hRo, _⟩ | hEq
        · have hW5 : metaIsWritable (sScope).metas ((wm)[5]'hq).key = true := by
            simp [splWithdrawScope, metaIsWritable]
            exact Or.inr rfl
          rw [hW5] at hRo
          exact Bool.noConfusion hRo
        · exact hEq.trans (hBodyEq dest).symm
      · by_cases hq7 : q = 7
        · subst hq7
          right
          rcases hSplWb 7 hq wrQ ndQ with ⟨hRo, _⟩ | hEq
          · have hW7 : metaIsWritable (sScope).metas ((wm)[7]'hq).key = true := by
              simp [splWithdrawScope, metaIsWritable]
              exact Or.inl rfl
            rw [hW7] at hRo
            exact Bool.noConfusion hRo
          · exact hEq.trans (hBodyEq vault).symm
        · exact Or.inl (slot_unchanged_other S ctx hVFrame hPostMem hSpec hPropEq hMidEnc hq wrQ ndQ hq3 hq4 hq5 hq7)

/-- Full `Query.CpiUpdate2.verify_cpi` instantiation for positive-payout Op 2 (`Withdraw`),
    discharging both `after_req` and `after_ok` strictly from pre-state facts (`CoreLedger`,
    `Registered`, `pubkeyToBytes core ∈ linked`) with zero assumed post-state or `CoreRely` premises.
    Covers BOTH instant (`delay = 0`) and delayed (`delay > 0`) pools. -/
theorem withdraw_cpi_validates
    (S : StrictInput.Prefix 10 c wm sg ix pid)
    (tag : byteArrayRead ix 0 = 2)
    (posPay : 0 < pay)
    (ledger : CoreLedger (bundle10 S) stack linked pay)
    (cfg : Registered core reg fb caller stack)
    (member : pubkeyToBytes core ∈ linked)
    {sp : UInt64} (room : 889 ≤ sp.toNat ∧ sp.toNat ≤ STACK_MEM_HI.toNat) (align : sp.toNat % 8 = 0) :
    (wFull).Validates wPda ⟨pid, wm, sg⟩ c
      (InsuranceModule.dispatch ACC_MEM_LO (swapCpi runtime linked { S.slots.sPre with stackSp := sp })) := by
  let k := (poolOf c pool).kind
  let s0 := { S.slots.sPre with stackSp := sp }
  let st := swapCpi runtime linked s0
  have hFull : ∀ p : WithdrawPos, S.slots.nonDup (withdrawIndex w p) = true := fun p => by
    apply S.full
    cases p
    all_goals simp [withdrawIndex]
  by_cases en : (wLoc).Enabled (fun _ _ => False) ⟨pid, wm, sg⟩ c.acctOrEmpty
  · obtain ⟨wClk, hTime, hClkRoom, _, hClkCfg, hClkAlloc⟩ :=
      clock_on_linked (reg := reg) (d := d) (fb := fb) (linked := linked)
        (caller := caller) (stack := stack) S room align
    have hGrantsBody := grants_and_body_enabled S en posPay ledger
    refine (withdrawAction k).verify_cpi
      (prog := fun s => InsuranceModule.dispatch ACC_MEM_LO (swapCpi runtime linked s))
      (withdraw_layout k) (withdraw_bounded k) S.slots (withdrawIndex w)
      hFull sp c.slot hTime
      (withdraw_route (reg := reg) (d := d) (fb := fb) (linked := linked)
        (caller := caller) (stack := stack) S sp tag en)
      (fun _ _ _ _ _ _ _ => hGrantsBody)
      (fun rd plan fs₁ fs₂ hEv _ _ => by
        have hEq := ((withdraw_eval_ok_iff S (rd, plan, fs₁, fs₂)).mp hEv).2
        obtain ⟨rfl, rfl, rfl, rfl⟩ := Prod.mk.inj hEq
        obtain ⟨v, u, t, post, ctx, hVFrame, hAfter, hPostMem, hSpec, hBytes, hULinked⟩ :=
          withdraw_after_run S en posPay ledger cfg hClkRoom hTime.mem hClkCfg hClkAlloc
        have midEnc := ((withdrawAction k).run_to_mid (withdraw_layout k) (withdraw_bounded k) S.slots (withdrawIndex w)
          hFull sp c.slot hTime hEv).2
        exact ⟨post, hAfter, withdraw_cpi_writeback S en posPay ledger cfg member ctx midEnc hVFrame hPostMem hSpec
          hBytes hULinked⟩)
  · have hErr : ∃ e, (withdrawAction k).eval wargs c.slot = .error e := by
      cases hEv : (withdrawAction k).eval wargs c.slot with
      | error e => exact ⟨e, rfl⟩
      | ok r =>
        exact absurd ((Query.CpiUpdate2.localModel_enabled (withdrawAction k) (withdraw_layout k)
          (c := c) (ms := wm) (sg := sg) (ix := ix) (pid := pid) (withdrawIndex w) c.slot).mpr ⟨r, hEv⟩) en
    obtain ⟨e, hEv⟩ := hErr
    have hSpLo : 889 ≤ st.stackSp.toNat := room.1
    have hSpHi : st.stackSp.toNat ≤ STACK_MEM_HI.toNat := room.2
    have hClkSt := (fwd_clock_of InsuranceModule.getClockSlot) st ⟨by omega, hSpHi⟩ align
    have hv0 : ValidSerializedInput s0 ACC_MEM_LO S.slots.specs (UInt64.ofNat ix.size) :=
      Contract.stack_input sp S.slots.validInput
    have hv : ValidSerializedInput st ACC_MEM_LO S.slots.specs (UInt64.ofNat ix.size) :=
      LinkedCpiAuto.validSerializedInput_of_mem_eq (s0 := s0) rfl hv0
    have h10 : 10 ≤ S.slots.specs.length := by
      rw [TxSlotBundle.specs, txAccSpecs_length]
      exact wm_len_ge10
    have hCode : CheckedDispatch.OpcodeInput 2 ACC_MEM_LO st := by
      have hOp := StrictInput.opcode S.bounds tag (by decide : (2 : UInt8) ≠ 0) pid sp
      obtain ⟨n, a0, slice, pidPtr, hP, hL, hB⟩ := hOp
      have hInj := SvmStep.ok.inj (hv0.parseIxOnly_valid.symm.trans hP)
      exact ⟨n, a0, slice, pidPtr, hInj.1 ▸ hv.parseIxOnly_valid, hL, hB⟩
    have hDisp := TypedCertifiedInsuranceModule.dispatch_eq_of_opcode hCode
    have hPeek : peekPoolKind ACC_MEM_LO st = .ok k st :=
      peek_on_linked (reg := reg) (d := d) (fb := fb) (linked := linked) (caller := caller) (stack := stack) S sp
    obtain ⟨hParse, hNc⟩ := fwd_parse10_valid hv h10
    have hCnt : decide (UInt64.ofNat S.slots.specs.length ≥ 10) = true := decide_eq_true (UInt64.le_iff_toNat_le.mpr
      (((UInt64.toNat_ofNat' ..).trans (Nat.mod_eq_of_lt hv.lenLt64)).symm ▸ h10))
    have hNd (j : Nat) (hj : j < 10) :
        InsuranceModule.requireNonDup (accPtr ACC_MEM_LO S.slots.specs j) st = .ok () st :=
      hv.requireNonDup_at (Nat.lt_of_lt_of_le hj h10)
        (of_decide_eq_true (S.full ⟨j, Nat.lt_of_lt_of_le hj wm_len_ge10⟩ hj)) _
    have hRunSt : InsuranceModule.dispatch ACC_MEM_LO st =
        (withdrawAction k).run InsuranceModule.getClockSlot (Query.slotCursor S.slots (withdrawIndex w)) st := by
      refine hDisp.trans ?_
      change (peekPoolKind ACC_MEM_LO >>= fun k' => handleWithdrawK k' ACC_MEM_LO) st = _
      rw [bind_ok hPeek]
      unfold handleWithdrawK
      refine (bind_ok hParse).trans ?_
      refine (bind_ok (require_succeeds _ _ _ hCnt)).trans ?_
      iterate 9 refine (bind_ok (hNc _ (by decide))).trans ?_
      iterate 10 refine (bind_ok (hNd _ (by decide))).trans ?_
      apply congrArg (fun cur => (withdrawAction k).run InsuranceModule.getClockSlot cur st)
      congr 1
      funext i
      cases i
      all_goals rfl
    obtain ⟨t, hErrRun⟩ := (withdrawAction k).run_error (withdraw_bounded k) (x := wargs)
      (p := Query.slotCursor S.slots (withdrawIndex w)) S.slots.ixSlice_len_toNat
      (Query.decodeSlots (t := st) S.slots (withdrawIndex w) hFull (fun _ _ => rfl)) hClkSt.1.run hEv
    rw [hRunSt, hErrRun]
    exact .err fun hEn => en ((Query.CpiUpdate2.localModel_enabled (withdrawAction k) (withdraw_layout k)
      (c := c) (ms := wm) (sg := sg) (ix := ix) (pid := pid) (withdrawIndex w) c.slot).mpr
      ((Query.CpiUpdate2.localModel_enabled (withdrawAction k) (withdraw_layout k)
        (c := c) (ms := wm) (sg := sg) (ix := ix) (pid := pid) (withdrawIndex w) c.slot).mp hEn.1))

private theorem byteArrayReadU64_patch_disjoint {ba : ByteArray} {off p : Nat} {v : UInt64}
    (hFit : p + 8 ≤ ba.size) (hDisj : p + 8 ≤ off ∨ off + 8 ≤ p) :
    byteArrayReadU64 (patch ba off (u64ToLeBytes v)) p = byteArrayReadU64 ba p := by
  have hLen8 : (u64ToLeBytes v).length = 8 := rfl
  have hB : ∀ j < 8, byteArrayRead (patch ba off (u64ToLeBytes v)) (p + j) = byteArrayRead ba (p + j) := by
    intro j hj
    have hlt : p + j < ba.size := by omega
    rw [patch_byte hlt]
    rcases hDisj with hL | hR
    · rw [ite_eq_right (by omega)]
      simp [byteArrayRead, hlt]
    · rw [ite_eq_left (by omega), List.getElem?_eq_none (by omega), Option.getD_none]
      simp [byteArrayRead, hlt]
  unfold byteArrayReadU64 byteArrayReadU32
  have hB0 : byteArrayRead (patch ba off (u64ToLeBytes v)) p = byteArrayRead ba p := hB 0 (by decide)
  have hB1 : byteArrayRead (patch ba off (u64ToLeBytes v)) (p + 1) = byteArrayRead ba (p + 1) := hB 1 (by decide)
  have hB2 : byteArrayRead (patch ba off (u64ToLeBytes v)) (p + 2) = byteArrayRead ba (p + 2) := hB 2 (by decide)
  have hB3 : byteArrayRead (patch ba off (u64ToLeBytes v)) (p + 3) = byteArrayRead ba (p + 3) := hB 3 (by decide)
  have hB4 : byteArrayRead (patch ba off (u64ToLeBytes v)) (p + 4) = byteArrayRead ba (p + 4) := hB 4 (by decide)
  have hB5 : byteArrayRead (patch ba off (u64ToLeBytes v)) (p + 4 + 1) =
      byteArrayRead ba (p + 4 + 1) := hB 5 (by decide)
  have hB6 : byteArrayRead (patch ba off (u64ToLeBytes v)) (p + 4 + 2) =
      byteArrayRead ba (p + 4 + 2) := hB 6 (by decide)
  have hB7 : byteArrayRead (patch ba off (u64ToLeBytes v)) (p + 4 + 3) =
      byteArrayRead ba (p + 4 + 3) := hB 7 (by decide)
  rw [hB0, hB1, hB2, hB3, hB4, hB5, hB6, hB7]

private theorem words_lamports (k x : Pubkey) (ws : Contract.Words) (db : AccountDb) :
    ((Contract.words k ws).apply db x).lamports = (db x).lamports := by
  induction ws generalizing db with
  | nil => rfl
  | cons _ _ ih =>
    simp only [Contract.words, Contract.apply]
    rw [ih]
    split
    · rfl
    · rfl

private theorem commit_acctOrEmpty_live {a : Contract} {s : Scope} {c' : Chain} {k : Pubkey}
    (hAccts : c'.accts = a.commit s c) (hWr : metaIsWritable s.metas k = true)
    (hLam : (a.apply c.acctOrEmpty k).lamports = (c.acctOrEmpty k).lamports)
    (hLive : (c.acctOrEmpty k).lamports ≠ 0) :
    c'.acctOrEmpty k = a.apply c.acctOrEmpty k := by
  have hLive' : (a.apply c.acctOrEmpty k).lamports ≠ 0 := hLam.symm ▸ hLive
  simp only [Chain.acctOrEmpty, hAccts, Contract.commit, hWr, ↓reduceIte, beq_iff_eq, hLive']

private theorem splTransfer_lamports (db0 db1 : Pubkey → ChainAcct) (src dst key : Pubkey) (amt : UInt64) :
    ((Contract.splTransfer db0 src dst amt).apply db1 key).lamports = (db1 key).lamports := by
  simp only [Contract.splTransfer, Contract.apply]
  by_cases h1 : key = dst
  · subst h1
    by_cases h2 : key = src
    · subst h2
      simp only [↓reduceIte]
    · simp only [h2, ↓reduceIte]
  · simp only [h1, ↓reduceIte]
    by_cases h2 : key = src
    · subst h2
      simp only [↓reduceIte]
    · simp only [h2, ↓reduceIte]

private theorem local_burns_apply
    (S : StrictInput.Prefix 10 c wm sg ix pid)
    (en : (wLoc).Enabled (fun _ _ => False) ⟨pid, wm, sg⟩ c.acctOrEmpty) :
    (∀ x, ((wLoc).apply c.acctOrEmpty x).lamports = (c.acctOrEmpty x).lamports) ∧
    byteArrayReadU64 ((wLoc).apply c.acctOrEmpty pool).data InsPool.totalSharesOff.toNat =
      (poolOf c pool).totalShares - ixReq ix ∧
    (InsReceipt.readBytes ((wLoc).apply c.acctOrEmpty receipt).data).shares =
      (recOf c receipt).shares - ixReq ix := by
  let k := (poolOf c pool).kind
  have hEn := (withdraw_enabled S).mp en
  obtain ⟨r, hEv⟩ := (Query.CpiUpdate2.localModel_enabled (withdrawAction k) (withdraw_layout k)
    (c := c) (ms := wm) (sg := sg) (ix := ix) (pid := pid) (withdrawIndex w) c.slot).mp en
  rw [((withdraw_eval_ok_iff S r).mp hEv).2] at hEv
  have hPoolW : (withdrawPoolWrites (withdrawReadOf c pool receipt dex mkt dest vault token ix wm) c.slot
      (withdrawPlanOf c pool receipt dex mkt dest vault token ix wm)).words =
      [(InsPoolOff.totalShares, (poolOf c pool).totalShares - ixReq ix)] := rfl
  have hRecW : (withdrawReceiptWrites (withdrawReadOf c pool receipt dex mkt dest vault token ix wm) c.slot
      (withdrawPlanOf c pool receipt dex mkt dest vault token ix wm)).words =
      [(InsRecOff.shares, (withdrawPlanOf c pool receipt dex mkt dest vault token ix wm).newRecSh),
       (InsRecOff.minShares, (withdrawPlanOf c pool receipt dex mkt dest vault token ix wm).newMin),
       (InsRecOff.pendingWithdrawShares, (withdrawPlanOf c pool receipt dex mkt dest vault token ix wm).newPending),
       (InsRecOff.withdrawRequestSlot, (withdrawPlanOf c pool receipt dex mkt dest vault token ix wm).newReqSlot),
       (InsRecOff.withdrawUnlockSlot, (withdrawPlanOf c pool receipt dex mkt dest vault token ix wm).newUnlock),
       (InsRecOff.exitCapPayout, (withdrawPlanOf c pool receipt dex mkt dest vault token ix wm).newCap)] := rfl
  refine ⟨fun x => ?_, ?_, ?_⟩
  · unfold withdrawLocalContract Query.CpiUpdate2.localModel
    rw [hEv]
    simp only [Query.CpiUpdate2.localContract, Contract.apply, words_lamports]
  · unfold withdrawLocalContract Query.CpiUpdate2.localModel
    rw [hEv]
    simp only [Query.CpiUpdate2.localContract, Contract.apply,
      show (wargs).key (withdrawAction (poolOf c pool).kind).first = pool from rfl,
      show (wargs).key (withdrawAction (poolOf c pool).kind).second = receipt from rfl,
      words_apply_other receipt pool _ _ hEn.poolNeRec]
    rw [hPoolW, words_apply_one]
    have hRead := Contract.byteArrayReadU64_patch_u64 (ba := (c.acctOrEmpty pool).data)
      (off := InsPoolOff.totalShares.toNat) (v := (poolOf c pool).totalShares - ixReq ix) (by
        have hP := hEn.poolSize
        have : InsPoolOff.totalShares.toNat + 8 ≤ InsPool.size.toNat := by decide
        omega)
    simpa only [InsPool.totalSharesOff, InsPoolOff.totalShares] using hRead
  · unfold withdrawLocalContract Query.CpiUpdate2.localModel
    rw [hEv]
    simp only [Query.CpiUpdate2.localContract, Contract.apply,
      show (wargs).key (withdrawAction (poolOf c pool).kind).first = pool from rfl,
      show (wargs).key (withdrawAction (poolOf c pool).kind).second = receipt from rfl]
    rw [hRecW, hPoolW]
    simp only [Contract.words, Contract.apply, hEn.poolNeRec.symm, ↓reduceIte, InsReceipt.readBytes]
    have hSz1 : (c.acctOrEmpty receipt).data.size = InsReceipt.size.toNat := hEn.recSize
    have hSzPatch (ba : ByteArray) (off : Nat) (v : UInt64) : (patch ba off (u64ToLeBytes v)).size = ba.size :=
      patch_size ..
    have hFitRec {ba : ByteArray} (hB : ba.size = InsReceipt.size.toNat) :
        InsReceipt.sharesOff.toNat + 8 ≤ ba.size := by
      rw [hB]
      decide
    rw [byteArrayReadU64_patch_disjoint (hFitRec (by simp only [hSzPatch, hSz1])) (by decide),
      byteArrayReadU64_patch_disjoint (hFitRec (by simp only [hSzPatch, hSz1])) (by decide),
      byteArrayReadU64_patch_disjoint (hFitRec (by simp only [hSzPatch, hSz1])) (by decide),
      byteArrayReadU64_patch_disjoint (hFitRec (by simp only [hSzPatch, hSz1])) (by decide),
      byteArrayReadU64_patch_disjoint (hFitRec (by simp only [hSzPatch, hSz1])) (by decide)]
    exact Contract.byteArrayReadU64_patch_u64 (by
      rw [hSz1]
      decide)

/-- Unified 4-effect settlement theorem for positive-payout Op 2 (`Withdraw`), covering BOTH
    delayed (`withdrawDelaySlots > 0`) and instant (`withdrawDelaySlots = 0`) pools from
    purely pre-state ledger facts (`WithdrawEnabled`, `LedgerFunds`, `CoreLedger`, `Registered`,
    `pubkeyToBytes core ∈ linked`, deriving `core ≠ splTokenProgId` from `Registered.token`):
    1. Pool `totalShares` burns `ixReq ix`, and receipt `shares` burns `ixReq ix`.
    2. Market insurance/buffer cash debits `pay`, and DEX bucket total & `vaultBalance` debit `pay`.
    3. Vault SPL balance debits `pay`, and destination SPL balance credits `pay` (both `UInt64` and `Nat`).
    4. `LedgerFunds` is preserved (`CpiUpdate2.ledger_cpi`) and every third-party owner outside
       `{pid, core, splTokenProgId}` satisfies `Contract.Protects` (`CpiUpdate2.protects_cpi`). -/
theorem withdraw_cpi_settled
    (S : StrictInput.Prefix 10 c wm sg ix pid)
    (tag : byteArrayRead ix 0 = 2)
    (en : (wLoc).Enabled (fun _ _ => False) ⟨pid, wm, sg⟩ c.acctOrEmpty)
    (posPay : 0 < pay)
    (funded : LedgerFunds c)
    (ledger : CoreLedger (bundle10 S) stack linked pay)
    (cfg : Registered core reg fb caller stack)
    (member : pubkeyToBytes core ∈ linked)
    (hPidTok : pid ≠ splTokenProgId) :
    let prog : Ptr → SolanaM Unit := fun ptr s => InsuranceModule.dispatch ptr (swapCpi runtime linked s)
    let c' := executeChainTxn c pid prog wm sg ix
    let bkt := PromiseCoreDebitFwd.bucket (poolOf c pool).kind
    Contract.succeeded
      (InsuranceModule.dispatch ACC_MEM_LO (serializeTxWithLinkedCpi c wm sg ix pid runtime linked)) = true ∧
    c'.accts = (wFull).commit ⟨pid, wm, sg⟩ c ∧
    (poolOf c' pool).totalShares = (poolOf c pool).totalShares - ixReq ix ∧
    (recOf c' receipt).shares = (recOf c receipt).shares - ixReq ix ∧
    byteArrayReadU64 (c'.acctOrEmpty mkt).data bkt.cash.toNat =
      byteArrayReadU64 (c.acctOrEmpty mkt).data bkt.cash.toNat - pay ∧
    byteArrayReadU64 (c'.acctOrEmpty dex).data bkt.total.toNat =
      byteArrayReadU64 (c.acctOrEmpty dex).data bkt.total.toNat - pay ∧
    byteArrayReadU64 (c'.acctOrEmpty dex).data Dex.vaultBalanceOff.toNat =
      byteArrayReadU64 (c.acctOrEmpty dex).data Dex.vaultBalanceOff.toNat - pay ∧
    (c'.acctOrEmpty vault).splAmount = (c.acctOrEmpty vault).splAmount - pay ∧
    (c'.acctOrEmpty dest).splAmount = (c.acctOrEmpty dest).splAmount + pay ∧
    (c'.acctOrEmpty dest).splAmount.toNat = (c.acctOrEmpty dest).splAmount.toNat + (pay).toNat ∧
    LedgerFunds c' ∧
    (∀ foreignOwner, pid ≠ foreignOwner → core ≠ foreignOwner → splTokenProgId ≠ foreignOwner →
      Contract.Protects foreignOwner c c'.accts) := by
  let prog : Ptr → SolanaM Unit := fun ptr s => InsuranceModule.dispatch ptr (swapCpi runtime linked s)
  let c' := executeChainTxn c pid prog wm sg ix
  let k := (poolOf c pool).kind
  let bkt := PromiseCoreDebitFwd.bucket k
  have hCoreTok : core ≠ splTokenProgId := fun h => cfg.token (by simp [h])
  have hVal := withdraw_cpi_validates (reg := reg) (d := d) (fb := fb) (linked := linked)
    (caller := caller) (stack := stack) S tag posPay ledger cfg member
    (sp := STACK_MEM_HI) (by decide) (by decide)
  have hRef := Contract.refines (prog := prog) (ix := ix) hVal
  have hEnLoc : (wLoc).Enabled wPda ⟨pid, wm, sg⟩ c.acctOrEmpty :=
    (Query.CpiUpdate2.localModel_enabled (withdrawAction k) (withdraw_layout k)
      (c := c) (ms := wm) (sg := sg) (ix := ix) (pid := pid) (withdrawIndex w) c.slot).mpr
      ((Query.CpiUpdate2.localModel_enabled (withdrawAction k) (withdraw_layout k)
        (c := c) (ms := wm) (sg := sg) (ix := ix) (pid := pid) (withdrawIndex w) c.slot).mp en)
  have hEnFull : (wFull).Enabled wPda ⟨pid, wm, sg⟩ c.acctOrEmpty :=
    ⟨hEnLoc, grants_and_body_enabled S en posPay ledger⟩
  have hSucc : Contract.succeeded (prog ACC_MEM_LO (serializeTx c wm sg ix pid)) = true := hRef.1.mpr hEnFull
  have hAccts : c'.accts = (wFull).commit ⟨pid, wm, sg⟩ c := by
    have h2 := hRef.2
    rw [hSucc] at h2
    exact h2
  have hEn := (withdraw_enabled S).mp en
  obtain ⟨wDex, wMkt, wDest, wVault, _⟩ := hEn.posPayoutGates posPay
  have hMktSz : (c.acctOrEmpty mkt).data.size = Market.size.toNat := ledger.mktSize
  have hDexSz : (c.acctOrEmpty dex).data.size = Dex.size.toNat := ledger.dexSize
  have hVaultSz : (c.acctOrEmpty vault).data.size = 165 := ledger.transfer.srcSize
  have hDestSz : (c.acctOrEmpty dest).data.size = 165 := ledger.transfer.dstSize
  have hD := distinct10_of_prefix S
  have hMidDex : (wLoc).apply c.acctOrEmpty dex = c.acctOrEmpty dex := localModel_apply_other en hD.d0 hD.d1
  have hMidMkt : (wLoc).apply c.acctOrEmpty mkt = c.acctOrEmpty mkt := localModel_apply_other en hD.m0 hD.m1
  have hMidV : (wLoc).apply c.acctOrEmpty vault = c.acctOrEmpty vault := localModel_apply_other en hD.v0 hD.v1
  have hMidDst : (wLoc).apply c.acctOrEmpty dest = c.acctOrEmpty dest := localModel_apply_other en hD.dst0 hD.dst1
  obtain ⟨hLocLam, hLocPoolBurn, hLocRecBurn⟩ := local_burns_apply S en
  have hFullLam (key : Pubkey) : ((wFull).apply c.acctOrEmpty key).lamports = (c.acctOrEmpty key).lamports := by
    simp only [withdrawFullContract, coreWithdrawBody, Contract.apply, splTransfer_lamports, words_lamports]
    exact hLocLam key
  have hC'Acct (key : Pubkey) (hWr : metaIsWritable wm key = true) (hLive : (c.acctOrEmpty key).lamports ≠ 0) :
      c'.acctOrEmpty key = (wFull).apply c.acctOrEmpty key :=
    commit_acctOrEmpty_live hAccts hWr (hFullLam key) hLive
  have hPoolLive : (c.acctOrEmpty pool).lamports ≠ 0 := live_of_data_pos funded (by
    have hP := hEn.poolSize
    have : 0 < InsPool.size.toNat := by decide
    omega)
  have hRecLive : (c.acctOrEmpty receipt).lamports ≠ 0 := live_of_data_pos funded (by
    rw [hEn.recSize]
    decide)
  have hMktLive : (c.acctOrEmpty mkt).lamports ≠ 0 := live_of_data_pos funded (by
    rw [hMktSz]
    decide)
  have hDexLive : (c.acctOrEmpty dex).lamports ≠ 0 := live_of_data_pos funded (by
    rw [hDexSz]
    decide)
  have hVaultLive : (c.acctOrEmpty vault).lamports ≠ 0 := live_of_data_pos funded (by
    rw [hVaultSz]
    decide)
  have hDestLive : (c.acctOrEmpty dest).lamports ≠ 0 := live_of_data_pos funded (by
    rw [hDestSz]
    decide)
  have hFullPool : (wFull).apply c.acctOrEmpty pool = (wLoc).apply c.acctOrEmpty pool := by
    simp only [withdrawFullContract, coreWithdrawBody, Contract.splTransfer, Contract.words, Contract.apply,
      hD.v0.symm, hD.dst0.symm, hD.d0.symm, hD.m0.symm, ↓reduceIte]
  have hFullRec : (wFull).apply c.acctOrEmpty receipt = (wLoc).apply c.acctOrEmpty receipt := by
    simp only [withdrawFullContract, coreWithdrawBody, Contract.splTransfer, Contract.words, Contract.apply,
      hD.v1.symm, hD.dst1.symm, hD.d1.symm, hD.m1.symm, ↓reduceIte]
  have hPoolBurn : (poolOf c' pool).totalShares = (poolOf c pool).totalShares - ixReq ix := by
    show byteArrayReadU64 (c'.acctOrEmpty pool).data InsPool.totalSharesOff.toNat =
      (poolOf c pool).totalShares - ixReq ix
    rw [(hC'Acct pool hEn.wrPool hPoolLive).trans hFullPool]
    exact hLocPoolBurn
  have hRecBurn : (recOf c' receipt).shares = (recOf c receipt).shares - ixReq ix := by
    show (InsReceipt.readBytes (c'.acctOrEmpty receipt).data).shares = (recOf c receipt).shares - ixReq ix
    rw [(hC'Acct receipt hEn.wrRec hRecLive).trans hFullRec]
    exact hLocRecBurn
  have hMktDebit : byteArrayReadU64 (c'.acctOrEmpty mkt).data bkt.cash.toNat =
      byteArrayReadU64 (c.acctOrEmpty mkt).data bkt.cash.toNat - pay := by
    rw [hC'Acct mkt wMkt hMktLive]
    simp only [withdrawFullContract, coreWithdrawBody, Contract.splTransfer, Contract.words, Contract.apply,
      hD.vm.symm, hD.dstm.symm, hD.dm.symm, ↓reduceIte, hMidMkt]
    exact Contract.byteArrayReadU64_patch_u64 (by
      rw [hMktSz]
      exact bkt.cashFits)
  have hDexTotDebit : byteArrayReadU64 (c'.acctOrEmpty dex).data bkt.total.toNat =
      byteArrayReadU64 (c.acctOrEmpty dex).data bkt.total.toNat - pay := by
    rw [hC'Acct dex wDex hDexLive]
    simp only [withdrawFullContract, coreWithdrawBody, Contract.splTransfer, Contract.words, Contract.apply,
      hD.vd.symm, hD.dstd.symm, hD.dm, ↓reduceIte, hMidDex]
    rw [byteArrayReadU64_patch_disjoint (by
      rw [patch_size, hDexSz]
      exact bkt.totalFits) (Or.inr bkt.afterVault)]
    exact Contract.byteArrayReadU64_patch_u64 (by
      rw [hDexSz]
      exact bkt.totalFits)
  have hDexBalDebit : byteArrayReadU64 (c'.acctOrEmpty dex).data Dex.vaultBalanceOff.toNat =
      byteArrayReadU64 (c.acctOrEmpty dex).data Dex.vaultBalanceOff.toNat - pay := by
    rw [hC'Acct dex wDex hDexLive]
    simp only [withdrawFullContract, coreWithdrawBody, Contract.splTransfer, Contract.words, Contract.apply,
      hD.vd.symm, hD.dstd.symm, hD.dm, ↓reduceIte, hMidDex]
    exact Contract.byteArrayReadU64_patch_u64 (by
      rw [patch_size, hDexSz]
      decide)
  have hVaultDebit : (c'.acctOrEmpty vault).splAmount = (c.acctOrEmpty vault).splAmount - pay := by
    rw [hC'Acct vault wVault hVaultLive]
    simp only [withdrawFullContract, coreWithdrawBody, Contract.splTransfer, Contract.words, Contract.apply,
      hD.vdst, hD.vd, hD.vm, ↓reduceIte, hMidV, ChainAcct.splAmount]
    exact Contract.byteArrayReadU64_patch_u64 (by
      rw [hVaultSz]
      decide)
  have hDestCredit : (c'.acctOrEmpty dest).splAmount = (c.acctOrEmpty dest).splAmount + pay := by
    rw [hC'Acct dest wDest hDestLive]
    simp only [withdrawFullContract, coreWithdrawBody, Contract.splTransfer, Contract.words, Contract.apply,
      hD.vdst.symm, hD.dstd, hD.dstm, ↓reduceIte, hMidDst, ChainAcct.splAmount]
    exact Contract.byteArrayReadU64_patch_u64 (by
      rw [hDestSz]
      decide)
  have hDestCreditNat : (c'.acctOrEmpty dest).splAmount.toNat =
      (c.acctOrEmpty dest).splAmount.toNat + (pay).toNat := by
    rw [hDestCredit, UInt64.toNat_add]
    exact Nat.mod_eq_of_lt ledger.transfer.credit
  have hSafeBody : (coreWithdrawBody k dex mkt mint vault dest ((wLoc).apply c.acctOrEmpty) pay).SplNativeSafe
      cScope ((wLoc).apply c.acctOrEmpty) := by
    refine .seq (.foreign (words_foreign mkt _ hCoreTok))
      (.seq (.foreign (words_foreign dex _ hCoreTok)) (.invoke ?_))
    let dW := Contract.words dex
      [(bkt.total, byteArrayReadU64 ((wLoc).apply c.acctOrEmpty dex).data bkt.total.toNat - pay),
       (Dex.vaultBalanceOff,
        byteArrayReadU64 ((wLoc).apply c.acctOrEmpty dex).data Dex.vaultBalanceOff.toNat - pay)]
    let mW := Contract.words mkt
      [(bkt.cash, byteArrayReadU64 ((wLoc).apply c.acctOrEmpty mkt).data bkt.cash.toNat - pay)]
    have hPreV : dW.apply (mW.apply ((wLoc).apply c.acctOrEmpty)) vault = c.acctOrEmpty vault := by
      rw [words_apply_other dex vault _ _ hD.vd, words_apply_other mkt vault _ _ hD.vm, hMidV]
    have hPreDst : dW.apply (mW.apply ((wLoc).apply c.acctOrEmpty)) dest = c.acctOrEmpty dest := by
      rw [words_apply_other dex dest _ _ hD.dstd, words_apply_other mkt dest _ _ hD.dstm, hMidDst]
    have hSplEq : Contract.splTransfer ((wLoc).apply c.acctOrEmpty) vault dest pay =
        Contract.splTransfer (dW.apply (mW.apply ((wLoc).apply c.acctOrEmpty))) vault dest pay := by
      simp only [Contract.splTransfer, hMidV, hMidDst, hPreV, hPreDst]
    rw [hSplEq]
    exact Contract.splTransfer_splNativeSafe
      (by
        intro hNat
        rw [hPreV] at hNat
        have hN := hNat.2.2
        have hZ : (c.acctOrEmpty vault).splIsNative = 0 := ledger.transfer.srcNative
        rw [hZ] at hN
        exact absurd hN (by decide))
      (by
        intro hNat
        rw [hPreDst] at hNat
        have hN := hNat.2.2
        have hZ : (c.acctOrEmpty dest).splIsNative = 0 := ledger.transfer.dstNative
        rw [hZ] at hN
        exact absurd hN (by decide))
  have hLedger : LedgerFunds c' :=
    (withdrawAction k).ledger_cpi (prog := prog) (withdrawIndex w) c.slot hVal hPidTok hSafeBody funded
  have hProt : ∀ foreignOwner, pid ≠ foreignOwner → core ≠ foreignOwner → splTokenProgId ≠ foreignOwner →
      Contract.Protects foreignOwner c c'.accts := fun foreignOwner hP hC hT =>
    (withdrawAction k).protects_cpi (owner := foreignOwner) (prog := prog) (withdrawIndex w) c.slot hVal hP
      ⟨words_foreign mkt _ hC, words_foreign dex _ hC, Contract.splTransfer_foreign vault dest pay hT⟩ funded
  exact ⟨hSucc, hAccts, hPoolBurn, hRecBurn, hMktDebit, hDexTotDebit, hDexBalDebit, hVaultDebit, hDestCredit,
    hDestCreditNat, hLedger, hProt⟩

/-- Explicit instant-pool (`withdrawDelaySlots = 0`) positive-payout settlement corollary (#228 Gap 1):
    takes `WithdrawEnabled` (whose `delayOk` obligation is vacuous when `delay = 0`, leaving
    `(recOf c receipt).pending` unconstrained), prices payout at full `withdrawLivePayout c pool mkt ix`
    (`withdraw_payout_instant`), and settles all 4 ledger effects (pool/receipt share burns,
    market/DEX debits, vault/dest SPL transfer in `UInt64` and `Nat`, `LedgerFunds`, and
    third-party `Contract.Protects`). -/
theorem instant_withdraw_cpi_settled
    (S : StrictInput.Prefix 10 c wm sg ix pid)
    (tag : byteArrayRead ix 0 = 2)
    (hDelay0 : (poolOf c pool).delay = 0)
    (en : WithdrawEnabled c wm sg ix pid pool receipt owner dex mkt dest mint vault token core)
    (hLivePos : 0 < withdrawLivePayout c pool mkt ix)
    (funded : LedgerFunds c)
    (ledger : CoreLedger (bundle10 S) stack linked (withdrawLivePayout c pool mkt ix))
    (cfg : Registered core reg fb caller stack)
    (member : pubkeyToBytes core ∈ linked)
    (hPidTok : pid ≠ splTokenProgId) :
    let prog : Ptr → SolanaM Unit := fun ptr s => InsuranceModule.dispatch ptr (swapCpi runtime linked s)
    let c' := executeChainTxn c pid prog wm sg ix
    let bkt := PromiseCoreDebitFwd.bucket (poolOf c pool).kind
    let livePay := withdrawLivePayout c pool mkt ix
    pay = livePay ∧
    Contract.succeeded
      (InsuranceModule.dispatch ACC_MEM_LO (serializeTxWithLinkedCpi c wm sg ix pid runtime linked)) = true ∧
    c'.accts = (wFull).commit ⟨pid, wm, sg⟩ c ∧
    (poolOf c' pool).totalShares = (poolOf c pool).totalShares - ixReq ix ∧
    (recOf c' receipt).shares = (recOf c receipt).shares - ixReq ix ∧
    byteArrayReadU64 (c'.acctOrEmpty mkt).data bkt.cash.toNat =
      byteArrayReadU64 (c.acctOrEmpty mkt).data bkt.cash.toNat - livePay ∧
    byteArrayReadU64 (c'.acctOrEmpty dex).data bkt.total.toNat =
      byteArrayReadU64 (c.acctOrEmpty dex).data bkt.total.toNat - livePay ∧
    byteArrayReadU64 (c'.acctOrEmpty dex).data Dex.vaultBalanceOff.toNat =
      byteArrayReadU64 (c.acctOrEmpty dex).data Dex.vaultBalanceOff.toNat - livePay ∧
    (c'.acctOrEmpty vault).splAmount = (c.acctOrEmpty vault).splAmount - livePay ∧
    (c'.acctOrEmpty dest).splAmount = (c.acctOrEmpty dest).splAmount + livePay ∧
    (c'.acctOrEmpty dest).splAmount.toNat = (c.acctOrEmpty dest).splAmount.toNat + livePay.toNat ∧
    LedgerFunds c' ∧
    (∀ foreignOwner, pid ≠ foreignOwner → core ≠ foreignOwner → splTokenProgId ≠ foreignOwner →
      Contract.Protects foreignOwner c c'.accts) := by
  have hPayEq : pay = withdrawLivePayout c pool mkt ix := withdraw_payout_instant hDelay0 receipt mkt ix
  have hSet := withdraw_cpi_settled (reg := reg) (d := d) (fb := fb) (linked := linked)
    (caller := caller) (stack := stack) S tag ((withdraw_enabled S).mpr en)
    (hPayEq.symm ▸ hLivePos) funded (hPayEq.symm ▸ ledger) cfg member hPidTok
  refine ⟨hPayEq, ?_⟩
  simpa only [hPayEq] using hSet

open LeanSVM.Compiler LeanSVM.Compiler.ProgramMachine LeanSVM.Compiler.LowerObservation
open LeanSVM.Compiler.CertifiedAdmissibility LeanSVM.Verify.CertifiedProgramAuto
open LeanSVM.Verify.CheckedDispatch Percolator.Verify.TypedCertifiedInsuranceModule

/-- Certified-ELF lift for positive-payout Op 2 (`Withdraw`) via `HandlerCertified` (#228 Gap 4):
    at the actual entry stack `sp`, the pinned `InsuranceModule` binary realizes `withdrawFullContract`
    deterministically and without trapping, committing the exact two-level CPI database. -/
theorem withdraw_cpi_checked
    (S : StrictInput.Prefix 10 c wm sg ix pid)
    (tag : byteArrayRead ix 0 = 2)
    (posPay : 0 < pay)
    (ledger : CoreLedger (bundle10 S) stack linked pay)
    (cfg : Registered core reg fb caller stack)
    (member : pubkeyToBytes core ∈ linked)
    (art : CheckedArtifact expectedElfSize expectedSha256Hex) {lowerPriv : Input → Ptr → Prop}
    {x : Input} {sp : UInt64} (ptr : x.ptr = ACC_MEM_LO)
    (room : 889 ≤ sp.toNat ∧ sp.toNat ≤ STACK_MEM_HI.toNat) (align : sp.toNat % 8 = 0)
    (obs : CheckedCursorRuntimeObligations art InsuranceModule.dispatch lowerPriv x
      (swapCpi runtime linked { S.slots.sPre with stackSp := sp })) :
    Contract.CheckedResult art x wFull wPda ⟨pid, wm, sg⟩ c ∧
    ∀ z, MachineHalts art.result.insns art.result.optProg.rodata x z →
      (z.retCode == 0) = Contract.succeeded
        (InsuranceModule.dispatch ACC_MEM_LO (serializeTxWithLinkedCpi c wm sg ix pid runtime linked)) ∧
      Contract.machineAccounts c ⟨pid, wm, sg⟩ z =
        (executeChainTxn c pid (fun p s => InsuranceModule.dispatch p (swapCpi runtime linked s)) wm sg ix).accts := by
  have hValSp := withdraw_cpi_validates (reg := reg) (d := d) (fb := fb) (linked := linked)
    (caller := caller) (stack := stack) S tag posPay ledger cfg member room align
  have hValCanon := withdraw_cpi_validates (reg := reg) (d := d) (fb := fb) (linked := linked)
    (caller := caller) (stack := stack) S tag posPay ledger cfg member
    (sp := STACK_MEM_HI) (by decide) (by decide)
  have hChecked : Contract.CheckedResult art x wFull wPda ⟨pid, wm, sg⟩ c := by
    refine Contract.Validates.checked_result art (.inl obs) S.slots.hB ?_
    rw [ptr]
    exact hValSp
  have hModel := Contract.refines (prog := fun p s => InsuranceModule.dispatch p (swapCpi runtime linked s))
    (ix := ix) hValCanon
  exact ⟨hChecked, fun _ halt => hChecked.agrees hModel halt⟩

/-- Unified pinned-ELF checked settlement corollary for Op 2 (`Withdraw`) covering BOTH zero-payout
    (`pay = 0`, local share burn with no CPI / reaped market) and positive-payout (`0 < pay`,
    two-level linked Core + classic SPL CPI) runs, for BOTH instant (`delay = 0`) and delayed
    (`delay > 0`) pools, qualified by `CheckedArtifact` and `CheckedCursorRuntimeObligations`. -/
theorem withdraw_checked_settled
    (S : StrictInput.Prefix 10 c wm sg ix pid)
    (tag : byteArrayRead ix 0 = 2)
    (en : WithdrawEnabled c wm sg ix pid pool receipt owner dex mkt dest mint vault token core)
    (funded : LedgerFunds c)
    (hPidTok : pid ≠ splTokenProgId)
    (hPosCtx : 0 < pay →
      CoreLedger (bundle10 S) stack linked pay ∧
      Registered core reg fb caller stack ∧
      pubkeyToBytes core ∈ linked)
    (art : CheckedArtifact expectedElfSize expectedSha256Hex) {lowerPriv : Input → Ptr → Prop}
    {x : Input} {sp : UInt64} (ptr : x.ptr = ACC_MEM_LO)
    (room : 889 ≤ sp.toNat ∧ sp.toNat ≤ STACK_MEM_HI.toNat) (align : sp.toNat % 8 = 0)
    (obs : CheckedCursorRuntimeObligations art InsuranceModule.dispatch lowerPriv x
      (if pay = 0 then serializeTxSp c wm sg ix pid sp
       else swapCpi runtime linked { S.slots.sPre with stackSp := sp })) :
    let ct := if pay = 0 then wLoc else wFull
    let pda := if pay = 0 then (fun _ _ => False) else wPda
    let prog : Ptr → SolanaM Unit :=
      if pay = 0 then InsuranceModule.dispatch
      else fun p s => InsuranceModule.dispatch p (swapCpi runtime linked s)
    let c' := executeChainTxn c pid prog wm sg ix
    let bkt := PromiseCoreDebitFwd.bucket (poolOf c pool).kind
    Contract.CheckedResult art x ct pda ⟨pid, wm, sg⟩ c ∧
    (∀ z, MachineHalts art.result.insns art.result.optProg.rodata x z →
      (z.retCode == 0) = true ∧ Contract.machineAccounts c ⟨pid, wm, sg⟩ z = c'.accts) ∧
    (poolOf c' pool).totalShares = (poolOf c pool).totalShares - ixReq ix ∧
    (recOf c' receipt).shares = (recOf c receipt).shares - ixReq ix ∧
    byteArrayReadU64 (c'.acctOrEmpty mkt).data bkt.cash.toNat =
      byteArrayReadU64 (c.acctOrEmpty mkt).data bkt.cash.toNat - pay ∧
    byteArrayReadU64 (c'.acctOrEmpty dex).data bkt.total.toNat =
      byteArrayReadU64 (c.acctOrEmpty dex).data bkt.total.toNat - pay ∧
    byteArrayReadU64 (c'.acctOrEmpty dex).data Dex.vaultBalanceOff.toNat =
      byteArrayReadU64 (c.acctOrEmpty dex).data Dex.vaultBalanceOff.toNat - pay ∧
    (c'.acctOrEmpty vault).splAmount = (c.acctOrEmpty vault).splAmount - pay ∧
    (c'.acctOrEmpty dest).splAmount = (c.acctOrEmpty dest).splAmount + pay ∧
    (c'.acctOrEmpty dest).splAmount.toNat = (c.acctOrEmpty dest).splAmount.toNat + (pay).toNat ∧
    LedgerFunds c' ∧
    (∀ foreignOwner, pid ≠ foreignOwner →
      (0 < pay → core ≠ foreignOwner ∧ splTokenProgId ≠ foreignOwner) →
      Contract.Protects foreignOwner c c'.accts) := by
  by_cases hPay : pay = 0
  · simp only [hPay, ↓reduceIte] at obs ⊢
    have hZero : ∀ v res fs₁ fs₂,
        (withdrawAction (poolOf c pool).kind).eval wargs c.slot = .ok (v, res, fs₁, fs₂) →
        res.payout = 0 := by
      intro v res fs₁ fs₂ hEv
      have hEq := ((withdraw_eval_ok_iff S (v, res, fs₁, fs₂)).mp hEv).2
      obtain ⟨_, rfl, _, _⟩ := Prod.mk.inj hEq
      exact hPay
    have hEnLoc : (wLoc).Enabled (fun _ _ => False) ⟨pid, wm, sg⟩ c.acctOrEmpty :=
      (withdraw_enabled S).mpr en
    have hRef := withdraw_zero_refines S tag hZero
    have hSucc : Contract.succeeded (InsuranceModule.dispatch ACC_MEM_LO S.slots.sPre) = true :=
      hRef.1.mpr hEnLoc
    obtain ⟨hChk, hAg⟩ := withdraw_zero_checked S tag art ptr ⟨by
      change 41 ≤ sp.toNat
      omega, room.2⟩ align hZero obs
    let c' := executeChainTxn c pid InsuranceModule.dispatch wm sg ix
    have hAccts : c'.accts = (wLoc).commit ⟨pid, wm, sg⟩ c := by
      have h2 := hRef.2
      rw [hSucc] at h2
      exact h2
    obtain ⟨hLocLam, hLocPoolBurn, hLocRecBurn⟩ := local_burns_apply S hEnLoc
    have hPoolLive : (c.acctOrEmpty pool).lamports ≠ 0 := live_of_data_pos funded (by
      have hP := en.poolSize
      have : 0 < InsPool.size.toNat := by decide
      omega)
    have hRecLive : (c.acctOrEmpty receipt).lamports ≠ 0 := live_of_data_pos funded (by
      rw [en.recSize]
      decide)
    have hC'Acct (key : Pubkey) (hWr : metaIsWritable wm key = true)
        (hLive : (c.acctOrEmpty key).lamports ≠ 0) :
        c'.acctOrEmpty key = (wLoc).apply c.acctOrEmpty key :=
      commit_acctOrEmpty_live hAccts hWr (hLocLam key) hLive
    have hC'Other {key : Pubkey} (neP : key ≠ pool) (neR : key ≠ receipt) :
        c'.acctOrEmpty key = c.acctOrEmpty key := by
      have hAp : (wLoc).apply c.acctOrEmpty key = c.acctOrEmpty key :=
        localModel_apply_other hEnLoc neP neR
      simp only [Chain.acctOrEmpty, hAccts, Contract.commit]
      by_cases hw : metaIsWritable wm key = true
      · simp only [hw, ↓reduceIte, hAp]
        cases hA : c.accts key with
        | none =>
          simp [Chain.acctOrEmpty, hA]
        | some a =>
          have hNz : a.lamports ≠ 0 := funded.live key a hA
          simp [Chain.acctOrEmpty, hA, hNz]
      · simp [hw]
    have hD := distinct10_of_prefix S
    refine ⟨hChk, fun z hz => ⟨(hAg z hz).1.trans hSucc, (hAg z hz).2⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      withdraw_zero_ledger S tag hZero hPidTok funded, fun foreignOwner hP _ =>
        hRef.protects ((withdrawAction (poolOf c pool).kind).localModel_foreign _ c.slot hP)
          (fun k _ a ha => funded.live k a ha)⟩
    · show byteArrayReadU64 (c'.acctOrEmpty pool).data InsPool.totalSharesOff.toNat =
        (poolOf c pool).totalShares - ixReq ix
      rw [hC'Acct pool en.wrPool hPoolLive]
      exact hLocPoolBurn
    · show (InsReceipt.readBytes (c'.acctOrEmpty receipt).data).shares = (recOf c receipt).shares - ixReq ix
      rw [hC'Acct receipt en.wrRec hRecLive]
      exact hLocRecBurn
    · rw [show (executeChainTxn c pid InsuranceModule.dispatch wm sg ix).acctOrEmpty mkt =
        c.acctOrEmpty mkt from hC'Other hD.m0 hD.m1, UInt64.sub_zero]
    · rw [show (executeChainTxn c pid InsuranceModule.dispatch wm sg ix).acctOrEmpty dex =
        c.acctOrEmpty dex from hC'Other hD.d0 hD.d1, UInt64.sub_zero]
    · rw [show (executeChainTxn c pid InsuranceModule.dispatch wm sg ix).acctOrEmpty dex =
        c.acctOrEmpty dex from hC'Other hD.d0 hD.d1, UInt64.sub_zero]
    · rw [show (executeChainTxn c pid InsuranceModule.dispatch wm sg ix).acctOrEmpty vault =
        c.acctOrEmpty vault from hC'Other hD.v0 hD.v1, UInt64.sub_zero]
    · rw [show (executeChainTxn c pid InsuranceModule.dispatch wm sg ix).acctOrEmpty dest =
        c.acctOrEmpty dest from hC'Other hD.dst0 hD.dst1, UInt64.add_zero]
    · rw [show (executeChainTxn c pid InsuranceModule.dispatch wm sg ix).acctOrEmpty dest =
        c.acctOrEmpty dest from hC'Other hD.dst0 hD.dst1]
      exact (Nat.add_zero _).symm
  · have posPay : 0 < pay := UInt64.lt_iff_toNat_lt.mpr (by
      change 0 < (pay).toNat
      have hNe : (pay).toNat ≠ 0 := fun h => hPay (UInt64.toNat_inj.mp h)
      omega)
    simp only [hPay, ↓reduceIte] at obs ⊢
    obtain ⟨ledger, cfg, member⟩ := hPosCtx posPay
    obtain ⟨hChk, hAg⟩ := withdraw_cpi_checked (reg := reg) (d := d) (fb := fb) (linked := linked)
      (caller := caller) (stack := stack) S tag posPay ledger cfg member art ptr room align obs
    obtain ⟨hSucc, _, hPoolBurn, hRecBurn, hMktDeb, hDexTot, hDexBal, hVlt, hDst, hDstNat, hLed, hProt⟩ :=
      withdraw_cpi_settled (reg := reg) (d := d) (fb := fb) (linked := linked)
        (caller := caller) (stack := stack) S tag ((withdraw_enabled S).mpr en) posPay funded
        ledger cfg member hPidTok
    refine ⟨hChk, fun z hz => ?_, hPoolBurn, hRecBurn, hMktDeb, hDexTot, hDexBal, hVlt, hDst, hDstNat,
      hLed, fun foreignOwner hP hCT => ?_⟩
    · obtain ⟨hR, hM⟩ := hAg z hz
      exact ⟨hR.trans hSucc, hM⟩
    · obtain ⟨hC, hT⟩ := hCT posPay
      exact hProt foreignOwner hP hC hT

end VerifyCpi

section DelayedSettlement

open Percolator.Verify.PromiseInsBufDelayedExitFwd Percolator.Verify.PromiseDelayedExitFwdKit
open LeanSVM.Verify.ConstructiveExitAuto

/-- End-to-end delayed insurance/buffer withdrawal settlement (#200, #206, #228):
    commits Op 4 (`RequestWithdraw`) via `ins_buf_request_matures_after_delay`, advances the slot
    to the recorded `unlock` time (discharging the timer gate and pending-share checks directly from
    the committed request without assuming `I + F < 2^64`), and settles any positive-payout Op 2
    (`Withdraw`) on that matured receipt via `withdraw_cpi_settled` with all 4 ledger effects
    (pool/receipt share burns, market/DEX debits, vault SPL debit & destination SPL credit in both
    `UInt64` and `Nat`, `LedgerFunds`, and third-party `Contract.Protects`), using only pre-state
    `CoreLedger` facts and zero `DebitInputs` or `CoreRely` premises. -/
theorem delayed_settlement_of_ledger
    {P : AgavePolicy} {c : Chain} {who : List Pubkey} {request : ByteArray} {pid : Pubkey}
    {pool receipt owner dex mkt dest mint vault token core : Pubkey}
    {reg : ProgramRegistry} {d : Nat} {fb : VerifyCpiFullHandler} {linked : List (List UInt8)}
    {caller : Pubkey} {stack : List Pubkey}
    (S : LocalTxSetup c (requestMetas pool receipt owner mkt) who request pid)
    (signed : P.Signed who) (auth : owner ∈ who)
    (fundedReq : Funded c (requestMetas pool receipt owner mkt))
    (R : RequestReady c pid pool receipt owner mkt request)
    (idle : (recOf c receipt).pending = 0) :
    let ticket := requested c pool mkt request (recOf c receipt)
    let runtime := linkedCore reg (d + 1) fb (caller :: stack) linked
    ∃ t next, ExitStep P pid InsuranceModule.dispatch S [⟨1, by simp [requestMetas]⟩] t ∧
      next = advanceSlot (commitTx c (requestMetas pool receipt owner mkt) who t) ticket.unlock ∧
      c.slot.toNat ≤ next.slot.toNat ∧
      recOf next receipt = ticket ∧
      0 < (recOf next receipt).pending ∧
      (recOf next receipt).unlock ≤ next.slot ∧
      ∀ {sg : List Pubkey} {ix : ByteArray} {w : WithdrawShape}
        (S2 : StrictInput.Prefix 10 next
          (withdrawMetas pool receipt owner dex mkt dest mint vault token core w) sg ix pid),
        let wm := withdrawMetas pool receipt owner dex mkt dest mint vault token core w
        let pay := withdrawPayout next pool receipt mkt ix
        let prog : Ptr → SolanaM Unit := fun ptr s => InsuranceModule.dispatch ptr (swapCpi runtime linked s)
        let c' := executeChainTxn next pid prog wm sg ix
        let bkt := PromiseCoreDebitFwd.bucket (poolOf next pool).kind
        byteArrayRead ix 0 = 2 →
        WithdrawBase next wm sg ix pid pool receipt owner dex mkt dest mint vault token core →
        ixReq ix ≤ ixReq request →
        0 < pay →
        metaIsWritable wm dex = true → metaIsWritable wm mkt = true →
        metaIsWritable wm dest = true → metaIsWritable wm vault = true →
        LedgerFunds next → CoreLedger (bundle10 S2) stack linked pay →
        Registered core reg fb caller stack → pubkeyToBytes core ∈ linked →
        pid ≠ splTokenProgId →
        Contract.succeeded
          (InsuranceModule.dispatch ACC_MEM_LO (serializeTxWithLinkedCpi next wm sg ix pid runtime linked)) = true ∧
        c'.accts = (withdrawFullContract next pid pool receipt owner dex mkt dest mint vault token core sg ix w).commit
          ⟨pid, wm, sg⟩ next ∧
        (poolOf c' pool).totalShares = (poolOf next pool).totalShares - ixReq ix ∧
        (recOf c' receipt).shares = (recOf next receipt).shares - ixReq ix ∧
        byteArrayReadU64 (c'.acctOrEmpty mkt).data bkt.cash.toNat =
          byteArrayReadU64 (next.acctOrEmpty mkt).data bkt.cash.toNat - pay ∧
        byteArrayReadU64 (c'.acctOrEmpty dex).data bkt.total.toNat =
          byteArrayReadU64 (next.acctOrEmpty dex).data bkt.total.toNat - pay ∧
        byteArrayReadU64 (c'.acctOrEmpty dex).data Dex.vaultBalanceOff.toNat =
          byteArrayReadU64 (next.acctOrEmpty dex).data Dex.vaultBalanceOff.toNat - pay ∧
        (c'.acctOrEmpty vault).splAmount = (next.acctOrEmpty vault).splAmount - pay ∧
        (c'.acctOrEmpty dest).splAmount = (next.acctOrEmpty dest).splAmount + pay ∧
        (c'.acctOrEmpty dest).splAmount.toNat = (next.acctOrEmpty dest).splAmount.toNat + pay.toNat ∧
        LedgerFunds c' ∧
        (∀ foreignOwner, pid ≠ foreignOwner → core ≠ foreignOwner → splTokenProgId ≠ foreignOwner →
          Contract.Protects foreignOwner next c'.accts) := by
  intro ticket runtime
  obtain ⟨t, next, step, wait, later, stored, hPendPos, hMature⟩ :=
    ins_buf_request_matures_after_delay S signed auth fundedReq R idle
  refine ⟨t, next, step, wait, later, stored, hPendPos, hMature, ?_⟩
  intro sg ix w S2 wm pay prog c' bkt tag base hBurnLeReq hPayPos
    wDex wMkt wDest wVault funded ledger cfg member hPidTok
  have hNePR : pool ≠ receipt := (distinct10_of_prefix S2).pr
  have hPendEq : (recOf next receipt).pending = ixReq request := by
    rw [stored]
    rfl
  have hBurnLePend : ixReq ix ≤ (recOf next receipt).pending := hPendEq.symm ▸ hBurnLeReq
  have hBurnLeSh : ixReq ix ≤ (recOf next receipt).shares := by
    have hShEq : (recOf next receipt).shares = (recOf c receipt).shares := by
      rw [stored]
      rfl
    rw [hShEq]
    exact UInt64.le_trans hBurnLeReq R.le
  have hEn : (withdrawLocalContract next pid pool receipt owner dex mkt dest mint vault token core sg ix w).Enabled
      (fun _ _ => False) ⟨pid, wm, sg⟩ next.acctOrEmpty :=
    (withdraw_enabled S2).mpr ⟨base, hNePR, hBurnLeSh,
      fun _ => ⟨hPendPos, hBurnLePend, hMature⟩,
      fun _ => ⟨wDex, wMkt, wDest, wVault, Or.inl ledger.tokenProg⟩⟩
  exact withdraw_cpi_settled (reg := reg) (d := d) (fb := fb) (linked := linked)
    (caller := caller) (stack := stack) S2 tag hEn hPayPos funded ledger cfg member hPidTok

end DelayedSettlement

section InsExitLifecycle

open LeanSVM.Verify.ConstructiveExitAuto
open Percolator.Verify.PromiseCoreCompiledBridge (LedgerTrace)
open Percolator.Verify.TypedChainComposition (TypedWorld StepRec)

/-- Insurance/buffer exit lifecycle operations on a committed `Chain` ledger. -/
inductive InsExitOp where
  | cancel
  | request
  | tick
  | withdrawZero
  | withdrawPaid
  | close
  deriving DecidableEq, Repr

/-- One committed insurance/buffer exit lifecycle step on a `Chain` ledger, covering all four
    lifecycle instructions (Op 5 `CancelWithdraw`, Op 4 `RequestWithdraw`, Op 2 `Withdraw` both
    zero-payout and positive-payout two-level CPI via `withdraw_cpi_settled`, and Op 3
    `CloseReceipt` via `close_refines`/`close_step_ledger`), plus monotonic slot advances (`tick`).
    Every step is grounded in concrete `InsuranceModule.dispatch` execution with ZERO `CoreRely`. -/
inductive InsExitStep (P : AgavePolicy) (pid core : Pubkey)
    (reg : ProgramRegistry) (d : Nat) (fb : VerifyCpiFullHandler)
    (caller : Pubkey) (stack : List Pubkey) (linked : List (List UInt8)) :
    InsExitOp → Chain → Chain → Prop where
  | cancel {c : Chain} {receipt owner : Pubkey} {q : QueueShape} {sg : List Pubkey} {ix : ByteArray}
      {S : LocalTxSetup c (cancelMetas receipt owner q) sg ix pid} {t : SvmState}
      (step : ExitStep P pid InsuranceModule.dispatch S [⟨0, by simp [cancelMetas]⟩] t)
      (own : (c.acctOrEmpty receipt).owner = pid) (hPidTok : pid ≠ splTokenProgId) :
      InsExitStep P pid core reg d fb caller stack linked .cancel c
        (commitTx c (cancelMetas receipt owner q) sg t)
  | request {c : Chain} {pool receipt owner mkt : Pubkey} {q : QueueShape} {sg : List Pubkey} {ix : ByteArray}
      {S : LocalTxSetup c (requestMetas pool receipt owner mkt q) sg ix pid} {t : SvmState}
      (step : ExitStep P pid InsuranceModule.dispatch S [⟨1, by simp [requestMetas]⟩] t)
      (own : (c.acctOrEmpty receipt).owner = pid) (hPidTok : pid ≠ splTokenProgId) :
      InsExitStep P pid core reg d fb caller stack linked .request c
        (commitTx c (requestMetas pool receipt owner mkt q) sg t)
  | tick {c : Chain} {slot : UInt64} (mono : c.slot.toNat ≤ slot.toNat) :
      InsExitStep P pid core reg d fb caller stack linked .tick c (advanceSlot c slot)
  | withdrawZero {c : Chain} {pool receipt owner dex mkt dest mint vault token cCore : Pubkey}
      {sg : List Pubkey} {ix : ByteArray} {w : WithdrawShape}
      (S : StrictInput.Prefix 10 c (withdrawMetas pool receipt owner dex mkt dest mint vault token cCore w) sg ix pid)
      (tag : byteArrayRead ix 0 = 2)
      (zero : ∀ v res fs₁ fs₂,
        (withdrawAction (poolOf c pool).kind).eval
          (withdrawInput c pid pool receipt owner dex mkt dest mint vault token cCore sg ix w) c.slot =
          .ok (v, res, fs₁, fs₂) → res.payout = 0)
      (hPidTok : pid ≠ splTokenProgId) :
      InsExitStep P pid core reg d fb caller stack linked .withdrawZero c
        (executeChainTxn c pid InsuranceModule.dispatch
          (withdrawMetas pool receipt owner dex mkt dest mint vault token cCore w) sg ix)
  | withdrawPaid {c : Chain} {pool receipt owner dex mkt dest mint vault token : Pubkey}
      {sg : List Pubkey} {ix : ByteArray} {w : WithdrawShape}
      (S : StrictInput.Prefix 10 c (withdrawMetas pool receipt owner dex mkt dest mint vault token core w) sg ix pid)
      (tag : byteArrayRead ix 0 = 2)
      (en : (withdrawLocalContract c pid pool receipt owner dex mkt dest mint vault token core sg ix w).Enabled
        (fun _ _ => False) ⟨pid, withdrawMetas pool receipt owner dex mkt dest mint vault token core w, sg⟩
        c.acctOrEmpty)
      (posPay : 0 < withdrawPayout c pool receipt mkt ix)
      (ledger : CoreLedger (bundle10 S) stack linked (withdrawPayout c pool receipt mkt ix))
      (cfg : Registered core reg fb caller stack)
      (member : pubkeyToBytes core ∈ linked)
      (hPidTok : pid ≠ splTokenProgId) :
      InsExitStep P pid core reg d fb caller stack linked .withdrawPaid c
        (executeChainTxn c pid
          (fun ptr s => InsuranceModule.dispatch ptr
            (swapCpi (linkedCore reg (d + 1) fb (caller :: stack) linked) linked s))
          (withdrawMetas pool receipt owner dex mkt dest mint vault token core w) sg ix)
  | close {c : Chain} {receipt owner : Pubkey} {q : QueueShape} {sg : List Pubkey} {ix : ByteArray}
      (S : StrictInput.Prefix 2 c (cancelMetas receipt owner q) sg ix pid)
      (tag : byteArrayRead ix 0 = 3)
      (hPidTok : pid ≠ splTokenProgId) :
      InsExitStep P pid core reg d fb caller stack linked .close c
        (executeChainTxn c pid InsuranceModule.dispatch (cancelMetas receipt owner q) sg ix)

/-- Inductive trace of committed insurance/buffer exit lifecycle steps. -/
inductive InsExitTrace (P : AgavePolicy) (pid core : Pubkey)
    (reg : ProgramRegistry) (d : Nat) (fb : VerifyCpiFullHandler)
    (caller : Pubkey) (stack : List Pubkey) (linked : List (List UInt8)) :
    List InsExitOp → Chain → Chain → Prop where
  | refl {c : Chain} : InsExitTrace P pid core reg d fb caller stack linked [] c c
  | step {ops : List InsExitOp} {op : InsExitOp} {c c1 c2 : Chain}
      (tr : InsExitTrace P pid core reg d fb caller stack linked ops c c1)
      (st : InsExitStep P pid core reg d fb caller stack linked op c1 c2) :
      InsExitTrace P pid core reg d fb caller stack linked (ops ++ [op]) c c2

private theorem commitTx_live {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey} {t : SvmState}
    (initial : LedgerFunds c) (k : Pubkey) (a : ChainAcct) (ha : (commitTx c ms sg t).accts k = some a) :
    a.lamports ≠ 0 := by
  cases hWr : metaIsWritable ms k with
  | false =>
    rw [commitTx_readOnly_eq c ms sg t hWr] at ha
    exact initial.live k a ha
  | true =>
    obtain ⟨j, hj, rfl, nd, eq⟩ := commitTx_writable_slot c ms sg t hWr
    dsimp only at eq
    rw [ha] at eq
    by_cases hZ : (readChainAcctFromSlot t ms[j].key (accPtr ACC_MEM_LO (txAccSpecs c ms sg) j)
        (c.acctOrEmpty ms[j].key).executable).lamports == 0
    · rw [ite_eq_left hZ] at eq
      cases eq
    · rw [ite_eq_right hZ] at eq
      cases eq
      exact fun h => hZ (beq_iff_eq.mpr h)

private theorem exitStep_single_acct_eq {P : AgavePolicy} {pid : Pubkey} {c : Chain}
    {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {S : LocalTxSetup c ms sg ix pid}
    {idx : Fin ms.length} {t : SvmState}
    (step : ExitStep P pid InsuranceModule.dispatch S [idx] t) (initial : LedgerFunds c)
    {k : Pubkey} (hne : k ≠ ms[idx].key) :
    (commitTx c ms sg t).accts k = c.accts k := by
  have hNotMem : k ∉ ConstructiveExitAuto.metaKeys ms [idx] := by
    simp only [ConstructiveExitAuto.metaKeys, List.map_cons, List.map_nil, List.mem_singleton]
    exact hne
  have hView : (commitTx c ms sg t).acctOrEmpty k = c.acctOrEmpty k := step.view k hNotMem
  cases hPre : c.accts k with
  | none =>
    cases hPost : (commitTx c ms sg t).accts k with
    | none => rfl
    | some a =>
      have hLam : a.lamports = 0 := by
        have hL := congrArg ChainAcct.lamports hView
        simpa [Chain.acctOrEmpty, hPre, hPost] using hL
      exact absurd hLam (commitTx_live initial k a hPost)
  | some a0 =>
    cases hPost : (commitTx c ms sg t).accts k with
    | none =>
      have hLam : 0 = a0.lamports := by
        have hL := congrArg ChainAcct.lamports hView
        simpa [Chain.acctOrEmpty, hPre, hPost] using hL
      exact absurd hLam.symm (initial.live k a0 hPre)
    | some a =>
      simp only [Chain.acctOrEmpty, hPre, hPost] at hView
      exact congrArg some hView

private theorem exitStep_preserves_ledgerFunds {P : AgavePolicy} {pid : Pubkey} {c : Chain}
    {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {S : LocalTxSetup c ms sg ix pid}
    {idx : Fin ms.length} {t : SvmState}
    (step : ExitStep P pid InsuranceModule.dispatch S [idx] t)
    (own : (c.acctOrEmpty ms[idx].key).owner = pid) (hPidTok : pid ≠ splTokenProgId)
    (initial : LedgerFunds c) :
    LedgerFunds (commitTx c ms sg t) := by
  refine ⟨fun k a ha => commitTx_live initial k a ha, fun k a ha hNat => ?_⟩
  by_cases hk : k = ms[idx].key
  · subst hk
    have hSh := step.shape ms[idx].key
    have hOwn : a.owner = pid := by
      have hA : (commitTx c ms sg t).acctOrEmpty ms[idx].key = a := by
        unfold Chain.acctOrEmpty
        rw [ha]
      exact (congrArg ChainAcct.owner hA).symm.trans (hSh.owner.trans own)
    exact absurd (hOwn.symm.trans hNat.1) hPidTok
  · rw [exitStep_single_acct_eq step initial hk] at ha
    exact initial.backed k a ha hNat

/-- Every `InsExitStep` preserves `LedgerFunds` with ZERO `CoreRely`. -/
theorem InsExitStep.preserves_ledgerFunds
    {P : AgavePolicy} {pid core : Pubkey}
    {reg : ProgramRegistry} {d : Nat} {fb : VerifyCpiFullHandler}
    {caller : Pubkey} {stack : List Pubkey} {linked : List (List UInt8)}
    {op : InsExitOp} {c c' : Chain}
    (st : InsExitStep P pid core reg d fb caller stack linked op c c')
    (initial : LedgerFunds c) :
    LedgerFunds c' := by
  cases st with
  | cancel step own hPidTok =>
    exact exitStep_preserves_ledgerFunds step own hPidTok initial
  | request step own hPidTok =>
    exact exitStep_preserves_ledgerFunds step own hPidTok initial
  | tick _ => exact ⟨initial.live, initial.backed⟩
  | withdrawZero S tag zero hPidTok =>
    exact withdraw_zero_ledger S tag zero hPidTok initial
  | withdrawPaid S tag en posPay ledger cfg member hPidTok =>
    exact (withdraw_cpi_settled (reg := reg) (d := d) (fb := fb) (linked := linked)
      (caller := caller) (stack := stack) S tag en posPay initial ledger cfg member hPidTok).2.2.2.2.2.2.2.2.2.2.1
  | close S tag hPidTok =>
    exact close_step_ledger S tag hPidTok initial

private theorem executeChainTxn_slot_eq (c : Chain) (pid : Pubkey) (prog : Ptr → SolanaM Unit)
    (ms : List TxAccMeta) (sg : List Pubkey) (ix : ByteArray) :
    (executeChainTxn c pid prog ms sg ix).slot = c.slot := by
  unfold executeChainTxn
  dsimp only
  split
  · rfl
  · rfl

/-- Every `InsExitStep` is slot-monotonic (`c.slot ≤ c'.slot`). -/
theorem InsExitStep.slot_mono
    {P : AgavePolicy} {pid core : Pubkey}
    {reg : ProgramRegistry} {d : Nat} {fb : VerifyCpiFullHandler}
    {caller : Pubkey} {stack : List Pubkey} {linked : List (List UInt8)}
    {op : InsExitOp} {c c' : Chain}
    (st : InsExitStep P pid core reg d fb caller stack linked op c c') :
    c.slot.toNat ≤ c'.slot.toNat := by
  cases st with
  | tick mono => exact mono
  | cancel | request => exact Nat.le_refl _
  | withdrawZero | withdrawPaid | close =>
    rw [executeChainTxn_slot_eq]
    exact Nat.le_refl _

/-- Every `InsExitTrace` preserves `LedgerFunds` end-to-end with ZERO `CoreRely`. -/
theorem InsExitTrace.preserves_ledgerFunds
    {P : AgavePolicy} {pid core : Pubkey}
    {reg : ProgramRegistry} {d : Nat} {fb : VerifyCpiFullHandler}
    {caller : Pubkey} {stack : List Pubkey} {linked : List (List UInt8)}
    {ops : List InsExitOp} {c c' : Chain}
    (tr : InsExitTrace P pid core reg d fb caller stack linked ops c c')
    (initial : LedgerFunds c) :
    LedgerFunds c' := by
  induction tr with
  | refl => exact initial
  | step _ st ih => exact st.preserves_ledgerFunds (ih initial)

/-- Every `InsExitTrace` is slot-monotonic (`c.slot ≤ c'.slot`). -/
theorem InsExitTrace.slot_mono
    {P : AgavePolicy} {pid core : Pubkey}
    {reg : ProgramRegistry} {d : Nat} {fb : VerifyCpiFullHandler}
    {caller : Pubkey} {stack : List Pubkey} {linked : List (List UInt8)}
    {ops : List InsExitOp} {c c' : Chain}
    (tr : InsExitTrace P pid core reg d fb caller stack linked ops c c') :
    c.slot.toNat ≤ c'.slot.toNat := by
  induction tr with
  | refl => exact Nat.le_refl _
  | step _ st ih => exact Nat.le_trans ih st.slot_mono

private theorem reapLedger_eq_self {c : Chain} (h : LedgerFunds c) : reapLedger c = c := by
  have hAccts : (reapLedger c).accts = c.accts := by
    funext k
    cases ha : c.accts k with
    | none =>
      cases hr : (reapLedger c).accts k with
      | none => rfl
      | some a =>
        have hS := (reapLedger_some (raw := c)).mp hr
        rw [ha] at hS
        cases hS.1
    | some a =>
      exact (reapLedger_some (raw := c)).mpr ⟨ha, h.live k a ha⟩
  cases c
  simp only [reapLedger] at hAccts ⊢
  congr

private theorem externalStep_of_outcome {w : TypedWorld} {pid : Pubkey} {a : Contract} {s : Scope}
    {c c' : Chain} {succ : Bool}
    (hProg : s.program = pid)
    (hSlot : c.slot.toNat ≤ c'.slot.toNat)
    (hOut : a.Outcome (fun _ _ => False) s c succ c'.accts)
    (hFor : ∀ foreignOwner, pid ≠ foreignOwner → a.Foreign foreignOwner pid)
    (hPidTok : pid ≠ splTokenProgId)
    (hFunded : LedgerFunds c) :
    AgaveExternalIxStep pid w.isOffCurve (· = w.vaultKey) w.allowedSigners c c' := by
  refine ⟨hSlot, fun k old hOld hOwnNe => ?_, fun targetProg k a' hTgtNe hPre hPost hOwnA' i hi => ?_,
    fun hEq => absurd hEq hPidTok⟩
  · exact hOut.keep_credit (hProg ▸ hFor old.owner hOwnNe.symm)
      (fun x _ r hr => hFunded.live x r hr) k old hOld rfl
  · have hProt := hOut.protects (hProg ▸ hFor targetProg hTgtNe.symm) (fun x _ r hr => hFunded.live x r hr)
    by_cases hEmp : a'.data = ByteArray.empty
    · have hZ : a'.data.size = 0 := hEmp ▸ rfl
      omega
    · obtain ⟨old, _, hOld, hEq⟩ := hProt.source k a' hPost hOwnA' hEmp
      rcases hPre with hNone | ⟨b, hb, hNe⟩
      · rw [hNone] at hOld
        cases hOld
      · have hEqB : old = b := Option.some.inj (hOld.symm.trans hb)
        have hOwnOld : old.owner = targetProg := by
          have := congrArg ChainAcct.owner hEq
          exact this.symm.trans hOwnA'
        exact absurd (hEqB ▸ hOwnOld) hNe

private theorem externalStep_of_exitStep {w : TypedWorld} {P : AgavePolicy} {pid : Pubkey} {c : Chain}
    {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {S : LocalTxSetup c ms sg ix pid}
    {idx : Fin ms.length} {t : SvmState}
    (step : ExitStep P pid InsuranceModule.dispatch S [idx] t) (initial : LedgerFunds c)
    (own : (c.acctOrEmpty ms[idx].key).owner = pid) (hPidTok : pid ≠ splTokenProgId) :
    AgaveExternalIxStep pid w.isOffCurve (· = w.vaultKey) w.allowedSigners c (commitTx c ms sg t) := by
  refine ⟨Nat.le_refl _, fun k old hOld hOwnNe => ?_, fun targetProg k a' hTgtNe hPre hPost hOwnA' _ _ => ?_,
    fun hEq => absurd hEq hPidTok⟩
  · have hNe : k ≠ ms[idx].key := by
      intro hEq
      subst hEq
      have hOldE : c.acctOrEmpty ms[idx].key = old := by
        unfold Chain.acctOrEmpty
        rw [hOld]
      have hOwnOld : old.owner = pid := (congrArg ChainAcct.owner hOldE).symm.trans own
      exact hOwnNe hOwnOld
    exact ⟨old.lamports, Nat.le_refl _, (exitStep_single_acct_eq step initial hNe).trans hOld⟩
  · have hNe : k ≠ ms[idx].key := by
      intro hEq
      subst hEq
      have hSh := step.shape ms[idx].key
      have hPostE : (commitTx c ms sg t).acctOrEmpty ms[idx].key = a' := by
        unfold Chain.acctOrEmpty
        rw [hPost]
      have hOwnPid : a'.owner = pid := (congrArg ChainAcct.owner hPostE).symm.trans (hSh.owner.trans own)
      exact hTgtNe (hOwnA'.symm.trans hOwnPid)
    rw [exitStep_single_acct_eq step initial hNe] at hPost
    rcases hPre with hNone | ⟨b, hb, hNeOwn⟩
    · rw [hNone] at hPost
      cases hPost
    · have hEqB : a' = b := Option.some.inj (hPost.symm.trans hb)
      exact absurd (hEqB ▸ hOwnA') hNeOwn

/-- Every local or reaping `InsExitStep` (`.cancel`, `.request`, `.tick`, `.withdrawZero`, AND Op 3
    `.close`!) lifts directly into `PromiseCoreCompiledBridge.LedgerTrace`, wiring `close_step_ledger`
    and all local exit transitions natively into `LedgerTrace`. -/
theorem InsExitStep.toLedgerTrace
    {w : TypedWorld} {P : AgavePolicy} {pid core : Pubkey}
    {reg : ProgramRegistry} {d : Nat} {fb : VerifyCpiFullHandler}
    {caller : Pubkey} {stack : List Pubkey} {linked : List (List UInt8)}
    {start c c' : Chain} {log : List StepRec} {op : InsExitOp}
    (tr : LedgerTrace w start log c) (initial : LedgerFunds start)
    (hPidCore : pid ≠ w.progId)
    (st : InsExitStep P pid core reg d fb caller stack linked op c c')
    (hNonPaid : op ≠ .withdrawPaid) :
    LedgerTrace w start (log ++ [⟨.idle, c, c'⟩]) c' := by
  have hFunded : LedgerFunds c := (tr.typed initial).1
  have hFunded' : LedgerFunds c' := st.preserves_ledgerFunds hFunded
  have hReap : reapLedger c' = c' := reapLedger_eq_self hFunded'
  cases st with
  | cancel step own hPidTok =>
    rw [← hReap]
    exact LedgerTrace.external tr hPidCore (externalStep_of_exitStep step hFunded own hPidTok)
      (fun h => absurd h hPidTok)
  | request step own hPidTok =>
    rw [← hReap]
    exact LedgerTrace.external tr hPidCore (externalStep_of_exitStep step hFunded own hPidTok)
      (fun h => absurd h hPidTok)
  | tick _ =>
    exact LedgerTrace.idle tr rfl
  | withdrawZero S tag zero hPidTok =>
    rw [← hReap]
    exact LedgerTrace.external tr hPidCore
      (externalStep_of_outcome rfl (executeChainTxn_slot_eq .. ▸ Nat.le_refl _)
        (withdraw_zero_refines S tag zero)
        (fun _ hne => Query.CpiUpdate2.localModel_foreign _ _ _ hne) hPidTok hFunded)
      (fun h => absurd h hPidTok)
  | withdrawPaid =>
    exact absurd rfl hNonPaid
  | close S tag hPidTok =>
    rw [← hReap]
    exact LedgerTrace.external tr hPidCore
      (externalStep_of_outcome rfl (executeChainTxn_slot_eq .. ▸ Nat.le_refl _)
        (close_refines S tag)
        (fun _ hne => Query.Close.foreign _ _ _ hne) hPidTok hFunded)
      (fun h => absurd h hPidTok)

/-- Any `InsExitTrace` whose steps are all local/reaping lifts directly into
    `PromiseCoreCompiledBridge.LedgerTrace` step-by-step. -/
theorem InsExitTrace.toLedgerTrace
    {w : TypedWorld} {P : AgavePolicy} {pid core : Pubkey}
    {reg : ProgramRegistry} {d : Nat} {fb : VerifyCpiFullHandler}
    {caller : Pubkey} {stack : List Pubkey} {linked : List (List UInt8)}
    {start c c' : Chain} {log : List StepRec} {ops : List InsExitOp}
    (tr0 : LedgerTrace w start log c) (initial : LedgerFunds start)
    (hPidCore : pid ≠ w.progId)
    (tr : InsExitTrace P pid core reg d fb caller stack linked ops c c')
    (hNonPaid : ∀ op ∈ ops, op ≠ .withdrawPaid) :
    ∃ ext, LedgerTrace w start (log ++ ext) c' ∧ ext.length = ops.length := by
  induction tr with
  | refl => exact ⟨[], by simp [tr0], rfl⟩
  | @step ops' op c1 c2 c3 trPrev st ih =>
    have hNonPrev : ∀ o ∈ ops', o ≠ .withdrawPaid := fun o ho => hNonPaid o (List.mem_append_left _ ho)
    obtain ⟨ext, hLt, hLen⟩ := ih tr0 hNonPrev
    have hOp : op ≠ .withdrawPaid := hNonPaid op (List.mem_append_right _ (List.mem_singleton_self _))
    have hNext := st.toLedgerTrace hLt initial hPidCore hOp
    refine ⟨ext ++ [⟨.idle, c2, c3⟩], ?_, by simp [hLen]⟩
    simpa [List.append_assoc] using hNext

private theorem patch_u32_disjoint {ba : ByteArray} {o32 o64 : Nat} {v : UInt64}
    (hfit : o32 + 4 ≤ ba.size) (hdisj : o32 + 4 ≤ o64 ∨ o64 + 8 ≤ o32) :
    byteArrayReadU32 (patch ba o64 (u64ToLeBytes v)) o32 = byteArrayReadU32 ba o32 := by
  have hb (k : Nat) (hk : k < 4) :
      byteArrayRead (patch ba o64 (u64ToLeBytes v)) (o32 + k) = byteArrayRead ba (o32 + k) := by
    have hi : o32 + k < ba.size := by omega
    rw [patch_byte hi]
    rcases hdisj with hlt | hgt
    · rw [ite_eq_right (by omega)]
      simp [byteArrayRead, hi]
    · have hnone : (u64ToLeBytes v)[o32 + k - o64]? = none :=
        List.getElem?_eq_none (by
          change 8 ≤ o32 + k - o64
          omega)
      rw [ite_eq_left (by omega), hnone, Option.getD_none]
      simp [byteArrayRead, hi]
  unfold byteArrayReadU32
  have h0 := hb 0 (by decide)
  have h1 := hb 1 (by decide)
  have h2 := hb 2 (by decide)
  have h3 := hb 3 (by decide)
  simp only [Nat.add_zero] at h0
  rw [h0, h1, h2, h3]

private theorem patch_u64_disj {ba : ByteArray} {o1 o2 : Nat} {v : UInt64}
    (hfit : o1 + 8 ≤ ba.size) (hdisj : o1 + 8 ≤ o2 ∨ o2 + 8 ≤ o1) :
    byteArrayReadU64 (patch ba o2 (u64ToLeBytes v)) o1 = byteArrayReadU64 ba o1 := by
  unfold byteArrayReadU64
  rw [patch_u32_disjoint (by omega) (by omega), patch_u32_disjoint (by omega) (by omega)]

private theorem patch_pk_disjoint {ba : ByteArray} {opk o64 : Nat} {v : UInt64}
    (hfit : opk + 32 ≤ ba.size) (hdisj : opk + 32 ≤ o64 ∨ o64 + 8 ≤ opk) :
    byteArrayReadPubkey (patch ba o64 (u64ToLeBytes v)) opk = byteArrayReadPubkey ba opk := by
  unfold byteArrayReadPubkey
  rw [patch_u64_disj (by omega) (by omega), patch_u64_disj (by omega) (by omega),
    patch_u64_disj (by omega) (by omega), patch_u64_disj (by omega) (by omega)]

private theorem words_other_rec (x y : Pubkey) (ws : Contract.Words) (db : AccountDb) (hne : y ≠ x) :
    (Contract.words x ws).apply db y = db y := by
  induction ws generalizing db with
  | nil => rfl
  | cons _ _ ih =>
    simp only [Contract.words, Contract.apply]
    rw [ih]
    simp only [hne, ↓reduceIte]

private theorem paid_withdraw_and_close_step
    {P : AgavePolicy} {c cMature : Chain}
    {pid core pool receipt owner dex mkt dest mint vault token : Pubkey}
    {reg : ProgramRegistry} {d : Nat} {fb : VerifyCpiFullHandler} {linked : List (List UInt8)}
    {caller : Pubkey} {stack : List Pubkey} {sg : List Pubkey} {ixW : ByteArray} {w : WithdrawShape}
    {ixR : ByteArray} {ops : List InsExitOp}
    (hTrPrev : InsExitTrace P pid core reg d fb caller stack linked ops c cMature)
    (hFundedM : LedgerFunds cMature)
    (hPendPos : 0 < (recOf cMature receipt).pending)
    (hPendEq : (recOf cMature receipt).pending = ixReq ixR)
    (hShEq : (recOf cMature receipt).shares = (recOf c receipt).shares)
    (hMatureSlot : (recOf cMature receipt).unlock ≤ cMature.slot)
    (hPidTok : pid ≠ splTokenProgId)
    (SW : StrictInput.Prefix 10 cMature
      (withdrawMetas pool receipt owner dex mkt dest mint vault token core w) sg ixW pid)
    (tagW : byteArrayRead ixW 0 = 2)
    (base : WithdrawBase cMature
      (withdrawMetas pool receipt owner dex mkt dest mint vault token core w) sg ixW
      pid pool receipt owner dex mkt dest mint vault token core)
    (hBurnLeReq : ixReq ixW ≤ ixReq ixR)
    (hFullBurn : ixReq ixW = (recOf c receipt).shares)
    (hPayPos : 0 < withdrawPayout cMature pool receipt mkt ixW)
    (wDex : metaIsWritable (withdrawMetas pool receipt owner dex mkt dest mint vault token core w) dex = true)
    (wMkt : metaIsWritable (withdrawMetas pool receipt owner dex mkt dest mint vault token core w) mkt = true)
    (wDest : metaIsWritable (withdrawMetas pool receipt owner dex mkt dest mint vault token core w) dest = true)
    (wVault : metaIsWritable (withdrawMetas pool receipt owner dex mkt dest mint vault token core w) vault = true)
    (ledger : CoreLedger (bundle10 SW) stack linked (withdrawPayout cMature pool receipt mkt ixW))
    (cfg : Registered core reg fb caller stack)
    (member : pubkeyToBytes core ∈ linked) :
    let wm := withdrawMetas pool receipt owner dex mkt dest mint vault token core w
    let pay := withdrawPayout cMature pool receipt mkt ixW
    let runtime := linkedCore reg (d + 1) fb (caller :: stack) linked
    let prog : Ptr → SolanaM Unit := fun ptr s => InsuranceModule.dispatch ptr (swapCpi runtime linked s)
    let cPaid := executeChainTxn cMature pid prog wm sg ixW
    let bkt := PromiseCoreDebitFwd.bucket (poolOf cMature pool).kind
    InsExitTrace P pid core reg d fb caller stack linked (ops ++ [.withdrawPaid]) c cPaid ∧
    (poolOf cPaid pool).totalShares = (poolOf cMature pool).totalShares - ixReq ixW ∧
    (recOf cPaid receipt).shares = 0 ∧
    byteArrayReadU64 (cPaid.acctOrEmpty mkt).data bkt.cash.toNat =
      byteArrayReadU64 (cMature.acctOrEmpty mkt).data bkt.cash.toNat - pay ∧
    byteArrayReadU64 (cPaid.acctOrEmpty dex).data bkt.total.toNat =
      byteArrayReadU64 (cMature.acctOrEmpty dex).data bkt.total.toNat - pay ∧
    byteArrayReadU64 (cPaid.acctOrEmpty dex).data Dex.vaultBalanceOff.toNat =
      byteArrayReadU64 (cMature.acctOrEmpty dex).data Dex.vaultBalanceOff.toNat - pay ∧
    (cPaid.acctOrEmpty vault).splAmount = (cMature.acctOrEmpty vault).splAmount - pay ∧
    (cPaid.acctOrEmpty dest).splAmount = (cMature.acctOrEmpty dest).splAmount + pay ∧
    (cPaid.acctOrEmpty dest).splAmount.toNat = (cMature.acctOrEmpty dest).splAmount.toNat + pay.toNat ∧
    LedgerFunds cPaid ∧
    (∀ foreignOwner, pid ≠ foreignOwner → core ≠ foreignOwner → splTokenProgId ≠ foreignOwner →
      Contract.Protects foreignOwner cMature cPaid.accts) ∧
    ∀ {qClose : QueueShape} {sgC : List Pubkey} {ixC : ByteArray}
      (SC : StrictInput.Prefix 2 cPaid (cancelMetas receipt owner qClose) sgC ixC pid),
      byteArrayRead ixC 0 = 3 → 1 ≤ ixC.size → receipt ≠ owner →
      metaIsWritable (cancelMetas receipt owner qClose) receipt = true →
      metaIsWritable (cancelMetas receipt owner qClose) owner = true →
      owner ∈ sgC →
      (cPaid.acctOrEmpty owner).lamports.toNat + (cMature.acctOrEmpty receipt).lamports.toNat < 2 ^ 64 →
      let cClose := executeChainTxn cPaid pid InsuranceModule.dispatch (cancelMetas receipt owner qClose) sgC ixC
      InsExitTrace P pid core reg d fb caller stack linked (ops ++ [.withdrawPaid, .close]) c cClose ∧
      Contract.succeeded (InsuranceModule.dispatch ACC_MEM_LO SC.slots.sPre) = true ∧
      cClose.accts receipt = none ∧
      cClose.accts owner = some { cPaid.acctOrEmpty owner with
        lamports := (cPaid.acctOrEmpty owner).lamports + (cMature.acctOrEmpty receipt).lamports } ∧
      LedgerFunds cClose := by
  intro wm pay runtime prog cPaid bkt
  have hD := distinct10_of_prefix SW
  have hBurnLePend : ixReq ixW ≤ (recOf cMature receipt).pending := hPendEq.symm ▸ hBurnLeReq
  have hBurnLeSh : ixReq ixW ≤ (recOf cMature receipt).shares := by
    rw [hShEq, hFullBurn]
    exact UInt64.le_refl _
  have hEn : (withdrawLocalContract cMature pid pool receipt owner dex mkt dest mint vault token core sg ixW w).Enabled
      (fun _ _ => False) ⟨pid, wm, sg⟩ cMature.acctOrEmpty :=
    (withdraw_enabled SW).mpr ⟨base, hD.pr, hBurnLeSh,
      fun _ => ⟨hPendPos, hBurnLePend, hMatureSlot⟩,
      fun _ => ⟨wDex, wMkt, wDest, wVault, Or.inl ledger.tokenProg⟩⟩
  have hSet := withdraw_cpi_settled (reg := reg) (d := d) (fb := fb) (linked := linked)
    (caller := caller) (stack := stack) SW tagW hEn hPayPos hFundedM ledger cfg member hPidTok
  obtain ⟨_, hAcctsPaid, hPoolSh, hRecSh, hMktCash, hDexTot, hDexVb, hVAmt, hDAmt, hDAmtNat,
    hFundedPaid, hProt⟩ := hSet
  have hStep4 : InsExitStep P pid core reg d fb caller stack linked .withdrawPaid cMature cPaid :=
    .withdrawPaid SW tagW hEn hPayPos ledger cfg member hPidTok
  have hTr4 : InsExitTrace P pid core reg d fb caller stack linked (ops ++ [.withdrawPaid]) c cPaid :=
    hTrPrev.step hStep4
  have hRecShZero : (recOf cPaid receipt).shares = 0 := by
    rw [hRecSh, hShEq, hFullBurn, UInt64.sub_self]
  have hFullRecEq :
      (withdrawFullContract cMature pid pool receipt owner dex mkt dest mint vault token core sg ixW w).apply
        cMature.acctOrEmpty receipt =
      (withdrawLocalContract cMature pid pool receipt owner dex mkt dest mint vault token core sg ixW w).apply
        cMature.acctOrEmpty receipt := by
    simp only [withdrawFullContract, coreWithdrawBody, Contract.splTransfer, Contract.apply,
      show receipt ≠ dest from hD.dst1.symm, show receipt ≠ vault from hD.v1.symm, ↓reduceIte]
    rw [words_other_rec dex receipt _ _ hD.d1.symm, words_other_rec mkt receipt _ _ hD.m1.symm]
  obtain ⟨r, hEv⟩ := (Query.CpiUpdate2.localModel_enabled (withdrawAction (poolOf cMature pool).kind)
    (withdraw_layout _) (c := cMature) (ms := wm) (sg := sg) (ix := ixW) (pid := pid)
    (withdrawIndex w) cMature.slot).mp hEn
  rw [((withdraw_eval_ok_iff SW r).mp hEv).2] at hEv
  have hLocRec :
      (withdrawLocalContract cMature pid pool receipt owner dex mkt dest mint vault token core sg ixW w).apply
        cMature.acctOrEmpty receipt =
      (Contract.words receipt (withdrawReceiptWrites
        (withdrawReadOf cMature pool receipt dex mkt dest vault token ixW wm) cMature.slot
        (withdrawPlanOf cMature pool receipt dex mkt dest vault token ixW wm)).words).apply
          cMature.acctOrEmpty receipt := by
    unfold withdrawLocalContract Query.CpiUpdate2.localModel
    rw [hEv]
    simp only [Query.CpiUpdate2.localContract, Contract.apply,
      show (withdrawInput cMature pid pool receipt owner dex mkt dest mint vault token core sg ixW w).key
        (withdrawAction (poolOf cMature pool).kind).first = pool from rfl,
      show (withdrawInput cMature pid pool receipt owner dex mkt dest mint vault token core sg ixW w).key
        (withdrawAction (poolOf cMature pool).kind).second = receipt from rfl]
    let rw1 := (withdrawReceiptWrites
      (withdrawReadOf cMature pool receipt dex mkt dest vault token ixW wm) cMature.slot
      (withdrawPlanOf cMature pool receipt dex mkt dest vault token ixW wm)).words
    let pw1 := (withdrawPoolWrites
      (withdrawReadOf cMature pool receipt dex mkt dest vault token ixW wm) cMature.slot
      (withdrawPlanOf cMature pool receipt dex mkt dest vault token ixW wm)).words
    have hP0 : (Contract.words pool pw1).apply cMature.acctOrEmpty receipt = cMature.acctOrEmpty receipt :=
      words_other_rec pool receipt pw1 cMature.acctOrEmpty hD.pr.symm
    have hEqA : ∀ (ws1 : Contract.Words) (db1 db2 : AccountDb), db1 receipt = db2 receipt →
        (Contract.words receipt ws1).apply db1 receipt = (Contract.words receipt ws1).apply db2 receipt := by
      intro ws1
      induction ws1 with
      | nil =>
        intro _ _ h
        exact h
      | cons w1 rest ih =>
        intro db1 db2 h
        simp only [Contract.words, Contract.apply]
        apply ih
        simp only [↓reduceIte, h]
    exact hEqA rw1 _ _ hP0
  have hRecLive : (cMature.acctOrEmpty receipt).lamports ≠ 0 :=
    live_of_data_pos hFundedM (by
      rw [base.recSize]
      decide)
  have hLamPaid :
      ((withdrawFullContract cMature pid pool receipt owner dex mkt dest mint vault token core sg ixW w).apply
        cMature.acctOrEmpty receipt).lamports = (cMature.acctOrEmpty receipt).lamports := by
    rw [hFullRecEq, hLocRec]
    exact words_lamports ..
  have hPaidRec : cPaid.acctOrEmpty receipt =
      (withdrawLocalContract cMature pid pool receipt owner dex mkt dest mint vault token core sg ixW w).apply
        cMature.acctOrEmpty receipt := by
    have hLive1 :
        ((withdrawFullContract cMature pid pool receipt owner dex mkt dest mint vault token core sg ixW w).apply
          cMature.acctOrEmpty receipt).lamports ≠ 0 := hLamPaid.symm ▸ hRecLive
    have hEq1 : cPaid.acctOrEmpty receipt =
        (withdrawFullContract cMature pid pool receipt owner dex mkt dest mint vault token core sg ixW w).apply
          cMature.acctOrEmpty receipt := by
      dsimp only [cPaid, prog, runtime, wm]
      simp only [Chain.acctOrEmpty, hAcctsPaid, Contract.commit, base.wrRec, ↓reduceIte, beq_iff_eq, hLive1]
    exact hEq1.trans hFullRecEq
  have hRecLamPaid : (cPaid.acctOrEmpty receipt).lamports = (cMature.acctOrEmpty receipt).lamports := by
    rw [hPaidRec, hLocRec]
    exact words_lamports ..
  have hRecOwnPaid : (cPaid.acctOrEmpty receipt).owner = pid := by
    rw [hPaidRec, (Contract.metadata _ _ _).2.1]
    exact base.recOwner
  have hRecSzPaid : (cPaid.acctOrEmpty receipt).data.size = InsReceipt.size.toNat := by
    rw [hPaidRec, (Contract.metadata _ _ _).2.2.2]
    exact base.recSize
  let pl := withdrawPlanOf cMature pool receipt dex mkt dest vault token ixW wm
  have hRecW : (withdrawReceiptWrites
      (withdrawReadOf cMature pool receipt dex mkt dest vault token ixW wm) cMature.slot pl).words =
      [(InsRecOff.shares, pl.newRecSh), (InsRecOff.minShares, pl.newMin),
       (InsRecOff.pendingWithdrawShares, pl.newPending), (InsRecOff.withdrawRequestSlot, pl.newReqSlot),
       (InsRecOff.withdrawUnlockSlot, pl.newUnlock), (InsRecOff.exitCapPayout, pl.newCap)] := rfl
  have hPaidRecData : (cPaid.acctOrEmpty receipt).data =
      patch (patch (patch (patch (patch (patch (cMature.acctOrEmpty receipt).data
        InsRecOff.shares.toNat (u64ToLeBytes pl.newRecSh))
        InsRecOff.minShares.toNat (u64ToLeBytes pl.newMin))
        InsRecOff.pendingWithdrawShares.toNat (u64ToLeBytes pl.newPending))
        InsRecOff.withdrawRequestSlot.toNat (u64ToLeBytes pl.newReqSlot))
        InsRecOff.withdrawUnlockSlot.toNat (u64ToLeBytes pl.newUnlock))
        InsRecOff.exitCapPayout.toNat (u64ToLeBytes pl.newCap) := by
    rw [hPaidRec, hLocRec, hRecW]
    simp only [Contract.words, Contract.apply, ↓reduceIte]
  have hSzPatch (ba : ByteArray) (off : Nat) (v : UInt64) : (patch ba off (u64ToLeBytes v)).size = ba.size :=
    patch_size ..
  have hFitMag {ba : ByteArray} (hB : ba.size = InsReceipt.size.toNat) : InsRecOff.magic.toNat + 4 ≤ ba.size := by
    rw [hB]
    decide
  have hFitOwn {ba : ByteArray} (hB : ba.size = InsReceipt.size.toNat) : InsRecOff.owner.toNat + 32 ≤ ba.size := by
    rw [hB]
    decide
  have hMagPaid : byteArrayReadU32 (cPaid.acctOrEmpty receipt).data InsRecOff.magic.toNat = MAGIC_INS_RECPT := by
    rw [hPaidRecData]
    rw [patch_u32_disjoint (hFitMag (by simp only [hSzPatch, base.recSize])) (by decide),
      patch_u32_disjoint (hFitMag (by simp only [hSzPatch, base.recSize])) (by decide),
      patch_u32_disjoint (hFitMag (by simp only [hSzPatch, base.recSize])) (by decide),
      patch_u32_disjoint (hFitMag (by simp only [hSzPatch, base.recSize])) (by decide),
      patch_u32_disjoint (hFitMag (by simp only [hSzPatch, base.recSize])) (by decide),
      patch_u32_disjoint (hFitMag base.recSize) (by decide)]
    exact base.recMagic
  have hROwnPaid : byteArrayReadPubkey (cPaid.acctOrEmpty receipt).data InsRecOff.owner.toNat = owner := by
    rw [hPaidRecData]
    rw [patch_pk_disjoint (hFitOwn (by simp only [hSzPatch, base.recSize])) (by decide),
      patch_pk_disjoint (hFitOwn (by simp only [hSzPatch, base.recSize])) (by decide),
      patch_pk_disjoint (hFitOwn (by simp only [hSzPatch, base.recSize])) (by decide),
      patch_pk_disjoint (hFitOwn (by simp only [hSzPatch, base.recSize])) (by decide),
      patch_pk_disjoint (hFitOwn (by simp only [hSzPatch, base.recSize])) (by decide),
      patch_pk_disjoint (hFitOwn base.recSize) (by decide)]
    exact base.recAuth
  refine ⟨hTr4, hPoolSh, hRecShZero, hMktCash, hDexTot, hDexVb, hVAmt, hDAmt, hDAmtNat, hFundedPaid, hProt, ?_⟩
  intro qClose sgC ixC SC tagC hLenC hNeRO hWrRC hWrOC hAuthC hNoOvC
  have hCloseOk : ∃ fs, closeAction.eval (closeInput cPaid pid receipt owner sgC ixC qClose) 0 = .ok fs := by
    refine ⟨closeWrites.words, ?_⟩
    unfold Query.Close.eval closeAction
    have hNotLt : ¬ ixC.size < (1 : UInt64).toNat := Nat.not_lt.mpr hLenC
    have hNotLt' : ¬ (closeInput cPaid pid receipt owner sgC ixC qClose).ix.size < (1 : UInt64).toNat := hNotLt
    simp only [hNotLt', ↓reduceIte, Bind.bind, Except.bind, Pure.pure, Except.pure]
    have hReadOk : closeQuery.eval (closeInput cPaid pid receipt owner sgC ixC qClose) = .ok () := by
      have hSzU : UInt64.ofNat (cPaid.acctOrEmpty receipt).data.size = InsRecOff.size := by
        rw [hRecSzPaid]
        decide
      have hWrRC' : metaIsWritable
          ({ key := receipt, isWritable := qClose.receipt } ::
           { key := owner, isWritable := qClose.owner } :: qClose.extra) receipt = true := hWrRC
      have hWrOC' : metaIsWritable
          ({ key := receipt, isWritable := qClose.receipt } ::
           { key := owner, isWritable := qClose.owner } :: qClose.extra) owner = true := hWrOC
      have hShPaid : byteArrayReadU64 (cPaid.acctOrEmpty receipt).data InsRecOff.shares.toNat = 0 := hRecShZero
      simp only [closeQuery, Query.check, Query.same, Query.writable, Query.signer, Query.size,
        Query.tag, Query.word, Query.Key.get, Bind.bind, Query.bind,
        Except.bind, closeInput, Query.inputs, cancelMetas, closeIndex,
        List.getElem_cons_zero, List.getElem_cons_succ,
        hNeRO, hWrRC', hWrOC', hAuthC, hRecOwnPaid, hSzU, hMagPaid, hROwnPaid, hShPaid,
        decide_false, decide_true, Bool.not_false, beq_self_eq_true, ↓reduceIte]
    rw [hReadOk]
    have hSumLt : ((closeInput cPaid pid receipt owner sgC ixC qClose).acct ClosePos.owner).lamports.toNat +
        ((closeInput cPaid pid receipt owner sgC ixC qClose).acct ClosePos.receipt).lamports.toNat < 2 ^ 64 := by
      simp only [closeInput, Query.inputs, cancelMetas, closeIndex,
        List.getElem_cons_zero, List.getElem_cons_succ, hRecLamPaid]
      exact hNoOvC
    simp only [hSumLt, ↓reduceIte]
  have hLiveOC : (cPaid.acctOrEmpty owner).lamports + (cMature.acctOrEmpty receipt).lamports ≠ 0 := by
    intro hZ
    have hToNat : ((cPaid.acctOrEmpty owner).lamports + (cMature.acctOrEmpty receipt).lamports).toNat = 0 :=
      congrArg UInt64.toNat hZ
    rw [UInt64.toNat_add, Nat.mod_eq_of_lt hNoOvC] at hToNat
    have hR0 : (cMature.acctOrEmpty receipt).lamports.toNat = 0 := by omega
    apply hRecLive
    rw [← UInt64.ofNat_toNat (x := (cMature.acctOrEmpty receipt).lamports), hR0]
    rfl
  have outC := close_refines SC tagC
  have enC : (closeContract cPaid pid receipt owner sgC ixC qClose).Enabled (fun _ _ => False)
      ⟨pid, cancelMetas receipt owner qClose, sgC⟩ cPaid.acctOrEmpty :=
    (Query.Close.enabled closeAction close_layout (c := cPaid) (ms := cancelMetas receipt owner qClose)
      (sg := sgC) (ix := ixC) (pid := pid) (closeIndex qClose) 0).mpr hCloseOk
  have hSuccC : Contract.succeeded (InsuranceModule.dispatch ACC_MEM_LO SC.slots.sPre) = true := outC.1.mpr enC
  have hReapC := close_step_reaped SC tagC hCloseOk
  have hRentC := close_rent_reclaimed SC tagC hCloseOk (hRecLamPaid.symm ▸ hLiveOC)
  rw [hRecLamPaid] at hRentC
  have hStep5 : InsExitStep P pid core reg d fb caller stack linked .close cPaid
      (executeChainTxn cPaid pid InsuranceModule.dispatch (cancelMetas receipt owner qClose) sgC ixC) :=
    .close SC tagC hPidTok
  have hTr5 : InsExitTrace P pid core reg d fb caller stack linked (ops ++ [.withdrawPaid, .close]) c
      (executeChainTxn cPaid pid InsuranceModule.dispatch (cancelMetas receipt owner qClose) sgC ixC) := by
    simpa [List.append_assoc] using hTr4.step hStep5
  have hFundedClose : LedgerFunds
      (executeChainTxn cPaid pid InsuranceModule.dispatch (cancelMetas receipt owner qClose) sgC ixC) :=
    hStep5.preserves_ledgerFunds hFundedPaid
  exact ⟨hTr5, hSuccC, hReapC, hRentC, hFundedClose⟩

/-- Receipt snapshot cleared by Op 5 (`CancelWithdraw`) and immediately re-queued by Op 4
    (`RequestWithdraw`) in the same slot. -/
def cancelRerequestTicket (c : Chain) (pool receipt mkt : Pubkey) (ixReq0 : ByteArray) : InsReceipt :=
  requested c pool mkt ixReq0 { recOf c receipt with
    pending := 0, unlock := 0, requestSlot := 0, exitCap := 0, startSlot := c.slot }

/-- **Composed `#232` Full 4-Op Exit Lifecycle on `InsExitTrace` (`cancel → request → tick → withdraw → close`):**
    Executes Op 5 (`CancelWithdraw`), Op 4 (`RequestWithdraw`), slot advance to `unlock`,
    full-burn positive-payout Op 2 (`Withdraw` via `withdraw_cpi_settled` with ZERO `CoreRely`),
    and Op 3 (`CloseReceipt` via `close_step_reaped` + `close_rent_reclaimed` + `close_step_ledger`),
    yielding one committed `InsExitTrace` preserving `LedgerFunds` end-to-end, all 4 withdrawal
    settlement effects, receipt reaping to `none`, and full rent reclamation to `owner`. -/
theorem cancel_request_withdraw_close_trace
    {P : AgavePolicy} {c : Chain} {sg1 : List Pubkey} {ixCancel ixReq0 : ByteArray}
    {pid core pool receipt owner dex mkt dest mint vault token : Pubkey}
    {reg : ProgramRegistry} {d : Nat} {fb : VerifyCpiFullHandler} {linked : List (List UInt8)}
    {caller : Pubkey} {stack : List Pubkey}
    {qCancel qReq : QueueShape}
    (S1 : LocalTxSetup c (cancelMetas receipt owner qCancel) sg1 ixCancel pid)
    (S2 : LocalTxSetup c (requestMetas pool receipt owner mkt qReq) sg1 ixReq0 pid)
    (fc : Funded c (cancelMetas receipt owner qCancel))
    (fr : Funded c (requestMetas pool receipt owner mkt qReq))
    (signed : P.Signed sg1) (auth : owner ∈ sg1) (tagCancel : byteArrayRead ixCancel 0 = 5)
    (R : RequestReady c pid pool receipt owner mkt ixReq0)
    (hPidTok : pid ≠ splTokenProgId) (initial : LedgerFunds c)
    (wc : qCancel.receipt = true) (wr : qReq.receipt = true) :
    ∃ (cReq cMature : Chain),
      InsExitTrace P pid core reg d fb caller stack linked [.cancel, .request, .tick] c cMature ∧
      cMature = advanceSlot cReq (cancelRerequestTicket c pool receipt mkt ixReq0).unlock ∧
      c.slot.toNat ≤ cMature.slot.toNat ∧
      recOf cMature receipt = cancelRerequestTicket c pool receipt mkt ixReq0 ∧
      LedgerFunds cMature ∧
      ∀ {sgW : List Pubkey} {ixW : ByteArray} {w : WithdrawShape}
        (SW : StrictInput.Prefix 10 cMature
          (withdrawMetas pool receipt owner dex mkt dest mint vault token core w) sgW ixW pid),
        let wm := withdrawMetas pool receipt owner dex mkt dest mint vault token core w
        let pay := withdrawPayout cMature pool receipt mkt ixW
        let prog : Ptr → SolanaM Unit := fun ptr s =>
          InsuranceModule.dispatch ptr (swapCpi (linkedCore reg (d + 1) fb (caller :: stack) linked) linked s)
        let cPaid := executeChainTxn cMature pid prog wm sgW ixW
        let bkt := PromiseCoreDebitFwd.bucket (poolOf cMature pool).kind
        byteArrayRead ixW 0 = 2 →
        WithdrawBase cMature wm sgW ixW pid pool receipt owner dex mkt dest mint vault token core →
        ixReq ixW ≤ ixReq ixReq0 →
        ixReq ixW = (recOf c receipt).shares →
        0 < pay →
        metaIsWritable wm dex = true → metaIsWritable wm mkt = true →
        metaIsWritable wm dest = true → metaIsWritable wm vault = true →
        CoreLedger (bundle10 SW) stack linked pay →
        Registered core reg fb caller stack → pubkeyToBytes core ∈ linked →
        InsExitTrace P pid core reg d fb caller stack linked
          [.cancel, .request, .tick, .withdrawPaid] c cPaid ∧
        (poolOf cPaid pool).totalShares = (poolOf cMature pool).totalShares - ixReq ixW ∧
        (recOf cPaid receipt).shares = 0 ∧
        byteArrayReadU64 (cPaid.acctOrEmpty mkt).data bkt.cash.toNat =
          byteArrayReadU64 (cMature.acctOrEmpty mkt).data bkt.cash.toNat - pay ∧
        byteArrayReadU64 (cPaid.acctOrEmpty dex).data bkt.total.toNat =
          byteArrayReadU64 (cMature.acctOrEmpty dex).data bkt.total.toNat - pay ∧
        byteArrayReadU64 (cPaid.acctOrEmpty dex).data Dex.vaultBalanceOff.toNat =
          byteArrayReadU64 (cMature.acctOrEmpty dex).data Dex.vaultBalanceOff.toNat - pay ∧
        (cPaid.acctOrEmpty vault).splAmount = (cMature.acctOrEmpty vault).splAmount - pay ∧
        (cPaid.acctOrEmpty dest).splAmount = (cMature.acctOrEmpty dest).splAmount + pay ∧
        (cPaid.acctOrEmpty dest).splAmount.toNat = (cMature.acctOrEmpty dest).splAmount.toNat + pay.toNat ∧
        LedgerFunds cPaid ∧
        (∀ foreignOwner, pid ≠ foreignOwner → core ≠ foreignOwner → splTokenProgId ≠ foreignOwner →
          Contract.Protects foreignOwner cMature cPaid.accts) ∧
        ∀ {qClose : QueueShape} {sgC : List Pubkey} {ixC : ByteArray}
          (SC : StrictInput.Prefix 2 cPaid (cancelMetas receipt owner qClose) sgC ixC pid),
          byteArrayRead ixC 0 = 3 → 1 ≤ ixC.size → receipt ≠ owner →
          metaIsWritable (cancelMetas receipt owner qClose) receipt = true →
          metaIsWritable (cancelMetas receipt owner qClose) owner = true →
          owner ∈ sgC →
          (cPaid.acctOrEmpty owner).lamports.toNat + (cMature.acctOrEmpty receipt).lamports.toNat < 2 ^ 64 →
          let cClose := executeChainTxn cPaid pid InsuranceModule.dispatch (cancelMetas receipt owner qClose) sgC ixC
          InsExitTrace P pid core reg d fb caller stack linked
            [.cancel, .request, .tick, .withdrawPaid, .close] c cClose ∧
          Contract.succeeded (InsuranceModule.dispatch ACC_MEM_LO SC.slots.sPre) = true ∧
          cClose.accts receipt = none ∧
          cClose.accts owner = some { cPaid.acctOrEmpty owner with
            lamports := (cPaid.acctOrEmpty owner).lamports + (cMature.acctOrEmpty receipt).lamports } ∧
          LedgerFunds cClose := by
  rcases ins_buf_cancel_and_rerequest_exists (P := P) S1 S2 fc fr signed auth tagCancel R wc wr with
    ⟨t1, t2, step1, S2', R1, _, step2, hRec2⟩
  have hStep1 : InsExitStep P pid core reg d fb caller stack linked .cancel c
      (commitTx c (cancelMetas receipt owner qCancel) sg1 t1) :=
    .cancel step1 R.recOwn hPidTok
  have hStep2 : InsExitStep P pid core reg d fb caller stack linked .request
      (commitTx c (cancelMetas receipt owner qCancel) sg1 t1)
      (commitTx (commitTx c (cancelMetas receipt owner qCancel) sg1 t1)
        (requestMetas pool receipt owner mkt qReq) sg1 t2) :=
    .request step2 R1.recOwn hPidTok
  have hUnlockGe : (commitTx (commitTx c (cancelMetas receipt owner qCancel) sg1 t1)
      (requestMetas pool receipt owner mkt qReq) sg1 t2).slot.toNat ≤
      (cancelRerequestTicket c pool receipt mkt ixReq0).unlock.toNat := by
    have hAdd : (c.slot + (poolOf c pool).delay).toNat = c.slot.toNat + (poolOf c pool).delay.toNat :=
      u64_add_toNat_noWrap R.slotFit
    change c.slot.toNat ≤ (c.slot + (poolOf c pool).delay).toNat
    omega
  have hStep3 : InsExitStep P pid core reg d fb caller stack linked .tick
      (commitTx (commitTx c (cancelMetas receipt owner qCancel) sg1 t1)
        (requestMetas pool receipt owner mkt qReq) sg1 t2)
      (advanceSlot (commitTx (commitTx c (cancelMetas receipt owner qCancel) sg1 t1)
        (requestMetas pool receipt owner mkt qReq) sg1 t2)
        (cancelRerequestTicket c pool receipt mkt ixReq0).unlock) :=
    .tick hUnlockGe
  have hTr3 : InsExitTrace P pid core reg d fb caller stack linked [.cancel, .request, .tick] c
      (advanceSlot (commitTx (commitTx c (cancelMetas receipt owner qCancel) sg1 t1)
        (requestMetas pool receipt owner mkt qReq) sg1 t2)
        (cancelRerequestTicket c pool receipt mkt ixReq0).unlock) :=
    ((InsExitTrace.refl.step hStep1).step hStep2).step hStep3
  have hFundedM := hTr3.preserves_ledgerFunds initial
  have hSlotM := hTr3.slot_mono
  have hRecM : recOf (advanceSlot (commitTx (commitTx c (cancelMetas receipt owner qCancel) sg1 t1)
      (requestMetas pool receipt owner mkt qReq) sg1 t2)
      (cancelRerequestTicket c pool receipt mkt ixReq0).unlock) receipt =
      cancelRerequestTicket c pool receipt mkt ixReq0 := hRec2
  refine ⟨commitTx (commitTx c (cancelMetas receipt owner qCancel) sg1 t1)
      (requestMetas pool receipt owner mkt qReq) sg1 t2,
    advanceSlot (commitTx (commitTx c (cancelMetas receipt owner qCancel) sg1 t1)
      (requestMetas pool receipt owner mkt qReq) sg1 t2)
      (cancelRerequestTicket c pool receipt mkt ixReq0).unlock,
    hTr3, rfl, hSlotM, hRecM, hFundedM, ?_⟩
  intro sgW ixW w SW wm pay prog cPaid bkt tagW base hBurnLeReq hFullBurn hPayPos
    wDex wMkt wDest wVault ledger cfg member
  have hPendPos : 0 < (recOf (advanceSlot (commitTx (commitTx c (cancelMetas receipt owner qCancel) sg1 t1)
      (requestMetas pool receipt owner mkt qReq) sg1 t2)
      (cancelRerequestTicket c pool receipt mkt ixReq0).unlock) receipt).pending := by
    rw [hRecM]
    exact R.pos
  have hPendEq : (recOf (advanceSlot (commitTx (commitTx c (cancelMetas receipt owner qCancel) sg1 t1)
      (requestMetas pool receipt owner mkt qReq) sg1 t2)
      (cancelRerequestTicket c pool receipt mkt ixReq0).unlock) receipt).pending = ixReq ixReq0 := by
    rw [hRecM]
    rfl
  have hShEq : (recOf (advanceSlot (commitTx (commitTx c (cancelMetas receipt owner qCancel) sg1 t1)
      (requestMetas pool receipt owner mkt qReq) sg1 t2)
      (cancelRerequestTicket c pool receipt mkt ixReq0).unlock) receipt).shares = (recOf c receipt).shares := by
    rw [hRecM]
    rfl
  have hMat : (recOf (advanceSlot (commitTx (commitTx c (cancelMetas receipt owner qCancel) sg1 t1)
      (requestMetas pool receipt owner mkt qReq) sg1 t2)
      (cancelRerequestTicket c pool receipt mkt ixReq0).unlock) receipt).unlock ≤
      (advanceSlot (commitTx (commitTx c (cancelMetas receipt owner qCancel) sg1 t1)
      (requestMetas pool receipt owner mkt qReq) sg1 t2)
      (cancelRerequestTicket c pool receipt mkt ixReq0).unlock).slot := by
    rw [hRecM]
    exact UInt64.le_refl _
  exact paid_withdraw_and_close_step hTr3 hFundedM hPendPos hPendEq hShEq hMat hPidTok SW tagW base
    hBurnLeReq hFullBurn hPayPos wDex wMkt wDest wVault ledger cfg member

/-- **Reaped-market `withdraw(0) → close` trace on BOTH `InsExitTrace` and `LedgerTrace`:**
    On a reaped market (`c.accts mkt = none`), burns all remaining receipt shares to `0` via Op 2
    zero-payout (`withdrawZero`) and immediately reaps the receipt via Op 3 (`close`), lifting
    directly into both `InsExitTrace` and `PromiseCoreCompiledBridge.LedgerTrace`. -/
theorem reaped_market_withdraw_close_trace
    {P : AgavePolicy} {c : Chain} {sg : List Pubkey} {ix : ByteArray}
    {pid core pool receipt owner dex mkt dest mint vault token cCore : Pubkey} {w : WithdrawShape}
    {reg : ProgramRegistry} {d : Nat} {fb : VerifyCpiFullHandler} {linked : List (List UInt8)}
    {caller : Pubkey} {stack : List Pubkey}
    (reaped : c.accts mkt = none)
    (S1 : StrictInput.Prefix 10 c (withdrawMetas pool receipt owner dex mkt dest mint vault token cCore w) sg ix pid)
    (tag1 : byteArrayRead ix 0 = 2)
    (en1 : (withdrawLocalContract c pid pool receipt owner dex mkt dest mint vault token cCore sg ix w).Enabled
      (fun _ _ => False)
      ⟨pid, withdrawMetas pool receipt owner dex mkt dest mint vault token cCore w, sg⟩ c.acctOrEmpty)
    (fullBurn : ixReq ix = (recOf c receipt).shares)
    (hPidTok : pid ≠ splTokenProgId) (initial : LedgerFunds c) :
    let wm := withdrawMetas pool receipt owner dex mkt dest mint vault token cCore w
    let c1 := executeChainTxn c pid InsuranceModule.dispatch wm sg ix
    InsExitTrace P pid core reg d fb caller stack linked [.withdrawZero] c c1 ∧
    (recOf c1 receipt).shares = 0 ∧
    LedgerFunds c1 ∧
    ∀ {q : QueueShape} {sg2 : List Pubkey} {ix2 : ByteArray}
      (_S2 : StrictInput.Prefix 2 c1 (cancelMetas receipt owner q) sg2 ix2 pid),
      byteArrayRead ix2 0 = 3 → 1 ≤ ix2.size → receipt ≠ owner →
      metaIsWritable (cancelMetas receipt owner q) receipt = true →
      metaIsWritable (cancelMetas receipt owner q) owner = true →
      owner ∈ sg2 →
      (c1.acctOrEmpty owner).lamports.toNat + (c.acctOrEmpty receipt).lamports.toNat < 2 ^ 64 →
      let c2 := executeChainTxn c1 pid InsuranceModule.dispatch (cancelMetas receipt owner q) sg2 ix2
      InsExitTrace P pid core reg d fb caller stack linked [.withdrawZero, .close] c c2 ∧
      c2.accts receipt = none ∧
      c2.accts owner = some { c1.acctOrEmpty owner with
        lamports := (c1.acctOrEmpty owner).lamports + (c.acctOrEmpty receipt).lamports } ∧
      LedgerFunds c2 ∧
      ∀ {tw : TypedWorld} {start : Chain} {log : List StepRec},
        LedgerTrace tw start log c → LedgerFunds start → pid ≠ tw.progId →
        LedgerTrace tw start (log ++ [⟨.idle, c, c1⟩, ⟨.idle, c1, c2⟩]) c2 := by
  intro wm c1
  have zero : ∀ v res fs₁ fs₂,
      (withdrawAction (poolOf c pool).kind).eval
        (withdrawInput c pid pool receipt owner dex mkt dest mint vault token cCore sg ix w) c.slot =
        .ok (v, res, fs₁, fs₂) → res.payout = 0 :=
    withdraw_reaped_zero reaped
  obtain ⟨_, hSh1, _, hLedger1, hClose⟩ :=
    reaped_market_burn_and_close reaped S1 tag1 en1 fullBurn hPidTok initial
  have hStep1 : InsExitStep P pid core reg d fb caller stack linked .withdrawZero c c1 :=
    .withdrawZero S1 tag1 zero hPidTok
  have hTr1 : InsExitTrace P pid core reg d fb caller stack linked [.withdrawZero] c c1 :=
    InsExitTrace.refl.step hStep1
  refine ⟨hTr1, hSh1, hLedger1, ?_⟩
  intro q sg2 ix2 S2 tag2 hLen2 hNeRO hWrR2 hWrO2 hAuth2 hNoOv2
  obtain ⟨_, hReap2, hRent2, hLedger2⟩ := hClose S2 tag2 hLen2 hNeRO hWrR2 hWrO2 hAuth2 hNoOv2
  have hStep2 : InsExitStep P pid core reg d fb caller stack linked .close c1
      (executeChainTxn c1 pid InsuranceModule.dispatch (cancelMetas receipt owner q) sg2 ix2) :=
    .close S2 tag2 hPidTok
  have hTr2 : InsExitTrace P pid core reg d fb caller stack linked [.withdrawZero, .close] c
      (executeChainTxn c1 pid InsuranceModule.dispatch (cancelMetas receipt owner q) sg2 ix2) :=
    hTr1.step hStep2
  refine ⟨hTr2, hReap2, hRent2, hLedger2, ?_⟩
  intro tw start log tr0 hStart hPidCore
  have hL1 := hStep1.toLedgerTrace tr0 hStart hPidCore (by decide)
  have hL2 := hStep2.toLedgerTrace hL1 hStart hPidCore (by decide)
  simpa [List.append_assoc] using hL2

end InsExitLifecycle

end Percolator.Verify.PromiseInsBufWithdrawCpi
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.PromiseInsBufWithdrawCpi."
