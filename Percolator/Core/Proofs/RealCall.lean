import LeanSVM.Verify.CalleeDeployed
import LeanSVM.Verify.CpiCommitAuto
import LeanSVM.Verify.DslPdaSeedTable
import LeanSVM.Verify.HandlerCpiWriteback
import LeanSVM.Verify.InputCpiSpecs
import LeanSVM.Verify.TokenLayout

/-!
# Percolator.Core.Proofs.RealCall

A `cpi` for examples in which the called program is the real one. It answers one call, with what one successful
instruction of that program left. `deployed` is the premise `Deployed` of the promises about such a call, `policy` are
the Solana rules, and `accepts` says that the call succeeds. Nothing is evaluated through the called program: that its
instruction succeeds comes from its own promises.
-/
set_option autoImplicit false

namespace Percolator.Core.Proofs

open LeanSVM LeanSVM.Verify LeanSVM.Verify.ConstructiveChainAuto LeanSVM.Verify.HandlerContract
open LeanSVM.Verify.HandlerCpiWriteback (acctOrEmpty_key)

/-- One successful instruction of a program, from `start` to `left`. It leaves the owner, the lamports and the size of
its accounts as they are. -/
structure RealCall where
  program : Pubkey
  entry : Ptr → SolanaM Unit
  data : List UInt8
  accounts : List (Pubkey × Bool × Bool)
  start : Chain
  left : Chain
  ran : CalleeRan program entry data accounts start left
  kept : ∀ a ∈ accounts, (left.acctOrEmpty a.1).owner = (start.acctOrEmpty a.1).owner ∧
    (left.acctOrEmpty a.1).lamports = (start.acctOrEmpty a.1).lamports ∧
    (left.acctOrEmpty a.1).data.size = (start.acctOrEmpty a.1).data.size
  small : ∀ a ∈ accounts, (start.acctOrEmpty a.1).data.size ≤ MAX_ACCOUNT_DATA_LEN.toNat

namespace RealCall

/-! ### The `cpi`: the caller's memory with what Core r.left in the data of the accounts -/

def written (r : RealCall) (mem : UInt64 → UInt8) (inv : CpiInvocation) : UInt64 → UInt8 := fun x =>
  match (inv.infos.zip r.accounts).find? fun p =>
    decide (p.1.dataPtr.toNat ≤ x.toNat ∧ x.toNat < p.1.dataPtr.toNat + p.1.dataLen.toNat) && p.2.2.1 with
  | some p => byteArrayRead (r.left.acctOrEmpty p.2.1).data (x.toNat - p.1.dataPtr.toNat)
  | none => mem x

open Classical in
/-- Answers the call that shows the accounts as in `start`. Any other call of this program fails. -/
noncomputable def cpi (r : RealCall) : VerifyCpiHandler := fun mem inv =>
  if memReadPubkey mem inv.progKeyPtr = r.program then
    if Presents mem inv r.program r.data r.accounts r.start then (0, r.written mem inv) else (1, mem)
  else defaultCpiHandler mem inv

section Call
variable {r : RealCall} {mem : UInt64 → UInt8} {inv : CpiInvocation}
  (shown : Presents mem inv r.program r.data r.accounts r.start)
include shown

private theorem at_ {info : CpiAccountInfo} {a : Pubkey × Bool × Bool} {i : Nat}
    (declared : r.accounts[i]? = some a) (here : inv.infos[i]? = some info) :
    cpiSnapshot mem info = CpiAccountSnapshot.of (r.start.acctOrEmpty a.1) := by
  have each := congrArg (fun l => l[i]?) shown.infos
  simp only [List.getElem?_map, here, declared, Option.map_some] at each
  exact Option.some.inj each

private theorem size_at {info : CpiAccountInfo} {a : Pubkey × Bool × Bool} {i : Nat}
    (declared : r.accounts[i]? = some a) (here : inv.infos[i]? = some info) :
    (r.start.acctOrEmpty a.1).data.size = info.dataLen.toNat := by
  have length := congrArg (fun a => a.data.length) (at_ shown declared here)
  have read : ∀ (n : Nat) (p : UInt64), (memReadBytes mem p n).length = n := by
    intro n
    induction n with
    | zero => exact fun _ => rfl
    | succ n ih => exact fun p => congrArg Nat.succ (ih (p + 1))
  simp only [cpiSnapshot, CpiAccountSnapshot.of, Array.length_toList] at length
  exact length.symm.trans (read _ _)

private theorem key_at {info : CpiAccountInfo} {a : Pubkey × Bool × Bool} {i : Nat}
    (declared : r.accounts[i]? = some a) (here : inv.infos[i]? = some info) :
    memReadBytes mem info.keyPtr 32 = pubkeyToBytes a.1 := by
  have key := congrArg (·.key) (at_ shown declared here)
  simpa only [cpiSnapshot, CpiAccountSnapshot.of, acctOrEmpty_key] using key

private theorem indexed {info : CpiAccountInfo} (member : info ∈ inv.infos) :
    ∃ (i : Nat) (a : Pubkey × Bool × Bool), r.accounts[i]? = some a ∧ inv.infos[i]? = some info := by
  obtain ⟨i, here⟩ := List.getElem?_of_mem member
  have lengths := congrArg List.length shown.infos
  simp only [List.length_map] at lengths
  have inside : i < r.accounts.length := lengths ▸ (List.getElem?_eq_some_iff.mp here).1
  exact ⟨i, _, List.getElem?_eq_getElem inside, here⟩

/-- The bytes around the lamports of an account are not in the data of any account. -/
private theorem header {info : CpiAccountInfo} (member : info ∈ inv.infos) {x : UInt64}
    (low : info.lamportsPtr.toNat ≤ x.toNat + 32) (high : x.toNat < info.lamportsPtr.toNat + 16) :
    r.written mem inv x = mem x := by
  unfold written
  rw [List.find?_eq_none.mpr fun p listed => ?_]
  have other : p.1 ∈ inv.infos := (List.of_mem_zip listed).1
  simp only [Bool.and_eq_true, decide_eq_true_eq, not_and]
  intro within
  have placed := shown.placed other
  have := within.1
  have := within.2
  rw [placed.data] at *
  by_cases same : info.lamportsPtr = p.1.lamportsPtr
  · rw [same] at low high
    omega
  · have := shown.apart info member p.1 other same
    have := (shown.placed member).low
    omega

private theorem word {info : CpiAccountInfo} (member : info ∈ inv.infos) {q : UInt64}
    (low : info.lamportsPtr.toNat ≤ q.toNat + 32) (high : q.toNat + 8 ≤ info.lamportsPtr.toNat + 16) :
    memReadU64 (r.written mem inv) q = memReadU64 mem q := by
  have bound := (shown.placed member).high
  refine SplTokenSpecs.memReadU64_eq_of_span (by omega) fun x inside => ?_
  have := inside.1
  have := inside.2
  have size : (8 : UInt64).toNat = 8 := rfl
  exact header shown member (by omega) (by omega)

/-- Memory below the accounts, the caller's stack, is untouched. -/
private theorem below {x : UInt64} (low : x.toNat < ACC_MEM_LO.toNat) : r.written mem inv x = mem x := by
  unfold written
  rw [List.find?_eq_none.mpr fun p listed => ?_]
  have other : p.1 ∈ inv.infos := (List.of_mem_zip listed).1
  simp only [Bool.and_eq_true, decide_eq_true_eq, not_and]
  intro within
  have := within.1
  have := (shown.placed other).data
  have := (shown.slots p.1 other).low
  omega

/-- The data of an account after the call is what Core r.left. -/
private theorem data_at {info : CpiAccountInfo} {a : Pubkey × Bool × Bool} {i : Nat}
    (declared : r.accounts[i]? = some a) (here : inv.infos[i]? = some info) (writable : a.2.1 = true) :
    memReadBytes (r.written mem inv) info.dataPtr info.dataLen.toNat = (r.left.acctOrEmpty a.1).data.data.toList := by
  have member : info ∈ inv.infos := List.mem_of_getElem? here
  have placed := shown.placed member
  have sizes : (r.left.acctOrEmpty a.1).data.size = info.dataLen.toNat :=
    (r.kept a (List.mem_of_getElem? declared)).2.2.trans (size_at shown declared here)
  have each : ∀ k : Nat, k < info.dataLen.toNat →
      r.written mem inv (info.dataPtr + UInt64.ofNat k) = byteArrayRead (r.left.acctOrEmpty a.1).data k := by
    intro k lt
    have bound := placed.high
    have address : (info.dataPtr + UInt64.ofNat k).toNat = info.dataPtr.toNat + k := by
      have data := placed.data
      have small : k < 2 ^ 64 := by omega
      rw [u64_add_toNat_noWrap (by rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt small]; omega),
        UInt64.toNat_ofNat', Nat.mod_eq_of_lt small]
    unfold written
    have found : ((inv.infos.zip r.accounts).find? fun p =>
        decide (p.1.dataPtr.toNat ≤ (info.dataPtr + UInt64.ofNat k).toNat ∧
          (info.dataPtr + UInt64.ofNat k).toNat < p.1.dataPtr.toNat + p.1.dataLen.toNat) && p.2.2.1).isSome := by
      rw [List.find?_isSome]
      refine ⟨(info, a), List.mem_iff_getElem?.mpr ⟨i, List.getElem?_zip_eq_some.mpr ⟨here, declared⟩⟩, ?_⟩
      simp only [Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨⟨by omega, by omega⟩, writable⟩
    obtain ⟨p, is⟩ := Option.isSome_iff_exists.mp found
    rw [is]
    have holds := List.find?_some is
    simp only [Bool.and_eq_true, decide_eq_true_eq] at holds
    obtain ⟨j, both⟩ := List.getElem?_of_mem (List.mem_of_find?_eq_some is)
    obtain ⟨hereJ, declaredJ⟩ := List.getElem?_zip_eq_some.mp both
    have other : p.1 ∈ inv.infos := List.mem_of_getElem? hereJ
    have otherPlaced := shown.placed other
    have shared : p.1.lamportsPtr = info.lamportsPtr := by
      refine Classical.byContradiction fun differ => ?_
      have := shown.apart p.1 other info member differ
      have := holds.1.1
      have := holds.1.2
      have := otherPlaced.data
      have := placed.data
      omega
    have keys : p.2.1 = a.1 := by
      refine pubkeyToBytes_injective ?_
      rw [← key_at shown declaredJ hereJ, ← key_at shown declared here, (shown.slots p.1 other).key,
        (shown.slots info member).key, shared]
    have start : p.1.dataPtr = info.dataPtr := by
      rw [(shown.slots p.1 other).data, (shown.slots info member).data, shared]
    simp only [keys, start, address, Nat.add_sub_cancel_left]
  refine List.ext_getElem ?_ fun k first second => ?_
  · have read : ∀ (n : Nat) (p : UInt64), (memReadBytes (r.written mem inv) p n).length = n := by
      intro n
      induction n with
      | zero => exact fun _ => rfl
      | succ n ih => exact fun p => congrArg Nat.succ (ih (p + 1))
    rw [read, Array.length_toList, ByteArray.size_data]
    exact sizes.symm
  · have at_k : ∀ (n : Nat) (p : UInt64) (k : Nat), k < n →
        (memReadBytes (r.written mem inv) p n)[k]? = some (r.written mem inv (p + UInt64.ofNat k)) := by
      intro n
      induction n with
      | zero => exact fun _ _ no => absurd no (Nat.not_lt_zero _)
      | succ n ih =>
        intro p k lt
        cases k with
        | zero => simp [memReadBytes]
        | succ k =>
          have next : p + 1 + UInt64.ofNat k = p + UInt64.ofNat (k + 1) := by
            rw [UInt64.add_assoc, show (1 : UInt64) = UInt64.ofNat 1 from rfl, ← UInt64.ofNat_add, Nat.add_comm]
          simp only [memReadBytes, List.getElem?_cons_succ]
          rw [ih (p + 1) k (Nat.lt_of_succ_lt_succ lt), next]
    have inside : k < info.dataLen.toNat := sizes ▸ (by simpa using second)
    have value := (at_k _ info.dataPtr k inside).symm.trans (List.getElem?_eq_getElem first)
    rw [← Option.some.inj value, each k inside]
    unfold byteArrayRead
    rw [dite_eq_left (show k < (r.left.acctOrEmpty a.1).data.size by omega), Array.getElem_toList]
    rfl

private theorem limits : cpiDataLensValid mem (r.written mem inv) inv (cpiActiveInfos mem inv) = true ∧
    cpiCommittedWritebackOk mem (r.written mem inv) inv = true ∧
    (cpiTotalDataIncrease mem (r.written mem inv) inv (cpiActiveInfos mem inv)).toNat ≤ MAX_TX_DATA_ALLOC.toNat := by
  refine shown.within_limits_moving (fun info member _ => ?_) (fun x clear => ?_)
    (CpiCommitAuto.cpiLamportsSumDedup_eq_of_pointwise _ fun info member _ => ?_).symm
  · obtain ⟨i, a, declared, here⟩ := indexed shown member
    refine UInt64.le_iff_toNat_le.mpr (size_at shown declared here ▸ ?_)
    exact r.small a (List.mem_of_getElem? declared)
  · unfold written
    rw [List.find?_eq_none.mpr fun p listed => ?_]
    simp only [Bool.and_eq_true, decide_eq_true_eq, not_and]
    exact fun within => absurd within (clear p.1 (List.of_mem_zip listed).1).1
  · exact word shown (cpiActiveInfos_mem member) (by omega) (by omega)

end Call

/-! ### What this `cpi` satisfies -/

/-- It obeys the Solana rules for a caller that owns none of the accounts passed writable. -/
theorem policy (r : RealCall) {caller : Pubkey} (notToken : r.program ≠ splTokenProgId)
    (notSystem : r.program ≠ systemProgId)
    (ownerless : ∀ a ∈ r.accounts, a.2.1 = true → (r.start.acctOrEmpty a.1).owner ≠ caller) :
    CpiPolicyNested caller r.cpi := by
  refine ⟨fun mem inv known => ?_, fun mem mem' inv other self run => ?_⟩
  · unfold cpi
    by_cases here : memReadPubkey mem inv.progKeyPtr = r.program
    · rcases known with ⟨system, -⟩ | ⟨token, -⟩
      · refine absurd (here.symm.trans ?_) notSystem
        exact (memIsZero32_iff_readPubkey { mem := mem } inv.progKeyPtr).mp system
      · refine absurd (here.symm.trans ?_) notToken
        unfold memReadPubkey
        rw [token.1, token.2.1, token.2.2.1, token.2.2.2]
        rfl
    · rw [ite_eq_right here]
  unfold cpi at run
  by_cases here : memReadPubkey mem inv.progKeyPtr = r.program
  rotate_left
  · rw [ite_eq_right here] at run
    exact (defaultCpiHandler_satisfies_cpiPolicyNested caller).2 mem mem' inv other self run
  rw [ite_eq_left here] at run
  by_cases shown : Presents mem inv r.program r.data r.accounts r.start
  rotate_left
  · rw [ite_eq_right shown] at run
    exact absurd (congrArg Prod.fst run) (show (1 : UInt64) ≠ 0 by decide)
  rw [ite_eq_left shown] at run
  obtain rfl : r.written mem inv = mem' := congrArg Prod.snd run
  have foreign : ∀ (i : Nat) a info, r.accounts[i]? = some a → inv.infos[i]? = some info → a.2.1 = true →
      ¬ OwnedByProg caller mem info := by
    intro i a info declared here writable owned
    have owner := congrArg (·.owner) (at_ shown declared here)
    simp only [cpiSnapshot, CpiAccountSnapshot.of] at owner
    refine ownerless a (List.mem_of_getElem? declared) writable (pubkeyToBytes_injective (owner.symm.trans ?_))
    have key : memReadPubkey mem info.ownerPtr = caller := by
      unfold memReadPubkey
      rw [owned.1, owned.2.1, owned.2.2.1, owned.2.2.2]
    rw [memReadBytes_32_eq_pubkeyToBytes_mem, key]
  -- the owners stay, so no account is handed over
  have kept : ∀ info ∈ inv.infos, OwnedByProg caller (r.written mem inv) info → OwnedByProg caller mem info := by
    intro info member owned
    have slot := shown.slots info member
    have under : ACC_MEM_LO.toNat = 17179869184 := by decide
    have low := slot.low
    have bound := slot.high
    have h32 : (32 : UInt64).toNat = 32 := rfl
    have at32 : info.ownerPtr.toNat = info.lamportsPtr.toNat - 32 := by
      rw [slot.owner, UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega)), h32]
    have each (o : UInt64) (inside : o.toNat ≤ 24) :
        memReadU64 (r.written mem inv) (info.ownerPtr + o) = memReadU64 mem (info.ownerPtr + o) := by
      have sum : (info.ownerPtr + o).toNat = info.lamportsPtr.toNat - 32 + o.toNat := by
        rw [u64_add_toNat_noWrap (by omega), at32]
      exact word shown member (by omega) (by omega)
    have first := each 0 (by decide)
    rw [UInt64.add_zero] at first
    unfold OwnedByProg at owned ⊢
    rwa [first, each 8 (by decide), each 16 (by decide), each 24 (by decide)] at owned
  refine ⟨fun x keep => ?_, fun info member _ _ _ _ _ => ?_, fun _ x low _ => below shown low,
    fun info member _ other owned => absurd (kept info member owned) other⟩
  rotate_left
  · have := (shown.placed member).low
    exact Nat.le_of_eq (congrArg UInt64.toNat (word shown member (by omega) (by omega))).symm
  unfold written
  rw [List.find?_eq_none.mpr fun p listed => ?_]
  simp only [Bool.and_eq_true, decide_eq_true_eq, not_and]
  intro within writable
  have member : p.1 ∈ inv.infos := (List.of_mem_zip listed).1
  obtain ⟨i, both⟩ := List.getElem?_of_mem listed
  obtain ⟨here, declared⟩ := List.getElem?_zip_eq_some.mp both
  have allowed := cpiMetaAllowsWrite_of_calleeWritable mem inv i p.1
    ((shown.privileges i p.2 p.1 declared here).1 writable)
  refine (keep p.1 member allowed).2 (foreign i p.2 p.1 declared here writable) (.inl ⟨within.1, ?_⟩)
  have := within.2
  omega

/-- The memory that `cpi` leaves holds `left` in every account passed writable. -/
private theorem written_back (r : RealCall) {mem : UInt64 → UInt8} {inv : CpiInvocation}
    (ours : Presents mem inv r.program r.data r.accounts r.start) (i : Nat) (a : Pubkey × Bool × Bool)
    (info : CpiAccountInfo) (declared : r.accounts[i]? = some a) (found : inv.infos[i]? = some info)
    (writable : a.2.1 = true) :
    CpiAccountSnapshot.of (r.left.acctOrEmpty a.1) =
      { cpiSnapshot (r.written mem inv) info with key := pubkeyToBytes a.1 } := by
  have member : info ∈ inv.infos := List.mem_of_getElem? found
  have placed := ours.placed member
  have low := placed.low
  have high := placed.high
  have shape := at_ ours declared found
  have keeps := r.kept a (List.mem_of_getElem? declared)
  have lamports : memReadU64 (r.written mem inv) info.lamportsPtr = memReadU64 mem info.lamportsPtr :=
    word ours member (by omega) (by omega)
  have owner : memReadBytes (r.written mem inv) info.ownerPtr 32 = memReadBytes mem info.ownerPtr 32 := by
    refine DslPdaExt.memReadBytes_congr 32 fun k lt => ?_
    have address : (info.ownerPtr + UInt64.ofNat k).toNat = info.ownerPtr.toNat + k := by
      have := placed.owner
      have small : k < 2 ^ 64 := by omega
      rw [u64_add_toNat_noWrap (by rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt small]; omega),
        UInt64.toNat_ofNat', Nat.mod_eq_of_lt small]
    have := placed.owner
    exact header ours member (by omega) (by omega)
  show CpiAccountSnapshot.of (r.left.acctOrEmpty a.1) = _
  have lamportsIs := congrArg (·.lamports) shape
  have ownerIs := congrArg (·.owner) shape
  simp only [cpiSnapshot, CpiAccountSnapshot.of] at lamportsIs ownerIs
  simp only [CpiAccountSnapshot.of, cpiSnapshot, CpiAccountSnapshot.mk.injEq, acctOrEmpty_key, true_and]
  refine ⟨?_, ?_, ?_⟩
  · rw [keeps.2.1, ← lamportsIs, lamports]
  · rw [keeps.1, ← ownerIs, owner]
  · exact (data_at ours declared found writable).symm

/-- It runs the program, for the one call that it answers. -/
theorem deployed (r : RealCall) : Deployed r.program r.entry r.cpi [pubkeyToBytes r.program] := by
  refine ⟨List.mem_singleton.mpr rfl, fun mem inv mem' data accounts c₁ shown run => ?_⟩
  have here : memReadPubkey mem inv.progKeyPtr = r.program :=
    pubkeyToBytes_injective ((memReadBytes_32_eq_pubkeyToBytes_mem _ _).symm.trans shown.program)
  unfold cpi at run
  rw [ite_eq_left here] at run
  by_cases ours : Presents mem inv r.program r.data r.accounts r.start
  rotate_left
  · rw [ite_eq_right ours] at run
    exact absurd (congrArg Prod.fst run) (show (1 : UInt64) ≠ 0 by decide)
  rw [ite_eq_left ours] at run
  obtain rfl : r.written mem inv = mem' := congrArg Prod.snd run
  obtain rfl : r.data = data := ours.data.symm.trans shown.data
  obtain rfl : r.accounts = accounts := by
    refine (List.map_inj_right fun x y same => ?_).mp (ours.metas.symm.trans shown.metas)
    obtain ⟨key, flags⟩ := Prod.mk.inj same
    exact Prod.ext (pubkeyToBytes_injective key) flags
  have same : SameContents r.accounts r.start c₁ := by
    intro a member
    have both := ours.infos.symm.trans shown.infos
    obtain ⟨j, at_⟩ := List.getElem?_of_mem member
    have each := congrArg (fun l => l[j]?) both
    simp only [List.getElem?_map, at_, Option.map_some] at each
    exact Option.some.inj each
  refine ⟨r.start, r.left, same, ours.sysvars.trans shown.sysvars.symm, r.ran, fun i a info declared found writable _ =>
      written_back r ours i a info declared found writable, fun i a info declared found writable => ?_⟩
  · have member : info ∈ inv.infos := List.mem_of_getElem? found
    have placed := ours.placed member
    have low := placed.low
    have high := placed.high
    have eight : (8 : UInt64).toNat = 8 := rfl
    have address : (info.lamportsPtr + 8).toNat = info.lamportsPtr.toNat + 8 := by
      rw [u64_add_toNat_noWrap (by omega), eight]
    have length : memReadU64 (r.written mem inv) (info.lamportsPtr + 8) = info.dataLen :=
      (word ours member (by omega) (by omega)).trans (ours.lengths info member).symm
    refine ⟨?_, fun other also shared => ?_⟩
    · rw [length, (r.kept a (List.mem_of_getElem? declared)).2.2]
      exact (size_at ours declared found).symm
    · have slot := ours.slots other also
      have entry := slot.entry
      have top : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
      have sixteen : (16 : UInt64).toNat = 16 := rfl
      have stacked : memReadU64 (r.written mem inv) (other.infoPtr + 16) = memReadU64 mem (other.infoPtr + 16) := by
        have at16 : (other.infoPtr + 16).toNat = other.infoPtr.toNat + 16 := by
          have : STACK_MEM_HI.toNat < 2 ^ 63 := by decide
          rw [u64_add_toNat_noWrap (by omega), sixteen]
        have : STACK_MEM_HI.toNat < 2 ^ 63 := by decide
        refine SplTokenSpecs.memReadU64_eq_of_span (by omega) fun x inside => ?_
        have := inside.2
        exact below ours (by omega)
      rw [stacked, ours.stored other also, length, ours.lengths other also, shared, ← ours.lengths info member]

/-- It accepts the call, on every chain that holds the same in the accounts of the call. -/
theorem accepts (r : RealCall) {c₁ : Chain}
    (same : ∀ a ∈ r.accounts, c₁.acctOrEmpty a.1 = r.start.acctOrEmpty a.1) (clock : c₁.sysvars = r.start.sysvars) :
    Accepts r.cpi r.program r.data r.accounts c₁ := by
  intro mem inv shown
  have ours : Presents mem inv r.program r.data r.accounts r.start :=
    { shown with
      sysvars := clock.symm.trans shown.sysvars
      infos := shown.infos.trans (List.map_congr_left fun a member =>
        congrArg CpiAccountSnapshot.of (same a member))
      executable := fun i a info declared found plain =>
        shown.executable i a info declared found ((same a (List.mem_of_getElem? declared)).symm ▸ plain) }
  have here : memReadPubkey mem inv.progKeyPtr = r.program :=
    pubkeyToBytes_injective ((memReadBytes_32_eq_pubkeyToBytes_mem _ _).symm.trans ours.program)
  refine ⟨r.written mem inv, ?_, limits ours⟩
  unfold cpi
  rw [ite_eq_left here, ite_eq_left ours]

/-- After the call, a writable account of the program that was passed holds what `left` holds. -/
theorem left_after (r : RealCall) {c₁ c₂ : Chain}
    (same : ∀ a ∈ r.accounts, c₁.acctOrEmpty a.1 = r.start.acctOrEmpty a.1) (clock : c₁.sysvars = r.start.sysvars)
    (called : AfterCall r.cpi r.program r.data r.accounts c₁ c₂) {a : Pubkey × Bool × Bool} (member : a ∈ r.accounts)
    (writable : a.2.1 = true) (owned : (r.start.acctOrEmpty a.1).owner = r.program) :
    CpiAccountSnapshot.of (c₂.acctOrEmpty a.1) = CpiAccountSnapshot.of (r.left.acctOrEmpty a.1) := by
  obtain ⟨mem, inv, mem', shown, run, -, answered⟩ := called
  have ours : Presents mem inv r.program r.data r.accounts r.start :=
    { shown with
      sysvars := clock.symm.trans shown.sysvars
      infos := shown.infos.trans (List.map_congr_left fun a member =>
        congrArg CpiAccountSnapshot.of (same a member))
      executable := fun i a info declared found plain =>
        shown.executable i a info declared found ((same a (List.mem_of_getElem? declared)).symm ▸ plain) }
  have here : memReadPubkey mem inv.progKeyPtr = r.program :=
    pubkeyToBytes_injective ((memReadBytes_32_eq_pubkeyToBytes_mem _ _).symm.trans ours.program)
  unfold cpi at run
  rw [ite_eq_left here, ite_eq_left ours] at run
  obtain rfl : r.written mem inv = mem' := congrArg Prod.snd run
  obtain ⟨i, declared⟩ := List.getElem?_of_mem member
  have lengths := congrArg List.length ours.infos
  simp only [List.length_map] at lengths
  obtain ⟨info, found⟩ : ∃ info, inv.infos[i]? = some info :=
    ⟨_, List.getElem?_eq_getElem (lengths ▸ (List.getElem?_eq_some_iff.mp declared).1)⟩
  have inside := List.mem_of_getElem? found
  have low := (ours.placed inside).low
  have high := (ours.placed inside).high
  have eight : (8 : UInt64).toNat = 8 := rfl
  have length : memReadU64 (r.written mem inv) (info.lamportsPtr + 8) = info.dataLen := by
    refine (word ours inside ?_ ?_).trans (ours.lengths info inside).symm
    all_goals rw [u64_add_toNat_noWrap (by omega), eight]
    all_goals omega
  exact (answered i a info declared found writable ((same a member).symm ▸ owned) length).trans
    (written_back r ours i a info declared found writable).symm

/-- The same for a call that wrote back what it was given, as `accepted_all` tells of a linked callee: the writable
accounts hold what `left` holds, whoever owns them. -/
theorem left_written (r : RealCall) {c₁ c₂ : Chain} {mem mem' : UInt64 → UInt8} {inv : CpiInvocation}
    (same : ∀ a ∈ r.accounts, c₁.acctOrEmpty a.1 = r.start.acctOrEmpty a.1) (clock : c₁.sysvars = r.start.sysvars)
    (shown : Presents mem inv r.program r.data r.accounts c₁) (run : r.cpi mem inv = (0, mem'))
    (back : WrittenBack mem' inv r.accounts c₂) {a : Pubkey × Bool × Bool} (member : a ∈ r.accounts)
    (writable : a.2.1 = true) :
    CpiAccountSnapshot.of (c₂.acctOrEmpty a.1) = CpiAccountSnapshot.of (r.left.acctOrEmpty a.1) := by
  have ours : Presents mem inv r.program r.data r.accounts r.start :=
    { shown with
      sysvars := clock.symm.trans shown.sysvars
      infos := shown.infos.trans (List.map_congr_left fun a member =>
        congrArg CpiAccountSnapshot.of (same a member))
      executable := fun i a info declared found plain =>
        shown.executable i a info declared found ((same a (List.mem_of_getElem? declared)).symm ▸ plain) }
  have here : memReadPubkey mem inv.progKeyPtr = r.program :=
    pubkeyToBytes_injective ((memReadBytes_32_eq_pubkeyToBytes_mem _ _).symm.trans ours.program)
  unfold cpi at run
  rw [ite_eq_left here, ite_eq_left ours] at run
  obtain rfl : r.written mem inv = mem' := congrArg Prod.snd run
  obtain ⟨i, declared⟩ := List.getElem?_of_mem member
  have lengths := congrArg List.length ours.infos
  simp only [List.length_map] at lengths
  obtain ⟨info, found⟩ : ∃ info, inv.infos[i]? = some info :=
    ⟨_, List.getElem?_eq_getElem (lengths ▸ (List.getElem?_eq_some_iff.mp declared).1)⟩
  have inside := List.mem_of_getElem? found
  have eight : (8 : UInt64).toNat = 8 := rfl
  have length (other : CpiAccountInfo) (member' : other ∈ inv.infos) :
      memReadU64 (r.written mem inv) (other.lamportsPtr + 8) = other.dataLen := by
    have low := (ours.placed member').low
    have high := (ours.placed member').high
    refine (word ours member' ?_ ?_).trans (ours.lengths other member').symm
    all_goals rw [u64_add_toNat_noWrap (by omega), eight]
    all_goals omega
  have kept : KeptLength (r.written mem inv) inv info := by
    refine ⟨UInt64.le_iff_toNat_le.mpr (size_at ours declared found ▸ r.small a member), length info inside,
      fun other also shared => ?_⟩
    have entry := (ours.slots other also).entry
    have top : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
    have big : STACK_MEM_HI.toNat < 2 ^ 63 := by decide
    have sixteen : (16 : UInt64).toNat = 16 := rfl
    have stacked : memReadU64 (r.written mem inv) (other.infoPtr + 16) = memReadU64 mem (other.infoPtr + 16) := by
      have at16 : (other.infoPtr + 16).toNat = other.infoPtr.toNat + 16 := by
        rw [u64_add_toNat_noWrap (by omega), sixteen]
      refine SplTokenSpecs.memReadU64_eq_of_span (by omega) fun x inside' => ?_
      have := inside'.2
      exact below ours (by omega)
    rw [stacked, ours.stored other also, ours.lengths other also, shared, ← ours.lengths info inside]
  exact (back i a info declared found writable kept).trans (written_back r ours i a info declared found writable).symm

end RealCall
end Percolator.Core.Proofs

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Core.Proofs.RealCall."
