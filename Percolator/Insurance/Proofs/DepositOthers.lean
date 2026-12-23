import Percolator.Insurance.Proofs.DepositFrame
import LeanSVM.Verify.CpiKeepsOwned

/-!
# Percolator.Insurance.Proofs.DepositOthers

Op 1 `Deposit`: every other account of this program keeps owner, data and lamports, whatever Solana lets the called
program do, and also if that program is linked.
-/
set_option autoImplicit false

namespace Percolator.Insurance.Proofs.DepositOthers

open LeanSVM LeanSVM.Input LeanSVM.Verify LeanSVM.Verify.VerifiedHandler LeanSVM.Verify.VerifiedCpiHandler
open LeanSVM.Verify.MathSpecs LeanSVM.Verify.TxCommitFrame LeanSVM.Verify.ConstructiveChainAuto
open Percolator Percolator.InsuranceModule Percolator.InsuranceModule.Deposit
open DepositRun DepositStages DepositPayment DepositFrame Percolator.Insurance.Audit

variable {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {pid : Pubkey}
  {cpi : VerifyCpiHandler} {post : SvmState} {hB : AgaveTxBounds c ms sg ix} {N : Named hB pid}
  {a : DepositRead} {b : DepositPlan} {mid u t : SvmState} {call : CpiCallArgs}

/-- Where the header of slot `j` and its fields are. -/
structure At (hB : AgaveTxBounds c ms sg ix) (pid : Pubkey) (j : Fin ms.length) : Prop where
  above : STACK_MEM_HI.toNat ≤ ((slots hB pid).slotPtr j.val).toNat
  fits : ((slots hB pid).slotPtr j.val).toNat + 88 + ((slots hB pid).acct j).data.size + 10240 < 2 ^ 64
  owner : ((slots hB pid).slotPtr j.val + 40).toNat = ((slots hB pid).slotPtr j.val).toNat + 40
  lamports : ((slots hB pid).slotPtr j.val + 72).toNat = ((slots hB pid).slotPtr j.val).toNat + 72
  len : ((slots hB pid).slotPtr j.val + 72 + 8).toNat = ((slots hB pid).slotPtr j.val).toNat + 80
  data : ((slots hB pid).slotPtr j.val + 88).toNat = ((slots hB pid).slotPtr j.val).toNat + 88
  size : (UInt64.ofNat ((slots hB pid).acct j).data.size).toNat = ((slots hB pid).acct j).data.size

theorem at_slot (full : ∀ j : Fin ms.length, (slots hB pid).nonDup j = true) (j : Fin ms.length) : At hB pid j := by
  have F := slotFacts (slots hB pid) j.isLt (full j)
  have fits : ((slots hB pid).slotPtr j.val).toNat + 88 + ((slots hB pid).acct j).data.size + 10240 < 2 ^ 64 := F.fits
  have h72 : ((slots hB pid).slotPtr j.val + 72).toNat = ((slots hB pid).slotPtr j.val).toNat + 72 :=
    u64_add_ofNat_toNat_noWrap (k := 72) (by omega)
  refine ⟨F.above, fits, u64_add_ofNat_toNat_noWrap (k := 40) (by omega), h72, ?_,
    u64_add_ofNat_toNat_noWrap (k := 88) (by omega), ?_⟩
  · exact (u64_add_ofNat_toNat_noWrap (k := 8) (by omega)).trans (by omega)
  · rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]

/-- The bytes of slot `i` that belong to the account: owner, lamports, length and data. -/
def Bytes (hB : AgaveTxBounds c ms sg ix) (pid : Pubkey) (i : Fin ms.length) (x : Ptr) : Prop :=
  ((slots hB pid).slotPtr i.val).toNat + 40 ≤ x.toNat ∧
    x.toNat < ((slots hB pid).slotPtr i.val).toNat + 88 + ((slots hB pid).acct i).data.size

/-- A field of one passed account is no byte of another account. -/
theorem apart_other (full : ∀ j : Fin ms.length, (slots hB pid).nonDup j = true)
    {i j : Fin ms.length} (hij : j ≠ i) {info : CpiAccountInfo}
    (hOwner : info.ownerPtr = (slots hB pid).slotPtr j.val + 40)
    (hLam : info.lamportsPtr = (slots hB pid).slotPtr j.val + 72)
    (hData : info.dataPtr = (slots hB pid).slotPtr j.val + 88)
    (hLen : info.dataLen = UInt64.ofNat ((slots hB pid).acct j).data.size)
    (hStack : (info.infoPtr + 16).toNat + 8 ≤ STACK_MEM_HI.toNat) {x : Ptr} (hx : Bytes hB pid i x) :
    ¬ inSpan info.lamportsPtr 8 x ∧ ¬ CpiOwnerBytes info x := by
  have J := at_slot full j
  have I := at_slot full i
  have hInc : MAX_PERMITTED_DATA_INCREASE.toNat = 10240 := rfl
  have hInc' : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
  have h8 : (8 : UInt64).toNat = 8 := rfl
  have h32 : (32 : UInt64).toNat = 32 := rfl
  have hApart : SlotDisjoint (slots hB pid) i j := slotDisjoint hij.symm (full i) (full j)
  unfold SlotDisjoint at hApart
  have a1 := J.fits
  have a2 := J.owner
  have a3 := J.lamports
  have a4 := J.len
  have a5 := J.data
  have a6 := J.size
  have a7 := I.above
  obtain ⟨x1, x2⟩ := hx
  unfold CpiOwnerBytes inSpan inSpanNat
  rw [hOwner, hLam, hData, hLen, a2, a3, a4, a5, a6, hInc, h8, h32]
  constructor
  · omega
  · omega

/-- The call keeps every byte of an account of ours but its lamports, and those do not fall. -/
theorem call_keeps_ours (full : ∀ j : Fin ms.length, (slots hB pid).nonDup j = true)
    (A : AtCall N a b mid u t call)
    (hHead : ∀ (j : Fin ms.length) (x : Ptr), ((slots hB pid).slotPtr j.val).toNat ≤ x.toNat →
      x.toNat < ((slots hB pid).slotPtr j.val).toNat + 88 → u.mem x = (slots hB pid).sPre.mem x)
    (policy : CpiPolicyNested pid u.cpiHandler) (unlinked : PinnedUnlinked u.linkedCalleeProgs)
    (hNe : (named N).key core ≠ pid) (i : Fin ms.length) (own : ((slots hB pid).acct i).owner = pid) :
    (∀ x, Bytes hB pid i x → ¬ inSpan ((slots hB pid).slotPtr i.val + 72) 8 x → t.mem x = u.mem x) ∧
      (u.readU64 ((slots hB pid).slotPtr i.val + 72)).toNat ≤
        (t.readU64 ((slots hB pid).slotPtr i.val + 72)).toNat := by
  have h8 : (8 : UInt64).toNat = 8 := rfl
  have h32 : (32 : UInt64).toNat = 32 := rfl
  have hInc : MAX_PERMITTED_DATA_INCREASE.toNat = 10240 := rfl
  have I := at_slot full i
  have sentAt : ∀ info ∈ (call.inv u).infos, ∃ j : Fin ms.length, info.keyPtr = (slots hB pid).slotPtr j.val + 8 ∧
      info.ownerPtr = (slots hB pid).slotPtr j.val + 40 ∧ info.lamportsPtr = (slots hB pid).slotPtr j.val + 72 ∧
      info.dataPtr = (slots hB pid).slotPtr j.val + 88 ∧
      info.dataLen = UInt64.ofNat ((slots hB pid).acct j).data.size := A.inSlots
  have notSelf : ¬ isProgInv pid u.mem (call.inv u) := fun h =>
    hNe (A.callee.symm.trans ((isProgInv_iff_readPubkey pid u (call.inv u)).mp h))
  have flat : ∀ info ∈ (call.inv u).infos, CpiNoWrap info := by
    intro info hIn
    obtain ⟨j, _, hOwner, hLam, hData, hLen⟩ := sentAt info hIn
    have hS := A.onStack info hIn
    have J := at_slot full j
    have a1 := J.fits
    have a2 := J.owner
    have a3 := J.lamports
    have a5 := J.data
    have a6 := J.size
    have hHi : STACK_MEM_HI.toNat < 2 ^ 63 := by decide
    refine ⟨?_, ?_, by omega, ?_, ?_⟩
    · rw [hLam]
      omega
    · rw [hOwner]
      omega
    · rw [hLen, hInc]
      change (UInt64.ofNat ((slots hB pid).acct j).data.size).toNat + _ < _
      omega
    · rw [hData, hLen, hInc]
      change ((slots hB pid).slotPtr j.val + 88).toNat + (UInt64.ofNat ((slots hB pid).acct j).data.size).toNat + _ ≤ _
      omega
  have ours {info : CpiAccountInfo} (h : info.ownerPtr = (slots hB pid).slotPtr i.val + 40) :
      OwnedByProg pid u.mem info := by
    have hKey : memReadPubkey u.mem info.ownerPtr = pid := by
      rw [h]
      refine Eq.trans ?_ ((slotFacts (slots hB pid) i.isLt (full i)).owner.trans own)
      have a1 := I.fits
      have a2 := I.owner
      refine readPubkey_eq_of_memEqRange (s1 := u) (by omega) fun x hx => ?_
      have h1 := hx.1
      have h2 := hx.2
      exact hHead i x (by omega) (by omega)
    exact ⟨congrArg Pubkey.w0 hKey, congrArg Pubkey.w1 hKey, congrArg Pubkey.w2 hKey, congrArg Pubkey.w3 hKey⟩
  have other {info : CpiAccountInfo} (hIn : info ∈ (call.inv u).infos) {j : Fin ms.length} (hij : j ≠ i)
      (hAt : info.ownerPtr = (slots hB pid).slotPtr j.val + 40 ∧ info.lamportsPtr = (slots hB pid).slotPtr j.val + 72 ∧
        info.dataPtr = (slots hB pid).slotPtr j.val + 88 ∧
        info.dataLen = UInt64.ofNat ((slots hB pid).acct j).data.size)
      {x : Ptr} (hx : Bytes hB pid i x) : ¬ inSpan info.lamportsPtr 8 x ∧ ¬ CpiOwnerBytes info x :=
    apart_other full hij hAt.1 hAt.2.1 hAt.2.2.1 hAt.2.2.2 (A.onStack info hIn) hx
  have lamBytes (k : Nat) (hk : k < 8) : ((slots hB pid).slotPtr i.val + 72 + UInt64.ofNat k).toNat =
      ((slots hB pid).slotPtr i.val).toNat + 72 + k := by
    have a1 := I.fits
    have a3 := I.lamports
    rw [u64_add_ofNat_toNat_noWrap (by omega), a3]
  have lamIn (k : Nat) (hk : k < 8) : Bytes hB pid i ((slots hB pid).slotPtr i.val + 72 + UInt64.ofNat k) := by
    have h := lamBytes k hk
    exact ⟨by omega, by omega⟩
  constructor
  · intro x hx hNot
    refine call_keeps_bytes A.ran policy unlinked notSelf flat fun info hIn _ => ?_
    obtain ⟨j, _, hAt⟩ := sentAt info hIn
    by_cases hij : j = i
    · subst hij
      exact ⟨hAt.2.1 ▸ hNot, fun h => absurd (ours hAt.1) h⟩
    · exact ⟨(other hIn hij hAt hx).1, fun _ => (other hIn hij hAt hx).2⟩
  · by_cases hSent : ∃ info ∈ (call.inv u).infos, cpiMetaAllowsWrite u.mem (call.inv u) info = true ∧
        info.lamportsPtr = (slots hB pid).slotPtr i.val + 72 ∧ info.ownerPtr = (slots hB pid).slotPtr i.val + 40
    · obtain ⟨info, hIn, hWr, hLam, hOwn⟩ := hSent
      have h := call_keeps_lamports A.ran policy unlinked notSelf flat hIn hWr (ours hOwn) ?_ ?_ ?_
      · rw [hLam] at h
        exact h
      · intro o hO _ k hk
        rw [hLam]
        obtain ⟨j, _, hAt⟩ := sentAt o hO
        by_cases hij : j = i
        · subst hij
          have a4 := I.len
          have a2 := I.owner
          have a5 := I.data
          have a7 := I.above
          have hS := A.onStack o hO
          have hK := lamBytes k hk
          unfold CpiOwnerBytes inSpan inSpanNat
          rw [hAt.1, hAt.2.1, hAt.2.2.1, a2, a4, a5, hK, h8, h32]
          omega
        · exact (other hO hij hAt (lamIn k hk)).2
      · intro o hO _ hDiff k hk
        rw [hLam] at hDiff ⊢
        obtain ⟨j, _, hAt⟩ := sentAt o hO
        by_cases hij : j = i
        · subst hij
          exact absurd hAt.2.1 hDiff
        · exact (other hO hij hAt (lamIn k hk)).1
      · intro o hO _ hSame
        rw [hLam] at hSame
        obtain ⟨j, _, hAt⟩ := sentAt o hO
        by_cases hij : j = i
        · subst hij
          exact ours hAt.1
        · refine absurd ?_ (other hO hij hAt (lamIn 0 (by decide))).1
          have h0 := lamBytes 0 (by decide)
          have a3 := I.lamports
          unfold inSpan
          rw [hSame, h0, a3, h8]
          omega
    · refine Nat.le_of_eq (congrArg UInt64.toNat (readU64_eq_of_mem_eq fun k hk => ?_).symm)
      refine call_keeps_bytes A.ran policy unlinked notSelf flat fun info hIn hWr => ?_
      obtain ⟨j, _, hAt⟩ := sentAt info hIn
      by_cases hij : j = i
      · subst hij
        exact absurd ⟨info, hIn, hWr, hAt.2.1, hAt.1⟩ hSent
      · exact ⟨(other hIn hij hAt (lamIn k hk)).1, fun _ => (other hIn hij hAt (lamIn k hk)).2⟩

/-- Every other account of ours with lamports keeps owner and data, and its lamports do not fall. -/
theorem others_kept {linked : List (List UInt8)} (N : Named hB pid) (ten : ms.length = 10)
    (hIx : 0 < ix.size) (hOp : byteArrayRead ix 0 = 1) (policy : CpiPolicyNested pid cpi)
    (unlinked : PinnedUnlinked linked) (hRun : dispatch ACC_MEM_LO (start c ms sg ix pid cpi linked) = .ok () post)
    {k : Pubkey} (hk0 : k ≠ (named N).key pool) (hk1 : k ≠ (named N).key receipt) {r : ChainAcct}
    (hAt : c.accts k = some r) (hOwn : r.owner = pid) (hLive : r.lamports ≠ 0) :
    ((commitTx c ms sg post).acctOrEmpty k).owner = pid ∧ ((commitTx c ms sg post).acctOrEmpty k).data = r.data ∧
      r.lamports ≤ ((commitTx c ms sg post).acctOrEmpty k).lamports := by
  cases hWr : metaIsWritable ms k with
  | false =>
    unfold Chain.acctOrEmpty
    rw [commitTx_readOnly_eq c ms sg post hWr, hAt]
    exact ⟨hOwn, rfl, UInt64.le_refl _⟩
  | true =>
  have hIn : k ∈ ms.map TxAccMeta.key := by
    unfold metaIsWritable at hWr
    obtain ⟨m, hm, h⟩ := List.any_eq_true.mp hWr
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    exact List.mem_map.mpr ⟨m, hm, h.1⟩
  have full := all_full N ten
  obtain ⟨m, hm, hKey⟩ := List.mem_map.mp hIn
  obtain ⟨n, hn, hGet⟩ := List.getElem_of_mem hm
  have hKeyAt : (slots hB pid).key ⟨n, hn⟩ = k := (congrArg TxAccMeta.key hGet).trans hKey
  generalize hi : (⟨n, hn⟩ : Fin ms.length) = i at hKeyAt
  have hAcct : (slots hB pid).acct i = r := by
    unfold TxSlotBundle.acct Chain.acctOrEmpty
    rw [hKeyAt, hAt]
  obtain ⟨_, a, b, w, mid, t, _, _, hSat, hRead, _, W, hMid, M, hCall, hMem⟩ :=
    ran (cpi := cpi) (linked := linked) (post := post) hB hIx hOp hRun
  have hP : InsPoolOff.size.toNat ≤ ((named N).acct pool).data.size := AccountSpec.Sat.minSize_le (hSat _ (.head _))
  have hR : InsRecOff.size.toNat ≤ ((named N).acct receipt).data.size :=
    AccountSpec.Sat.minSize_le (hSat _ (.tail _ (.head _)))
  have hSelf := (DepositMeaning.read_ok hRead).1
  obtain ⟨u, call, A⟩ := at_call M hP hR full hCall
  obtain ⟨m1, h1⟩ := writeWords_mem ((slots hB pid).dataPtr 0) w (deposit.fields₁ a c.slot b).words
  obtain ⟨m2, h2⟩ := writeWords_mem ((slots hB pid).dataPtr 1) { w with mem := m1 }
    (deposit.fields₂ a c.slot b).words
  rw [h1, h2] at hMid
  have hHandler : u.cpiHandler = cpi := A.handler.trans (hMid ▸ W.handler)
  have hLinked : u.linkedCalleeProgs = linked := A.linked.trans (hMid ▸ W.linked)
  have hStack : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
  have I := at_slot full i
  have hHead (j : Fin ms.length) (x : Ptr) (l1 : ((slots hB pid).slotPtr j.val).toNat ≤ x.toNat)
      (l2 : x.toNat < ((slots hB pid).slotPtr j.val).toNat + 88) : u.mem x = (slots hB pid).sPre.mem x :=
    (A.mem x (Nat.le_trans (at_slot full j).above l1)).trans (header_same M hP hR full j l1 l2)
  obtain ⟨keeps, lam⟩ := call_keeps_ours full A hHead (hHandler.symm ▸ policy) (hLinked.symm ▸ unlinked) hSelf i
    ((congrArg ChainAcct.owner hAcct).trans hOwn)
  have a1 := I.fits
  have a2 := I.owner
  have a3 := I.lamports
  have a5 := I.data
  have a7 := I.above
  have h8 : (8 : UInt64).toNat = 8 := rfl
  have h32 : (32 : UInt64).toNat = 32 := rfl
  have out {j : Fin ms.length} (hij : i ≠ j) {x : Ptr} (hx : Bytes hB pid i x) :
      ¬ (((slots hB pid).slotPtr j.val).toNat + 88 ≤ x.toNat ∧
        x.toNat < ((slots hB pid).slotPtr j.val).toNat + 88 + ((slots hB pid).acct j).data.size) := by
    have hApart : SlotDisjoint (slots hB pid) i j := slotDisjoint hij (full i) (full j)
    unfold SlotDisjoint at hApart
    obtain ⟨x1, x2⟩ := hx
    omega
  have ne (j : Fin 10) (h : k ≠ (named N).key j) : i ≠ prefixIndex 10 N.len j := fun e =>
    h (hKeyAt.symm.trans (congrArg (slots hB pid).key e))
  have same (x : Ptr) (hx : Bytes hB pid i x) (hNot : ¬ inSpan ((slots hB pid).slotPtr i.val + 72) 8 x) :
      post.mem x = (slots hB pid).sPre.mem x := by
    have hHi : STACK_MEM_HI.toNat ≤ x.toNat := by
      have := hx.1
      omega
    refine (congrFun hMem x).trans ((keeps x hx hNot).trans ((A.mem x hHi).trans ?_))
    have hAtP : ((slots hB pid).dataPtr 0).toNat = (addr hB pid pool).toNat + 88 := data_at N pool
    have hAtR : ((slots hB pid).dataPtr 1).toNat = (addr hB pid receipt).toNat + 88 := data_at N receipt
    have hFit := addr_fits N pool
    have hSz : InsPoolOff.size.toNat = 168 := rfl
    have hRz : InsRecOff.size.toNat = 136 := rfl
    have hTot : ((slots hB pid).dataPtr 0 + InsPoolOff.totalShares).toNat =
        ((slots hB pid).dataPtr 0).toNat + 16 :=
      u64_add_toNat_noWrap (by
        change _ + 16 < _
        omega)
    refine M.mem x hHi (fun h => out (ne pool hk0) hx ?_) fun h => out (ne receipt hk1) hx ?_
    · have l1 := h.1
      have l2 := h.2
      change (addr hB pid pool).toNat + 88 ≤ _ ∧
        _ < (addr hB pid pool).toNat + 88 + ((named N).acct pool).data.size
      omega
    · have l1 := h.1
      have l2 := h.2
      change (addr hB pid receipt).toNat + 88 ≤ _ ∧
        _ < (addr hB pid receipt).toNat + 88 + ((named N).acct receipt).data.size
      omega
  have F := slotFacts (slots hB pid) i.isLt (full i)
  have lam0 : u.readU64 ((slots hB pid).slotPtr i.val + 72) = r.lamports := by
    refine Eq.trans ?_ (F.lamports.trans (congrArg ChainAcct.lamports hAcct))
    refine readU64_eq_of_memEqRange (by omega) fun x hx => ?_
    have l1 := hx.1
    have l2 := hx.2
    exact hHead i x (by omega) (by omega)
  have lamPost : r.lamports ≤ post.readU64 ((slots hB pid).slotPtr i.val + 72) := by
    rw [← lam0, readU64_eq_of_mem_eq (s1 := post) (s2 := t) fun _ _ => congrFun hMem _]
    exact UInt64.le_iff_toNat_le.mpr lam
  have hOwner : accOwner post ((slots hB pid).slotPtr i.val) = ((slots hB pid).acct i).owner := by
    refine Eq.trans ?_ F.owner
    refine readPubkey_eq_of_memEqRange (s1 := post) (show ((slots hB pid).slotPtr i.val + 40).toNat + 32 ≤ _ by omega)
      fun x hx => ?_
    have l1 : ((slots hB pid).slotPtr i.val + 40).toNat ≤ x.toNat := hx.1
    have l2 : x.toNat < ((slots hB pid).slotPtr i.val + 40).toNat + 32 := hx.2
    exact same x ⟨by omega, by omega⟩ fun h => by
      have := h.1
      omega
  have h80 : ((slots hB pid).slotPtr i.val + ABI.accDataLenOffset).toNat = ((slots hB pid).slotPtr i.val).toNat + 80 :=
    u64_add_ofNat_toNat_noWrap (k := 80) (by omega)
  have hLen : (post.readU64 ((slots hB pid).slotPtr i.val + ABI.accDataLenOffset)).toNat =
      ((slots hB pid).acct i).data.size := by
    refine Eq.trans (congrArg UInt64.toNat (Eq.trans ?_ F.dataLen)) I.size
    refine readU64_eq_of_memEqRange (by omega) fun x hx => ?_
    have l1 := hx.1
    have l2 := hx.2
    exact same x ⟨by omega, by omega⟩ fun h => by
      have := h.2
      omega
  have back := readback_of_fields ⟨full i, hKeyAt.symm ▸ hWr⟩ (sPost := post) (fun h0 => hLive
    (UInt64.le_antisymm (h0 ▸ lamPost) UInt64.zero_le)) hOwner hLen
  rw [← hKeyAt]
  refine ⟨back.owner_eq.trans ((congrArg ChainAcct.owner hAcct).trans hOwn), ?_, ?_⟩
  · refine back.data_eq.trans (Eq.trans ?_ (congrArg ChainAcct.data hAcct))
    refine HandlerCpiWriteback.readByteArray_eq_of_bytes rfl fun off h => ?_
    refine Eq.trans ?_ (F.data off h)
    have hOff : ((slots hB pid).slotPtr i.val + 88 + UInt64.ofNat off).toNat =
        ((slots hB pid).slotPtr i.val).toNat + 88 + off := by
      rw [u64_add_ofNat_toNat_noWrap (by omega), a5]
    exact same _ ⟨Nat.le_trans (by omega) (Nat.le_of_eq hOff.symm), hOff ▸ (by omega)⟩ fun l => by
      have h3 : ((slots hB pid).slotPtr i.val + 88 + UInt64.ofNat off).toNat <
        ((slots hB pid).slotPtr i.val + 72).toNat + (8 : UInt64).toNat := l.2
      omega
  · rw [back.lamports_eq_read]
    exact lamPost

end Percolator.Insurance.Proofs.DepositOthers
