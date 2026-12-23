import Percolator.Insurance.Proofs.DepositBooks
import Percolator.Insurance.Proofs.InsuranceCpiClean

/-!
# Percolator.Insurance.Proofs.DepositFrame

Op 1 `Deposit`: the accounts afterwards. The pool and the receipt keep owner and size, and every other account of
this program keeps owner and data, whatever answers the call.
-/
set_option autoImplicit false

namespace Percolator.Insurance.Proofs.DepositFrame

open LeanSVM LeanSVM.Input LeanSVM.Verify LeanSVM.Verify.VerifiedHandler LeanSVM.Verify.VerifiedCpiHandler
open LeanSVM.Verify.HandlerContract LeanSVM.Verify.MathSpecs LeanSVM.Verify.FrameAuto LeanSVM.Verify.TxCommitFrame
open LeanSVM.Verify.ConstructiveChainAuto LeanSVM.Verify.DslBoundCpiExt LeanSVM.Verify.DslCpiBind
open Percolator Percolator.InsuranceModule Percolator.InsuranceModule.Deposit
open LeanSVM.Verify.CallStages
open DepositRun DepositStages DepositPayment Percolator.Insurance.Audit

variable {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {pid : Pubkey}
  {cpi : VerifyCpiHandler} {post : SvmState} {hB : AgaveTxBounds c ms sg ix} {N : Named hB pid}
  {a : DepositRead} {b : DepositPlan} {w mid t : SvmState}

/-- The seven accounts passed to Core, in order, as positions in the transaction. -/
abbrev sent (N : Named hB pid) : List (Fin ms.length) :=
  [prefixIndex 10 N.len dex, prefixIndex 10 N.len mkt, prefixIndex 10 N.len owner, prefixIndex 10 N.len src,
    prefixIndex 10 N.len mint, prefixIndex 10 N.len vault, prefixIndex 10 N.len token]

theorem sent_nodup (N : Named hB pid) : (sent N).Nodup := by
  have h : ((sent N).map Fin.val).Pairwise (· ≠ ·) := by
    change [3, 4, 2, 5, 6, 7, 8].Pairwise (· ≠ ·)
    decide
  exact (List.pairwise_map.mp h).imp fun h e => h (congrArg Fin.val e)

theorem infos_get (s : SvmState) (p : Ptr) (views : List AccountView) (k : Nat)
    (h : k < (expectedCpiInfosList s p views).length) (h' : k < views.length) :
    (expectedCpiInfosList s p views)[k] = expectedCpiInfo s (p + UInt64.ofNat (56 * k)) views[k] := by
  induction views generalizing p k with
  | nil => exact absurd h' (Nat.not_lt_zero _)
  | cons v rest ih =>
    cases k with
    | zero =>
      change expectedCpiInfo s p v = expectedCpiInfo s (p + 0) v
      rw [u64_add_0]
    | succ k =>
      refine (ih (p + 56) k (Nat.lt_of_succ_lt_succ h) (Nat.lt_of_succ_lt_succ h')).trans ?_
      have hAt : p + 56 + UInt64.ofNat (56 * k) = p + UInt64.ofNat (56 * (k + 1)) := by
        rw [UInt64.add_assoc, Nat.mul_succ, Nat.add_comm, UInt64.ofNat_add]
        rfl
      rw [hAt]
      rfl

/-- Core is called with every account header as the runtime laid it out. -/
theorem all_full (N : Named hB pid) (ten : ms.length = 10) (j : Fin ms.length) :
    (slots hB pid).nonDup j = true := N.full ⟨j.val, ten ▸ j.isLt⟩

theorem header_same (M : Mid N a b mid) (hP : InsPoolOff.size.toNat ≤ ((named N).acct pool).data.size)
    (hR : InsRecOff.size.toNat ≤ ((named N).acct receipt).data.size)
    (full : ∀ j : Fin ms.length, (slots hB pid).nonDup j = true)
    (j : Fin ms.length) {x : Ptr} (h1 : ((slots hB pid).slotPtr j.val).toNat ≤ x.toNat)
    (h2 : x.toNat < ((slots hB pid).slotPtr j.val).toNat + 88) : mid.mem x = (slots hB pid).sPre.mem x := by
  have off (i : Fin 10) (h3 : (addr hB pid i).toNat + 88 ≤ x.toNat)
      (h4 : x.toNat < (addr hB pid i).toNat + 88 + ((named N).acct i).data.size) : False := by
    by_cases hij : j = prefixIndex 10 N.len i
    · subst hij
      change x.toNat < (addr hB pid i).toNat + 88 at h2
      omega
    · have h : ((slots hB pid).slotPtr j.val).toNat + 88 + ((slots hB pid).acct j).data.size +
            ABI.maxPermittedDataIncrease.toNat ≤ (addr hB pid i).toNat ∨
          (addr hB pid i).toNat + 88 + ((named N).acct i).data.size + ABI.maxPermittedDataIncrease.toNat ≤
            ((slots hB pid).slotPtr j.val).toNat :=
        slotDisjoint (b := slots hB pid) (i := j) (j := prefixIndex 10 N.len i) hij (full j) (full _)
      omega
  have hStack : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
  have hLo := ((slots hB pid).slot_info (full j)).1
  have hAtP : ((slots hB pid).dataPtr 0).toNat = (addr hB pid pool).toNat + 88 := data_at N pool
  have hAtR : ((slots hB pid).dataPtr 1).toNat = (addr hB pid receipt).toNat + 88 := data_at N receipt
  have hFit := addr_fits N pool
  have hSz : InsPoolOff.size.toNat = 168 := rfl
  have hRz : InsRecOff.size.toNat = 136 := rfl
  have hTot : ((slots hB pid).dataPtr 0 + InsPoolOff.totalShares).toNat = ((slots hB pid).dataPtr 0).toNat + 16 :=
    u64_add_toNat_noWrap (by
      change _ + 16 < _
      omega)
  refine M.mem x (by omega) (fun h => off pool ?_ ?_) fun h => off receipt ?_ ?_
  all_goals
    have h3 := h.1
    have h4 := h.2
    omega

/-- The call to Core, stage by stage. -/
theorem call_stages (M : Mid N a b mid) (hCall : depositCpi.toAfter a c.slot b (cursor N) mid = .ok () t) :
    ∃ m u call, Stages (.field pool InsPoolOff.percolatorProg) 544 72 (addr hB pid core) (depositCpi.data a c.slot b)
      (depositCpi.entries a c.slot b) (cursor N) mid m u t call := by
  have hStack : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
  have hSp := M.sp
  exact stages (s := mid) (t := t) (ix := depositCpi.data a c.slot b)
    (entries := depositCpi.entries a c.slot b) (ixReserve := 72) (reserve := 544) (by decide) (show 9 ≤ 72 by decide)
    (by decide) (show 40 + 72 * 7 ≤ 544 by decide) (by
      rw [hSp]
      decide) (by
      intro e _
      have := addr_fits N e.1
      refine ⟨addr_lo N e.1, ?_⟩
      change (addr hB pid e.1).toNat + 88 ≤ _
      omega) hCall

/-- The state at the call to Core, for a run started under any CPI environment. -/
structure AtCall (N : Named hB pid) (a : DepositRead) (b : DepositPlan) (mid u t : SvmState) (call : CpiCallArgs) :
    Prop where
  mem : ∀ x : Ptr, STACK_MEM_HI.toNat ≤ x.toNat → u.mem x = mid.mem x
  infosEnd : call.infosPtr.toNat + 56 * call.infosLen.toNat ≤ STACK_MEM_HI.toNat
  callee : memReadPubkey u.mem (call.inv u).progKeyPtr = (named N).key core
  len : (call.inv u).dataLen = 9
  op : u.mem (call.inv u).dataPtr = a.op
  clean : LocalTxSetup c ms sg ix pid → CpiInfosClean u.mem (call.inv u).infos
  inSlots : ∀ info ∈ (call.inv u).infos, ∃ j : Fin ms.length, info.keyPtr = (slots hB pid).slotPtr j.val + 8 ∧
    info.ownerPtr = (slots hB pid).slotPtr j.val + 40 ∧ info.lamportsPtr = (slots hB pid).slotPtr j.val + 72 ∧
    info.dataPtr = (slots hB pid).slotPtr j.val + 88 ∧
    info.dataLen = UInt64.ofNat ((slots hB pid).acct j).data.size
  onStack : ∀ info ∈ (call.inv u).infos, (info.infoPtr + 16).toNat + 8 ≤ STACK_MEM_HI.toNat
  linked : u.linkedCalleeProgs = mid.linkedCalleeProgs
  handler : u.cpiHandler = mid.cpiHandler
  privileges : u.callerSlotPrivileges = mid.callerSlotPrivileges
  ran : CpiStep call 0 u t
  resume : ∀ cpi linked t', CpiStep call 0 (LinkedCpiAuto.swapCpi cpi linked u) t' →
    depositCpi.toAfter a c.slot b (cursor N) (LinkedCpiAuto.swapCpi cpi linked mid) = .ok () t'

theorem at_call (M : Mid N a b mid) (hP : InsPoolOff.size.toNat ≤ ((named N).acct pool).data.size)
    (hR : InsRecOff.size.toNat ≤ ((named N).acct receipt).data.size)
    (full : ∀ j : Fin ms.length, (slots hB pid).nonDup j = true)
    (hCall : depositCpi.toAfter a c.slot b (cursor N) mid = .ok () t) : ∃ u call, AtCall N a b mid u t call := by
  have hStack : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
  have hSp := M.sp
  obtain ⟨m, u, call, T⟩ := call_stages M hCall
  have hSpM : m.stackSp = STACK_MEM_HI - 40 - 72 := by rw [T.sp, hSp]
  have mem (x : Ptr) (hx : STACK_MEM_HI.toNat ≤ x.toNat) : u.mem x = mid.mem x := by
    have h1 : (STACK_MEM_HI - 40 - 72).toNat ≤ STACK_MEM_HI.toNat := by decide
    have h2 : (STACK_MEM_HI - 40).toNat ≤ STACK_MEM_HI.toNat := by decide
    exact (T.wire.above x (by
      rw [hSpM]
      omega)).trans (T.above x (by
      rw [hSp]
      omega))
  have hLen : call.infosLen = 7 := T.infosLen
  have hInfos : (call.inv u).infos = expectedCpiInfosList m call.infosPtr
    ((sent N).map fun j => (slots hB pid).slotPtr j.val) := T.wire.infos
  have hEnd : call.infosPtr.toNat + 56 * 7 ≤ STACK_MEM_HI.toNat := T.wire.infosEnd
  have hCount : (call.inv u).infos.length = (sent N).length := by
    rw [hInfos, expectedCpiInfosList_length, List.length_map]
  have hAt (k : Nat) (h : k < (call.inv u).infos.length) (h' : k < (sent N).length) :
      let info := (call.inv u).infos[k]
      let j := (sent N)[k]
      info.infoPtr = call.infosPtr + UInt64.ofNat (56 * k) ∧ info.keyPtr = (slots hB pid).slotPtr j.val + 8 ∧
      info.ownerPtr = (slots hB pid).slotPtr j.val + 40 ∧ info.lamportsPtr = (slots hB pid).slotPtr j.val + 72 ∧
      info.dataPtr = (slots hB pid).slotPtr j.val + 88 ∧
      info.dataLen = UInt64.ofNat ((slots hB pid).acct j).data.size := by
    have hGet : (call.inv u).infos[k] = expectedCpiInfo m (call.infosPtr + UInt64.ofNat (56 * k))
        ((slots hB pid).slotPtr (sent N)[k].val) := by
      refine (List.getElem_of_eq hInfos h).trans ((infos_get _ _ _ _ _ ?_).trans ?_)
      · exact Nat.lt_of_lt_of_eq h' (List.length_map _).symm
      · rw [List.getElem_map]
    dsimp only
    rw [hGet]
    refine ⟨rfl, rfl, rfl, rfl, rfl, ?_⟩
    generalize (sent N)[k] = j
    have hInfo := (slots hB pid).slot_info (full j)
    have h80 : ((slots hB pid).slotPtr j.val + ABI.accDataLenOffset).toNat =
        ((slots hB pid).slotPtr j.val).toNat + 80 :=
      u64_add_ofNat_toNat_noWrap (k := 80) (by omega)
    have h8 : (8 : UInt64).toNat = 8 := rfl
    refine Eq.trans ?_ (slotFacts (slots hB pid) j.isLt (full j)).dataLen
    refine readU64_eq_of_memEqRange (by omega) fun x hx => ?_
    have h1 := hx.1
    have h2 := hx.2
    refine (T.above x ?_).trans (header_same M hP hR full j (by omega) (by omega))
    have h3 : (STACK_MEM_HI - 40).toNat ≤ STACK_MEM_HI.toNat := by decide
    rw [hSp]
    omega
  have hKey := key_at N core
  have hFit := addr_fits N core
  have hLo := addr_lo N core
  refine ⟨u, call, mem, ?_, ?_, T.wire.dataLen, ?_, ?_, ?_, ?_, T.linked, T.handler, T.privileges, T.signed.run,
    fun cpi linked t' h => T.resume cpi linked _ t' h⟩
  · rw [hLen]
    exact hEnd
  · rw [T.wire.programPtr]
    refine Eq.trans ?_ (addr_facts N core).key
    have hNW : (AccountView.keyPtr (addr hB pid core)).toNat + 32 ≤ 2 ^ 64 := by omega
    refine readPubkey_eq_of_memEqRange (s1 := u) hNW fun x hx => ?_
    have h1 : (AccountView.keyPtr (addr hB pid core)).toNat ≤ x.toNat := hx.1
    have h2 : x.toNat < (AccountView.keyPtr (addr hB pid core)).toNat + 32 := hx.2
    exact (mem x (by omega)).trans (mid_same M (i := core) ⟨by omega, by omega⟩ (Or.inl (by omega)))
  · rw [T.wire.dataPtr]
    dsimp only
    rw [T.wire.above _ (by
      rw [T.sp]
      exact Nat.le_refl _)]
    have h : memReadBytes m.mem (mid.stackSp - 72) 9 = a.op :: u64ToLeBytes a.amount := T.bytes
    exact (List.cons.inj h).1
  · intro S
    refine cpiInfosClean_of_slots S (base := call.infosPtr) (js := sent N) hCount hEnd (sent_nodup N)
      (fun j => ?_) fun k => hAt k.val k.isLt (hCount ▸ k.isLt)
    have hInfo := (slots hB pid).slot_info (full j)
    exact ((mem _ (by omega)).trans (header_same M hP hR full j (Nat.le_refl _) (by omega))).trans
      (slotFacts (slots hB pid) j.isLt (full j)).marker
  · intro info hMem
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hMem
    exact ⟨_, (hAt k hk (hCount ▸ hk)).2⟩
  · intro info hMem
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hMem
    have h7 : k < 7 := Nat.lt_of_lt_of_eq hk hCount
    have hHi : STACK_MEM_HI.toNat < 2 ^ 63 := by decide
    have h1 : (call.infosPtr + UInt64.ofNat (56 * k)).toNat = call.infosPtr.toNat + 56 * k :=
      u64_add_ofNat_toNat_noWrap (by omega)
    have h2 : (call.infosPtr + UInt64.ofNat (56 * k) + 16).toNat = (call.infosPtr + UInt64.ofNat (56 * k)).toNat + 16 :=
      u64_add_ofNat_toNat_noWrap (k := 16) (by omega)
    rw [(hAt k hk (hCount ▸ hk)).1]
    omega

/-- Accounts beyond the first two keep owner and data if ours, and never become ours. -/
theorem others_same (S : LocalTxSetup c ms sg ix pid) (M : Mid N a b mid)
    (hP : InsPoolOff.size.toNat ≤ ((named N).acct pool).data.size)
    (hR : InsRecOff.size.toNat ≤ ((named N).acct receipt).data.size) {u : SvmState} {call : CpiCallArgs}
    (A : AtCall N a b mid u t call) (hLinked : mid.linkedCalleeProgs = []) (hHandler : mid.cpiHandler = cpi)
    (hPriv : mid.callerSlotPrivileges = (serializeTxWithCpi c ms sg ix pid cpi).callerSlotPrivileges)
    (hOp : a.op = IxOp.depositInsurance ∨ a.op = IxOp.depositBuffer) (hMem : post.mem = t.mem) (i : Fin ms.length)
    (hi : 2 ≤ i.val) : SlotPostInv (cpi := cpi) S ((named N).key core) i post := by
  have h2 : 2 ≤ ms.length := Nat.le_trans (by decide) N.len
  have hAtP : ((slots hB pid).dataPtr 0).toNat = (addr hB pid pool).toNat + 88 := data_at N pool
  have hFit := addr_fits N pool
  have hSz : InsPoolOff.size.toNat = 168 := rfl
  have hTot : ((slots hB pid).dataPtr 0 + InsPoolOff.totalShares).toNat = ((slots hB pid).dataPtr 0).toNat + 16 :=
    u64_add_toNat_noWrap (by
      change _ + 16 < _
      omega)
  have only : MemOnlyIn (StkOr01 S h2) (serializeTxWithCpi c ms sg ix pid cpi) u := by
    refine ⟨A.linked.trans hLinked, A.handler.trans hHandler, A.privileges.trans hPriv, fun x hx => ?_⟩
    have hHi : STACK_MEM_HI.toNat ≤ x.toNat := Nat.le_of_not_lt fun h => hx (Or.inl h)
    refine (A.mem x hHi).trans (M.mem x hHi (fun h => hx (Or.inr (Or.inl ?_))) fun h => hx (Or.inr (Or.inr ?_)))
    · have h3 := h.1
      have h4 := h.2
      change ((slots hB pid).dataPtr 0).toNat ≤ _ ∧
        _ < ((slots hB pid).dataPtr 0).toNat + ((named N).acct pool).data.size
      omega
    · have h3 := h.1
      have h4 := h.2
      change ((slots hB pid).dataPtr 1).toNat ≤ _ ∧
        _ < ((slots hB pid).dataPtr 1).toNat + ((named N).acct receipt).data.size
      omega
  have hInv := slotFrameInv_of_stkOr01 (calleeKey := (named N).key core) h2 hi (slotFrameInv_init S _ i) only
  have hStep := A.ran
  unfold CpiStep at hStep
  refine slotPostInv_of_memEq (slotFrameInv_of_cpi hInv hStep A.infosEnd A.callee A.len ?_ (A.clean S)) hMem
  have h := A.op
  exact hOp.elim (fun e => Or.inl (h.trans e)) fun e => Or.inr (Or.inr (Or.inl (h.trans e)))

end Percolator.Insurance.Proofs.DepositFrame

namespace Percolator.Insurance.Proofs

open LeanSVM LeanSVM.Input LeanSVM.Verify LeanSVM.Verify.VerifiedHandler LeanSVM.Verify.VerifiedCpiHandler
open LeanSVM.Verify.HandlerContract LeanSVM.Verify.ConstructiveChainAuto
open Percolator Percolator.InsuranceModule Percolator.InsuranceModule.Deposit Percolator.Insurance.Audit
open DepositRun DepositStages DepositPayment DepositBooks DepositFrame

theorem ok_run {c : Chain} {pid : Pubkey} {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray}
    {cpi : VerifyCpiHandler} {linked : List (List UInt8)} (h : insCpiOkL c pid ms sg ix cpi linked = true) :
    ∃ post, dispatch ACC_MEM_LO (start c ms sg ix pid cpi linked) = .ok () post := by
  unfold insCpiOkL Contract.succeeded at h
  split at h
  · next post hRun => exact ⟨post, hRun⟩
  · cases h

theorem run_eq {c : Chain} {pid : Pubkey} {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray}
    {cpi : VerifyCpiHandler} {linked : List (List UInt8)} {post : SvmState}
    (h : dispatch ACC_MEM_LO (start c ms sg ix pid cpi linked) = .ok () post) :
    runInsCpiL c pid ms sg ix cpi linked = commitTx c ms sg post := by
  unfold runInsCpiL
  rw [h]

theorem run_unlinked (c : Chain) (pid : Pubkey) (ms : List TxAccMeta) (sg : List Pubkey) (ix : ByteArray)
    (cpi : VerifyCpiHandler) : runInsCpi c pid ms sg ix cpi = runInsCpiL c pid ms sg ix cpi [] := rfl

/-- Whatever answers the call: accounts of ours other than the pool and the receipt stay, and none appears. -/
theorem rest_kept {c : Chain} {pid : Pubkey} {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray}
    {cpi : VerifyCpiHandler} {post : SvmState} (S : LocalTxSetup c ms sg ix pid) (N : Named S.bounds pid)
    (hIx : 0 < ix.size) (hOp : byteArrayRead ix 0 = 1)
    (hRun : dispatch ACC_MEM_LO (serializeTxWithCpi c ms sg ix pid cpi) = .ok () post) {k : Pubkey}
    (hk0 : k ≠ (named N).key pool) (hk1 : k ≠ (named N).key receipt) :
    (∀ a, c.accts k = some a → a.owner = pid → a.lamports ≠ 0 → pid ≠ (named N).key core →
      ∃ a', (commitTx c ms sg post).accts k = some a' ∧ a'.owner = pid ∧ a'.data = a.data) ∧
    (CpiNoForgePid pid cpi → pid ≠ Pubkey.zero → (∀ a, c.accts k = some a → a.owner ≠ pid) →
      ∀ a', (commitTx c ms sg post).accts k = some a' → a'.owner ≠ pid) := by
  obtain ⟨_, a, b, w, mid, t, ten, _, hSat, hRead, _, W, hMid, M, hCall, hMem⟩ :=
    ran (cpi := cpi) (linked := []) (post := post) S.bounds hIx hOp hRun
  have hP : InsPoolOff.size.toNat ≤ ((named N).acct pool).data.size := AccountSpec.Sat.minSize_le (hSat _ (.head _))
  have hR : InsRecOff.size.toNat ≤ ((named N).acct receipt).data.size :=
    AccountSpec.Sat.minSize_le (hSat _ (.tail _ (.head _)))
  have hOpA : a.op = IxOp.depositInsurance ∨ a.op = IxOp.depositBuffer := by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, rfl⟩ := DepositMeaning.read_ok hRead
    dsimp only
    unfold poolDepositOp
    split
    · exact Or.inl rfl
    · exact Or.inr rfl
  obtain ⟨u, call, A⟩ := at_call M hP hR (all_full N ten) hCall
  obtain ⟨m, hm⟩ := writeWords_mem ((slots S.bounds pid).dataPtr 0) w (deposit.fields₁ a c.slot b).words
  obtain ⟨m', hm'⟩ := writeWords_mem ((slots S.bounds pid).dataPtr 1) { w with mem := m }
    (deposit.fields₂ a c.slot b).words
  rw [hm, hm'] at hMid
  have others := others_same (cpi := cpi) (post := post) S M hP hR A (hMid ▸ W.linked) (hMid ▸ W.handler)
    (hMid ▸ W.privileges) hOpA hMem
  exact lift_non01_frame S (Nat.le_trans (by decide) N.len) others hk0 hk1

/-- The committed account differs from the old one in its data only. -/
theorem only_data {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {pid : Pubkey}
    {b : TxSlotBundle c ms sg ix pid ms.length} {post : SvmState} {i : Fin ms.length}
    (back : TxCommitFrame.SlotReadback b post i)
    (lam : ((commitTx c ms sg post).acctOrEmpty (b.key i)).lamports = (b.acct i).lamports) :
    (commitTx c ms sg post).acctOrEmpty (b.key i) =
      { b.acct i with data := ((commitTx c ms sg post).acctOrEmpty (b.key i)).data } := by
  have key : ((commitTx c ms sg post).acctOrEmpty (b.key i)).key = (b.acct i).key :=
    (HandlerCpiWriteback.acctOrEmpty_key ..).trans (HandlerCpiWriteback.acctOrEmpty_key ..).symm
  have owner := back.owner_eq
  have exec := back.executable_eq
  generalize (commitTx c ms sg post).acctOrEmpty (b.key i) = new at key owner exec lam
  cases new
  cases key
  cases owner
  cases exec
  cases lam
  rfl

/-- Account `key` belongs to `pid`, and only its data changed, not its length. It has lamports. -/
structure StaysOurs (c post : Chain) (pid key : Pubkey) : Prop where
  owner : (c.acctOrEmpty key).owner = pid
  only : post.acctOrEmpty key = { c.acctOrEmpty key with data := (post.acctOrEmpty key).data }
  size : (post.acctOrEmpty key).data.size = (c.acctOrEmpty key).data.size
  live : (c.acctOrEmpty key).lamports ≠ 0

/-- All that a successful deposit did, but for the other accounts. The promises in `Audit/InsuranceDeposit.lean`
    follow. -/
def Deposited (c : Chain) (pid : Pubkey) (ms : List TxAccMeta) (sg : List Pubkey) (ix : ByteArray) (post : Chain) :
    Prop :=
  ∃ pool receipt owner dex mkt src mint vault tok core rest minted newTotal,
    ms = pool :: receipt :: owner :: dex :: mkt :: src :: mint :: vault :: tok :: core :: rest ∧ 17 ≤ ix.size ∧
    let amount := (byteArrayReadU64 ix 1).toNat
    let p := InsPoolView.readBytes (c.acctOrEmpty pool.key).data
    let r := InsReceiptView.readBytes (c.acctOrEmpty receipt.key).data
    let m := Market.readBytes (c.acctOrEmpty mkt.key).data
    let cash := (if p.kind = 0 then m.insurance else m.buffer).toNat
    let back := minted.toNat * (cash + amount) / newTotal.toNat
    let shares := r.shares + minted
    owner.key ∈ sg ∧ PoolBound c pid pool.key core.key dex.key mkt.key mint.key ∧
    (tok.key = splTokenProgId ∨ tok.key = splToken2022ProgId) ∧
    insMktMatchesPool c pool.key mkt.key = true ∧ m.status = STATUS_ACTIVE ∧ (p.kind = 0 → m.insFronted = 0) ∧
    (c.acctOrEmpty receipt.key).owner = pid ∧ (c.acctOrEmpty receipt.key).data.size = InsRecOff.size.toNat ∧
    (if r.magic = 0 then receipt.key ∈ sg ∧ r.shares = 0 ∧ r.pending = 0 ∧ r.unlock = 0 ∧ r.requestSlot = 0 ∧
        r.exitCap = 0
      else RecBound c pid receipt.key pool.key owner.key) ∧
    0 < minted ∧ byteArrayReadU64 ix 9 ≤ minted ∧
    (if p.totalShares = 0 then amount = minted.toNat + DEAD_INS_SHARES.toNat ∧ newTotal.toNat = cash + amount
      else 0 < cash ∧ minted.toNat = amount * p.totalShares.toNat / cash ∧
        newTotal.toNat = p.totalShares.toNat + minted.toNat) ∧
    back ≤ amount ∧
    (if p.totalShares = 0 then back + DEAD_INS_SHARES.toNat = amount
      else (amount - back) * newTotal.toNat < newTotal.toNat + cash ∧
        cash * newTotal.toNat ≤ (cash + amount) * p.totalShares.toNat) ∧
    shares.toNat = r.shares.toNat + minted.toNat ∧
    (StaysOurs c post pid pool.key ∧
      InsPoolView.readBytes (post.acctOrEmpty pool.key).data = { p with totalShares := newTotal }) ∧
    (StaysOurs c post pid receipt.key ∧
      InsReceiptView.readBytes (post.acctOrEmpty receipt.key).data =
        { r with magic := MAGIC_INS_RECPT, pool := pool.key, owner := owner.key, shares := shares
                 depositSlot := c.slot, startSlot := c.slot
                 minShares := if r.shares = 0 then shares else min r.minShares shares }) ∧
    core.key ≠ pid ∧ src.key ≠ vault.key ∧ ms.length = 10

theorem deposited {c : Chain} {pid : Pubkey} {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray}
    {cpi : VerifyCpiHandler} {linked : List (List UInt8)} (hB : AgaveTxBounds c ms sg ix) (hPos : 0 < ix.size)
    (hOp : byteArrayRead ix 0 = 1) (hGood : insCpiOkL c pid ms sg ix cpi linked = true) :
    Deposited c pid ms sg ix (runInsCpiL c pid ms sg ix cpi linked) := by
  obtain ⟨post, hOk⟩ := ok_run hGood
  obtain ⟨N, a, b, w, mid, t, ten, hIx, hSat, hRead, hPrice, W, hMid, M, hCall, hMem⟩ := ran hB hPos hOp hOk
  have hRun := run_eq hOk
  have sPool := hSat _ (.head _)
  have sRec := hSat _ (.tail _ (.head _))
  have sOwner := hSat _ (.tail _ (.tail _ (.head _)))
  have sMkt := hSat _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
  have hSizeP : InsPoolOff.size.toNat ≤ ((named N).acct pool).data.size := AccountSpec.Sat.minSize_le sPool
  have hSizeR : InsRecOff.size.toNat ≤ ((named N).acct receipt).data.size := AccountSpec.Sat.minSize_le sRec
  have hRz : InsRecOff.size.toNat = 136 := rfl
  have hSz : InsPoolOff.size.toNat = 168 := rfl
  obtain ⟨hSelf, hDex, hMkt, hMint, hId, hStatus, hTok, hFront, hSize, hRec, hAmt, hA⟩ := DepositMeaning.read_ok hRead
  obtain ⟨hMinted, hMin, hSupply, hShares⟩ := DepositMeaning.price_ok hPrice
  have hKeep := core_kept M hCall
  have hCore := core_key M hSizeP hCall
  have sameP := fun x => ours_same (N := N) (x := x) hMem hKeep (Or.inl rfl)
  have sameR := fun x => ours_same (N := N) (x := x) hMem hKeep (Or.inr rfl)
  have hExact : ((named N).acct receipt).data.size = InsRecOff.size.toNat := by
    have h := congrArg UInt64.toNat hSize
    have hFit := addr_fits N receipt
    rwa [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)] at h
  subst hA
  have hTag := sPool.tag _ _ rfl
  have hMagic := sMkt.tag _ _ rfl
  have hMktSize : Market.size.toNat ≤ ((named N).acct mkt).data.size := AccountSpec.Sat.minSize_le sMkt
  have hMktOwner : ((named N).acct mkt).owner = (named N).key core := sMkt.owner
  have hMatch : insMktMatchesPool c ((named N).key pool) ((named N).key mkt) = true := by
    simp only [insMktMatchesPool, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
    exact ⟨⟨⟨hMktOwner.trans hCore.symm, hMktSize⟩, hMagic⟩, hId⟩
  have hSum : (DepositMeaning.receiptOf (named N)).shares + b.minted = b.newShares := by
    have h := b.newShares.toNat_lt
    refine UInt64.toNat_inj.mp ?_
    rw [UInt64.toNat_add, ← hShares, Nat.mod_eq_of_lt h]
  have hOwner : (named N).signer owner = true := sOwner.signer rfl
  have hNewP : StaysOurs c (commitTx c ms sg post) pid ((named N).key pool) ∧
      InsPoolView.readBytes ((commitTx c ms sg post).acctOrEmpty ((named N).key pool)).data =
        { DepositMeaning.poolOf (named N) with totalShares := b.newTotal } := by
    have live := sPool.lamports rfl
    obtain ⟨back, lam⟩ := committed M (i := pool) live sameP (sPool.writable rfl)
    exact ⟨⟨sPool.owner, only_data back lam, back.data_size_eq, live⟩, pool_after M hMid sameP hSizeP back⟩
  have hNewR : StaysOurs c (commitTx c ms sg post) pid ((named N).key receipt) ∧
      InsReceiptView.readBytes ((commitTx c ms sg post).acctOrEmpty ((named N).key receipt)).data =
        { DepositMeaning.receiptOf (named N) with
          magic := MAGIC_INS_RECPT, pool := (named N).key pool, owner := (named N).key owner, shares := b.newShares
          depositSlot := c.slot, startSlot := c.slot
          minShares := if (DepositMeaning.receiptOf (named N)).shares = 0 then b.newShares
            else min (DepositMeaning.receiptOf (named N)).minShares b.newShares } := by
    have live := sRec.lamports rfl
    obtain ⟨back, lam⟩ := committed M (i := receipt) live sameR (sRec.writable rfl)
    have hNew := receipt_after W.mem hMid sameR hSizeP hSizeR back
    rw [min_shares] at hNew
    exact ⟨⟨sRec.owner, only_data back lam, back.data_size_eq, live⟩, hNew⟩
  rw [← hSum] at hNewR hShares
  rw [hRun]
  obtain ⟨m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, rest, hMs⟩ := split_ten N.len
  subst hMs
  have hNe : m5.key ≠ m7.key := by
    have h := N.distinct
    simp only [List.take_succ_cons, List.take_zero, List.map_cons, List.map_nil, List.nodup_cons, List.mem_cons,
      not_or] at h
    exact h.2.2.2.2.2.1.2.1
  refine ⟨m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, rest, b.minted, b.newTotal, rfl, hIx, of_decide_eq_true hOwner,
    ⟨sPool.owner, hSizeP, hTag, hCore, hDex, hMkt, hMint⟩, hTok, hMatch, hStatus, hFront, sRec.owner, hExact, ?_,
    hMinted, hMin, hSupply, ?_, ?_, hShares, hNewP, hNewR, hSelf, hNe, ten⟩
  · split at hRec
    · next h => exact (ite_eq_left h).mpr ⟨of_decide_eq_true hRec.1, hRec.2⟩
    · next h => exact (ite_eq_right h).mpr ⟨sRec.owner, hExact, hRec⟩
  · exact (worth hMinted hSupply).1
  · exact (worth hMinted hSupply).2

/-- The same when no called program is linked. -/
theorem deposited_unlinked {c : Chain} {pid : Pubkey} {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray}
    {cpi : VerifyCpiHandler} (hB : AgaveTxBounds c ms sg ix) (hPos : 0 < ix.size)
    (hOp : byteArrayRead ix 0 = 1) (hGood : insCpiOk c pid ms sg ix cpi = true) :
    Deposited c pid ms sg ix (runInsCpi c pid ms sg ix cpi) :=
  deposited (pid := pid) (cpi := cpi) (linked := []) hB hPos hOp hGood

theorem op1_slot_frame {c : Chain} {pid : Pubkey} {ms : List TxAccMeta}
    {sg : List Pubkey} {ix : ByteArray} {cpi : VerifyCpiHandler}
    (S : LocalTxSetup c ms sg ix pid) (hPidNz : pid ≠ Pubkey.zero)
    (hIx : 0 < ix.size) (hOp : byteArrayRead ix 0 = 1)
    (hOk : insCpiOk c pid ms sg ix cpi = true) :
    ∃ pool receipt owner dex mkt srcTok mint vault tok core rest p' r',
      ms = pool :: receipt :: owner :: dex :: mkt :: srcTok :: mint :: vault :: tok :: core :: rest ∧
      let r0 := InsReceiptView.readBytes (c.acctOrEmpty receipt.key).data
      (runInsCpi c pid ms sg ix cpi).accts pool.key = some p' ∧
      (runInsCpi c pid ms sg ix cpi).accts receipt.key = some r' ∧
      p'.owner = pid ∧ p'.data.size = (c.acctOrEmpty pool.key).data.size ∧
      (InsPoolView.readBytes p'.data).magic = MAGIC_INS_POOL ∧
      (InsPoolView.readBytes p'.data).core = core.key ∧
      r'.owner = pid ∧ r'.data.size = InsRecOff.size.toNat ∧
      (InsReceiptView.readBytes r'.data).magic = MAGIC_INS_RECPT ∧
      (InsReceiptView.readBytes r'.data).pool = pool.key ∧
      (if r0.magic = 0 then 0 else r0.shares).toNat ≤
        (InsReceiptView.readBytes r'.data).shares.toNat ∧
      (pid ≠ core.key → ∀ k, k ≠ pool.key → k ≠ receipt.key →
        (∀ a, c.accts k = some a → a.owner = pid → a.lamports ≠ 0 →
          ∃ a', (runInsCpi c pid ms sg ix cpi).accts k = some a' ∧
            a'.owner = pid ∧ a'.data = a.data) ∧
        (CpiNoForgePid pid cpi → (∀ a, c.accts k = some a → a.owner ≠ pid) →
          ∀ a', (runInsCpi c pid ms sg ix cpi).accts k = some a' → a'.owner ≠ pid)) := by
  obtain ⟨m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, rest, minted, total, hMs, _, _, ⟨hPoolOwn, _, hPoolMag,
    hPoolCore, _⟩, _, _, _, _, _, hRecSz, _, _, _, _, _, _, hSum, ⟨hP, hPool⟩, ⟨hR, hRec⟩, _⟩ :=
    deposited (pid := pid) (cpi := cpi) (linked := []) S.bounds hIx hOp hOk
  rw [← run_unlinked] at hP hPool hR hRec
  subst hMs
  have hOwnP := (congrArg ChainAcct.owner hP.only).trans hP.owner
  have hOwnR := (congrArg ChainAcct.owner hR.only).trans hR.owner
  have hSizeP := hP.size
  have hSizeR := hR.size
  obtain ⟨p', hLookP, hEqP⟩ := acct_some_of_owner_ne_zero hPidNz hOwnP
  obtain ⟨r', hLookR, hEqR⟩ := acct_some_of_owner_ne_zero hPidNz hOwnR
  rw [hEqP] at hOwnP hSizeP hPool
  rw [hEqR] at hOwnR hSizeR hRec
  refine ⟨m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, rest, p', r', rfl, hLookP, hLookR, hOwnP, hSizeP, ?_, ?_, hOwnR,
    hSizeR.trans hRecSz, ?_, ?_, ?_, ?_⟩
  · exact (congrArg InsPoolView.magic hPool).trans hPoolMag
  · exact (congrArg InsPoolView.core hPool).trans hPoolCore
  · exact congrArg InsReceiptView.magic hRec
  · exact congrArg InsReceiptView.pool hRec
  · refine Nat.le_trans ?_ (Nat.le_of_eq (congrArg UInt64.toNat (congrArg InsReceiptView.shares hRec)).symm)
    dsimp only
    rw [hSum]
    split
    · exact Nat.zero_le _
    · exact Nat.le_add_right _ _
  · intro hNe k hk0 hk1
    obtain ⟨post, hRun⟩ := ok_run (pid := pid) (cpi := cpi) (linked := []) hOk
    obtain ⟨N, _⟩ := ran S.bounds hIx hOp hRun
    rw [run_unlinked, run_eq hRun]
    have h := rest_kept S N hIx hOp hRun hk0 hk1
    exact ⟨fun a h1 h2 h3 => h.1 a h1 h2 h3 hNe, fun hNF hPre => h.2 hNF hPidNz hPre⟩

end Percolator.Insurance.Proofs
