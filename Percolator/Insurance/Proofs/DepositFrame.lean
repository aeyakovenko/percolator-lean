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
open DepositRun CallTrace DepositStages DepositPayment Percolator.Insurance.Audit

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
theorem header_same (M : Mid N a b mid) (hP : InsPoolOff.size.toNat ≤ ((named N).acct pool).data.size)
    (hR : InsRecOff.size.toNat ≤ ((named N).acct receipt).data.size) (S : LocalTxSetup c ms sg ix pid)
    (j : Fin ms.length) {x : Ptr} (h1 : (S.slots.slotPtr j.val).toNat ≤ x.toNat)
    (h2 : x.toNat < (S.slots.slotPtr j.val).toNat + 88) : mid.mem x = S.slots.sPre.mem x := by
  have off (i : Fin 10) (h3 : (addr hB pid i).toNat + 88 ≤ x.toNat)
      (h4 : x.toNat < (addr hB pid i).toNat + 88 + ((named N).acct i).data.size) : False := by
    by_cases hij : j = prefixIndex 10 N.len i
    · subst hij
      change x.toNat < (addr hB pid i).toNat + 88 at h2
      omega
    · have h : (S.slots.slotPtr j.val).toNat + 88 + (S.slots.acct j).data.size +
            ABI.maxPermittedDataIncrease.toNat ≤ (addr hB pid i).toNat ∨
          (addr hB pid i).toNat + 88 + ((named N).acct i).data.size + ABI.maxPermittedDataIncrease.toNat ≤
            (S.slots.slotPtr j.val).toNat :=
        slotDisjoint (b := S.slots) (i := j) (j := prefixIndex 10 N.len i) hij (S.nonDup j) (S.nonDup _)
      omega
  have hStack : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
  have hLo := (S.slots.slot_info (S.nonDup j)).1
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
  clean : CpiInfosClean u.mem (call.inv u).infos
  inSlots : ∀ info ∈ (call.inv u).infos, ∃ j : Fin ms.length, info.keyPtr = (slots hB pid).slotPtr j.val + 8 ∧
    info.ownerPtr = (slots hB pid).slotPtr j.val + 40 ∧ info.lamportsPtr = (slots hB pid).slotPtr j.val + 72 ∧
    info.dataPtr = (slots hB pid).slotPtr j.val + 88 ∧
    info.dataLen = UInt64.ofNat ((slots hB pid).acct j).data.size
  linked : u.linkedCalleeProgs = mid.linkedCalleeProgs
  handler : u.cpiHandler = mid.cpiHandler
  privileges : u.callerSlotPrivileges = mid.callerSlotPrivileges
  ran : CpiStep call 0 u t
  resume : ∀ cpi linked t', CpiStep call 0 (LinkedCpiAuto.swapCpi cpi linked u) t' →
    depositCpi.toAfter a c.slot b (cursor N) (LinkedCpiAuto.swapCpi cpi linked mid) = .ok () t'

theorem at_call (M : Mid N a b mid) (hP : InsPoolOff.size.toNat ≤ ((named N).acct pool).data.size)
    (hR : InsRecOff.size.toNat ≤ ((named N).acct receipt).data.size) (S : LocalTxSetup c ms sg ix pid)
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
      info.infoPtr = call.infosPtr + UInt64.ofNat (56 * k) ∧ info.keyPtr = S.slots.slotPtr j.val + 8 ∧
      info.ownerPtr = S.slots.slotPtr j.val + 40 ∧ info.lamportsPtr = S.slots.slotPtr j.val + 72 ∧
      info.dataPtr = S.slots.slotPtr j.val + 88 ∧ info.dataLen = UInt64.ofNat (S.slots.acct j).data.size := by
    have hGet : (call.inv u).infos[k] = expectedCpiInfo m (call.infosPtr + UInt64.ofNat (56 * k))
        (S.slots.slotPtr (sent N)[k].val) := by
      refine (List.getElem_of_eq hInfos h).trans ((infos_get _ _ _ _ _ ?_).trans ?_)
      · exact Nat.lt_of_lt_of_eq h' (List.length_map _).symm
      · rw [List.getElem_map]
        rfl
    dsimp only
    rw [hGet]
    refine ⟨rfl, rfl, rfl, rfl, rfl, ?_⟩
    generalize (sent N)[k] = j
    have hInfo := S.slots.slot_info (S.nonDup j)
    have h80 : (S.slots.slotPtr j.val + ABI.accDataLenOffset).toNat = (S.slots.slotPtr j.val).toNat + 80 :=
      u64_add_ofNat_toNat_noWrap (k := 80) (by omega)
    have h8 : (8 : UInt64).toNat = 8 := rfl
    refine Eq.trans ?_ (S.facts j.val j.isLt).dataLen
    refine readU64_eq_of_memEqRange (by omega) fun x hx => ?_
    have h1 := hx.1
    have h2 := hx.2
    refine (T.above x ?_).trans (header_same M hP hR S j (by omega) (by omega))
    have h3 : (STACK_MEM_HI - 40).toNat ≤ STACK_MEM_HI.toNat := by decide
    rw [hSp]
    omega
  have hKey := key_at N core
  have hFit := addr_fits N core
  have hLo := addr_lo N core
  refine ⟨u, call, mem, ?_, ?_, T.wire.dataLen, ?_, ?_, ?_, T.linked, T.handler, T.privileges, T.signed.run,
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
  · refine cpiInfosClean_of_slots S (base := call.infosPtr) (js := sent N) hCount hEnd (sent_nodup N)
      (fun j => ?_) fun k => hAt k.val k.isLt (hCount ▸ k.isLt)
    have hInfo := S.slots.slot_info (S.nonDup j)
    exact ((mem _ (by omega)).trans (header_same M hP hR S j (Nat.le_refl _) (by omega))).trans
      (S.facts j.val j.isLt).marker
  · intro info hMem
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hMem
    exact ⟨_, (hAt k hk (hCount ▸ hk)).2⟩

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
  refine slotPostInv_of_memEq (slotFrameInv_of_cpi hInv hStep A.infosEnd A.callee A.len ?_ A.clean) hMem
  have h := A.op
  exact hOp.elim (fun e => Or.inl (h.trans e)) fun e => Or.inr (Or.inr (Or.inl (h.trans e)))

end Percolator.Insurance.Proofs.DepositFrame

namespace Percolator.Insurance.Proofs

open LeanSVM LeanSVM.Input LeanSVM.Verify LeanSVM.Verify.VerifiedHandler LeanSVM.Verify.VerifiedCpiHandler
open LeanSVM.Verify.HandlerContract LeanSVM.Verify.ConstructiveChainAuto
open Percolator Percolator.InsuranceModule Percolator.InsuranceModule.Deposit Percolator.Insurance.Audit
open DepositRun DepositStages DepositPayment DepositBooks DepositFrame

theorem op1_slot_frame {c : Chain} {pid : Pubkey} {ms : List TxAccMeta}
    {sg : List Pubkey} {ix : ByteArray} {cpi : VerifyCpiHandler}
    (S : LocalTxSetup c ms sg ix pid) (hLive : InsLive c ms) (hPidNz : pid ≠ Pubkey.zero)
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
  obtain ⟨m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, rest, minted, total, hMs, _, _, ⟨hPoolOwn, hPoolSz, hPoolMag,
    hPoolCore, _⟩, _, _, _, _, hRecOwn, hRecSz, _, _, _, _, hSum, hPool, hRec⟩ :=
    depositMintsProRata c pid ms sg ix cpi S.bounds hLive hIx hOp hOk
  have hGood := hOk
  unfold insCpiOk Contract.succeeded at hGood
  cases hRun : dispatch ACC_MEM_LO (serializeTxWithCpi c ms sg ix pid cpi) with
  | err e s =>
    rw [hRun] at hGood
    cases hGood
  | ok _ post =>
  obtain ⟨w, hClock, W⟩ := clocked S.bounds pid cpi
  obtain ⟨N, a, b, mid, t, _, hSat, hRead, _, hMid, M, hCall, hMem, _⟩ :=
    ran_at (st := serializeTxWithCpi c ms sg ix pid cpi) S.bounds rfl hIx hOp hClock W.sp W.trace W.mem hRun
  have hP : InsPoolOff.size.toNat ≤ ((named N).acct pool).data.size := AccountSpec.Sat.minSize_le (hSat _ (.head _))
  have hR : InsRecOff.size.toNat ≤ ((named N).acct receipt).data.size :=
    AccountSpec.Sat.minSize_le (hSat _ (.tail _ (.head _)))
  have hWP : (named N).writable pool = true := (hSat _ (.head _)).writable rfl
  have hWR : (named N).writable receipt = true := (hSat _ (.tail _ (.head _))).writable rfl
  obtain ⟨_, _, _, _, _, hKeep⟩ := core_called M hP hCall
  have hSz : InsPoolOff.size.toNat = 168 := rfl
  have hRz : InsRecOff.size.toNat = 136 := rfl
  have backP := committed M hLive (fun x => ours_same (N := N) (x := x) hMem hKeep.2 (Or.inl rfl)) hWP (by omega)
  have backR := committed M hLive (fun x => ours_same (N := N) (x := x) hMem hKeep.2 (Or.inr rfl)) hWR (by omega)
  have hOpA : a.op = IxOp.depositInsurance ∨ a.op = IxOp.depositBuffer := by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, rfl⟩ := DepositMeaning.read_ok hRead
    dsimp only
    unfold poolDepositOp
    split
    · exact Or.inl rfl
    · exact Or.inr rfl
  obtain ⟨u, call, A⟩ := at_call M hP hR S hCall
  obtain ⟨m, hm⟩ := writeWords_mem ((slots S.bounds pid).dataPtr 0) w (deposit.fields₁ a c.slot b).words
  obtain ⟨m', hm'⟩ := writeWords_mem ((slots S.bounds pid).dataPtr 1) { w with mem := m }
    (deposit.fields₂ a c.slot b).words
  rw [hm, hm'] at hMid
  have others := others_same (cpi := cpi) (post := post) S M hP hR A (hMid ▸ W.linked) (hMid ▸ W.handler)
    (hMid ▸ W.privileges) hOpA hMem
  have hCommit : runInsCpi c pid ms sg ix cpi = commitTx c ms sg post := by
    unfold runInsCpi executeChainTxnWithCpi
    simp only [hRun]
  rw [hCommit] at hPool hRec ⊢
  subst hMs
  have hLookP := backP.lookup
  have hLookR := backR.lookup
  refine ⟨m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, rest, _, _, rfl, hLookP, hLookR, backP.owner_eq.trans hPoolOwn,
    backP.data_size_eq, ?_, ?_, backR.owner_eq.trans hRecOwn, backR.data_size_eq.trans hRecSz, ?_, ?_, ?_, ?_⟩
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
    have h := lift_non01_frame S (Nat.le_trans (by decide) N.len) others hk0 hk1
    exact ⟨fun a h1 h2 h3 => h.1 a h1 h2 h3 hNe, fun hNF hPre => h.2 hNF hPidNz hPre⟩

end Percolator.Insurance.Proofs
