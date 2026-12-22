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

theorem ok_run {c : Chain} {pid : Pubkey} {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray}
    {cpi : VerifyCpiHandler} (h : insCpiOk c pid ms sg ix cpi = true) :
    ∃ post, dispatch ACC_MEM_LO (serializeTxWithCpi c ms sg ix pid cpi) = .ok () post := by
  unfold insCpiOk Contract.succeeded at h
  split at h
  · next post hRun => exact ⟨post, hRun⟩
  · cases h

theorem run_eq {c : Chain} {pid : Pubkey} {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray}
    {cpi : VerifyCpiHandler} {post : SvmState}
    (h : dispatch ACC_MEM_LO (serializeTxWithCpi c ms sg ix pid cpi) = .ok () post) :
    runInsCpi c pid ms sg ix cpi = commitTx c ms sg post := by
  unfold runInsCpi executeChainTxnWithCpi
  simp only [h]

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
  obtain ⟨w, hClock, W⟩ := clocked S.bounds pid cpi
  obtain ⟨_, a, b, mid, t, _, hSat, hRead, _, hMid, M, hCall, hMem, _⟩ :=
    ran_at (st := serializeTxWithCpi c ms sg ix pid cpi) S.bounds rfl hIx hOp hClock W.sp W.trace W.mem hRun
  have hP : InsPoolOff.size.toNat ≤ ((named N).acct pool).data.size := AccountSpec.Sat.minSize_le (hSat _ (.head _))
  have hR : InsRecOff.size.toNat ≤ ((named N).acct receipt).data.size :=
    AccountSpec.Sat.minSize_le (hSat _ (.tail _ (.head _)))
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
  exact lift_non01_frame S (Nat.le_trans (by decide) N.len) others hk0 hk1

/-- Account `key` still belongs to `pid` and has the length it had before. -/
def StaysOurs (c post : Chain) (pid key : Pubkey) : Prop :=
  (post.acctOrEmpty key).owner = pid ∧ (post.acctOrEmpty key).data.size = (c.acctOrEmpty key).data.size

/-- All that a successful deposit did, in one statement. The promises in `Audit/InsuranceDeposit.lean` follow. -/
def DepositMintsProRata : Prop :=
  ∀ c pid ms sg ix cpi, AgaveTxBounds c ms sg ix → 0 < ix.size → byteArrayRead ix 0 = 1 →
    insCpiOk c pid ms sg ix cpi = true →
    ∃ pool receipt owner dex mkt src mint vault tok core rest minted newTotal,
      ms = pool :: receipt :: owner :: dex :: mkt :: src :: mint :: vault :: tok :: core :: rest ∧ 17 ≤ ix.size ∧
      let amount := (byteArrayReadU64 ix 1).toNat
      let p := InsPoolView.readBytes (c.acctOrEmpty pool.key).data
      let r := InsReceiptView.readBytes (c.acctOrEmpty receipt.key).data
      let m := Market.readBytes (c.acctOrEmpty mkt.key).data
      let cash := (if p.kind = 0 then m.insurance else m.buffer).toNat
      let back := minted.toNat * (cash + amount) / newTotal.toNat
      let post := runInsCpi c pid ms sg ix cpi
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
        else (amount - back) * newTotal.toNat < newTotal.toNat + cash ∧ (cash ≤ newTotal.toNat → amount ≤ back + 1)) ∧
      shares.toNat = r.shares.toNat + minted.toNat ∧
      ((c.acctOrEmpty pool.key).lamports ≠ 0 → StaysOurs c post pid pool.key ∧
        InsPoolView.readBytes (post.acctOrEmpty pool.key).data = { p with totalShares := newTotal }) ∧
      ((c.acctOrEmpty receipt.key).lamports ≠ 0 → StaysOurs c post pid receipt.key ∧
        InsReceiptView.readBytes (post.acctOrEmpty receipt.key).data =
          { r with magic := MAGIC_INS_RECPT, pool := pool.key, owner := owner.key, shares := shares
                   depositSlot := c.slot, startSlot := c.slot
                   minShares := if r.shares = 0 then shares else min r.minShares shares }) ∧
      (LocalTxSetup c ms sg ix pid → pid ≠ core.key → ∀ k a, k ≠ pool.key → k ≠ receipt.key →
        c.accts k = some a → a.owner = pid → a.lamports ≠ 0 →
        ∃ a', post.accts k = some a' ∧ a'.owner = pid ∧ a'.data = a.data)

theorem depositMintsProRata : DepositMintsProRata := by
  intro c pid ms sg ix cpi hB hPos hOp hGood
  obtain ⟨post, hOk⟩ := ok_run hGood
  obtain ⟨N, a, b, w, mid, t, hIx, hSat, hRead, hPrice, hWMem, hMid, M, hCall, hMem, hTrace⟩ := ran hB hPos hOp hOk
  have hRun := run_eq hOk
  have sPool := hSat _ (.head _)
  have sRec := hSat _ (.tail _ (.head _))
  have sOwner := hSat _ (.tail _ (.tail _ (.head _)))
  have sMkt := hSat _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
  have hSizeP : InsPoolOff.size.toNat ≤ ((named N).acct pool).data.size := AccountSpec.Sat.minSize_le sPool
  have hSizeR : InsRecOff.size.toNat ≤ ((named N).acct receipt).data.size := AccountSpec.Sat.minSize_le sRec
  have hRz : InsRecOff.size.toNat = 136 := rfl
  have hSz : InsPoolOff.size.toNat = 168 := rfl
  obtain ⟨hDex, hMkt, hMint, hId, hStatus, hTok, hFront, hSize, hRec, hAmt, hA⟩ := DepositMeaning.read_ok hRead
  obtain ⟨hMinted, hMin, hSupply, hShares⟩ := DepositMeaning.price_ok hPrice
  obtain ⟨inv, hT, hProg, hPtr, hData, hMetas, hKeep⟩ := core_called M hSizeP hCall
  have hCore := core_key hMem hProg hPtr (final_key M hMem hKeep)
  have sameP := fun x => ours_same (N := N) (x := x) hMem hKeep (Or.inl rfl)
  have sameR := fun x => ours_same (N := N) (x := x) hMem hKeep (Or.inr rfl)
  have hOthers := fun (S : LocalTxSetup c ms sg ix pid) k hk0 hk1 =>
    (rest_kept (cpi := cpi) (post := post) S N hPos hOp hOk (k := k) hk0 hk1).1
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
  have hNewP : ((named N).acct pool).lamports ≠ 0 →
      StaysOurs c (runInsCpi c pid ms sg ix cpi) pid ((named N).key pool) ∧
      InsPoolView.readBytes ((runInsCpi c pid ms sg ix cpi).acctOrEmpty ((named N).key pool)).data =
        { DepositMeaning.poolOf (named N) with totalShares := b.newTotal } := fun h => by
    have back := committed M (i := pool) h sameP (sPool.writable rfl) (by omega)
    have hNew := pool_after M hMid sameP hSizeP back
    have hAcct := back.lookup
    rw [hRun]
    refine ⟨?_, hNew⟩
    unfold StaysOurs Chain.acctOrEmpty
    erw [hAcct]
    exact ⟨back.owner_eq.trans sPool.owner, back.data_size_eq⟩
  have hNewR : ((named N).acct receipt).lamports ≠ 0 →
      StaysOurs c (runInsCpi c pid ms sg ix cpi) pid ((named N).key receipt) ∧
      InsReceiptView.readBytes ((runInsCpi c pid ms sg ix cpi).acctOrEmpty ((named N).key receipt)).data =
        { DepositMeaning.receiptOf (named N) with
          magic := MAGIC_INS_RECPT, pool := (named N).key pool, owner := (named N).key owner, shares := b.newShares
          depositSlot := c.slot, startSlot := c.slot
          minShares := if (DepositMeaning.receiptOf (named N)).shares = 0 then b.newShares
            else min (DepositMeaning.receiptOf (named N)).minShares b.newShares } := fun h => by
    have back := committed M (i := receipt) h sameR (sRec.writable rfl) (by omega)
    have hNew := receipt_after hWMem hMid sameR hSizeP hSizeR back
    have hAcct := back.lookup
    rw [min_shares] at hNew
    rw [hRun]
    refine ⟨?_, hNew⟩
    unfold StaysOurs Chain.acctOrEmpty
    erw [hAcct]
    exact ⟨back.owner_eq.trans sRec.owner, back.data_size_eq⟩
  rw [← hSum] at hNewR hShares
  simp only [← hRun] at hOthers
  obtain ⟨m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, rest, hMs⟩ := split_ten N.len
  subst hMs
  refine ⟨m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, rest, b.minted, b.newTotal, rfl, hIx, of_decide_eq_true hOwner,
    ⟨sPool.owner, hSizeP, hTag, hCore, hDex, hMkt, hMint⟩, hTok, hMatch, hStatus, hFront, sRec.owner, hExact, ?_,
    hMinted, hMin, hSupply, ?_, ?_, hShares, hNewP, hNewR, fun S hNe k r hk0 hk1 h1 h2 h3 =>
      hOthers S k hk0 hk1 r h1 h2 h3 hNe⟩
  · split at hRec
    · next h => exact (ite_eq_left h).mpr ⟨of_decide_eq_true hRec.1, hRec.2⟩
    · next h => exact (ite_eq_right h).mpr ⟨sRec.owner, hExact, hRec⟩
  · exact (worth hMinted hSupply).1
  · exact (worth hMinted hSupply).2

theorem op1_live {c : Chain} {pid : Pubkey} {pool receipt : TxAccMeta} {rest : List TxAccMeta}
    {sg : List Pubkey} {ix : ByteArray} {cpi : VerifyCpiHandler}
    (hB : AgaveTxBounds c (pool :: receipt :: rest) sg ix) (hLive : InsLive c (pool :: receipt :: rest))
    (hIx : 0 < ix.size) (hOp : byteArrayRead ix 0 = 1)
    (hOk : insCpiOk c pid (pool :: receipt :: rest) sg ix cpi = true) :
    (c.acctOrEmpty pool.key).lamports ≠ 0 ∧ (c.acctOrEmpty receipt.key).lamports ≠ 0 := by
  obtain ⟨post, hRun⟩ := ok_run hOk
  obtain ⟨N, _, _, _, _, _, _, hSat, _⟩ := ran hB hIx hOp hRun
  have sPool := hSat _ (.head _)
  have sRec := hSat _ (.tail _ (.head _))
  have hSz : InsPoolOff.size.toNat = 168 := rfl
  have hRz : InsRecOff.size.toNat = 136 := rfl
  have hP : InsPoolOff.size.toNat ≤ (c.acctOrEmpty pool.key).data.size := AccountSpec.Sat.minSize_le sPool
  have hR : InsRecOff.size.toNat ≤ (c.acctOrEmpty receipt.key).data.size := AccountSpec.Sat.minSize_le sRec
  exact ⟨live_acct hLive (sPool.writable rfl) (by omega), live_acct hLive (sRec.writable rfl) (by omega)⟩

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
  obtain ⟨m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, rest, minted, total, hMs, _, _, ⟨hPoolOwn, _, hPoolMag,
    hPoolCore, _⟩, _, _, _, _, _, hRecSz, _, _, _, _, _, _, hSum, hPool, hRec, _⟩ :=
    depositMintsProRata c pid ms sg ix cpi S.bounds hIx hOp hOk
  subst hMs
  obtain ⟨hLiveP, hLiveR⟩ := op1_live S.bounds hLive hIx hOp hOk
  obtain ⟨⟨hOwnP, hSizeP⟩, hPool⟩ := hPool hLiveP
  obtain ⟨⟨hOwnR, hSizeR⟩, hRec⟩ := hRec hLiveR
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
    obtain ⟨post, hRun⟩ := ok_run hOk
    obtain ⟨N, _⟩ := ran S.bounds hIx hOp hRun
    rw [run_eq hRun]
    have h := rest_kept S N hIx hOp hRun hk0 hk1
    exact ⟨fun a h1 h2 h3 => h.1 a h1 h2 h3 hNe, fun hNF hPre => h.2 hNF hPidNz hPre⟩

end Percolator.Insurance.Proofs
