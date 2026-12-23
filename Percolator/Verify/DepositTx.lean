import Percolator.Insurance.Proofs.DepositFrame
import Percolator.Verify.AbstractInsuranceSpecs

/-!
# A deposit on a serialized transaction

The accounts a deposit names, and what its call to Core does to the market, the pool and the receipt when Core
credits what it receives (`Kit.credit`). Used by `tx_insDeposit_refines_gen`.
-/
set_option autoImplicit false

namespace Percolator.Verify.DepositTx

open LeanSVM LeanSVM.Input LeanSVM.Verify LeanSVM.Verify.MathSpecs
open LeanSVM.Verify.HandlerContract LeanSVM.Verify.CpiInvokeAuto
open LeanSVM.Verify.VerifiedHandler LeanSVM.Verify.VerifiedCpiHandler
open Percolator Percolator.InsuranceModule Percolator.InsuranceModule.Deposit
open Percolator.Verify.TypedModuleMathAndIns Percolator.Verify.AbstractInsuranceSpecs
open Percolator.Verify.AbstractInsuranceSpecs.Kit Percolator.Insurance.Audit Percolator.Insurance.Proofs
open LeanSVM.Verify.CallStages DepositRun DepositStages DepositPayment DepositFrame

variable {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {txIx : ByteArray} {txPid : Pubkey}
  {cpi : VerifyCpiHandler}
local notation "txS" => serializeTxWithCpi c metas signers txIx txPid cpi

/-- The accounts a deposit works on, as the parsed input names them. -/
abbrev depositAccounts {hB : AgaveTxBounds c metas signers txIx} (_N : Named hB txPid) : InsLiquidityAccounts :=
  { count := UInt64.ofNat (txAccSpecs c metas signers).length
    pool := addr hB txPid pool, receipt := addr hB txPid receipt, owner := addr hB txPid owner
    dex := addr hB txPid dex, market := addr hB txPid mkt, token := addr hB txPid src
    mint := addr hB txPid mint, vault := addr hB txPid vault, tokenProgram := addr hB txPid token
    core := addr hB txPid core, ix := TxBuilderAuto.ixSlice (slots hB txPid), program := (slots hB txPid).progIdPtr }

theorem parsed {hB : AgaveTxBounds c metas signers txIx} (N : Named hB txPid) (hIx : 17 ≤ txIx.size) :
    (depositAccounts N).Parsed ACC_MEM_LO txS := by
  have step (i : Nat) (hi : i < 10) := (slots hB txPid).nextCursor_at_cpi cpi (Nat.lt_of_lt_of_le hi N.len)
  refine ⟨((slots hB txPid).validInputWithCpi cpi).parseIxOnly_valid, ?_, ?_, step 0 (by decide), step 1 (by decide),
    step 2 (by decide), step 3 (by decide), step 4 (by decide), step 5 (by decide), step 6 (by decide),
    step 7 (by decide), step 8 (by decide)⟩
  · change 10 ≤ (UInt64.ofNat (txAccSpecs c metas signers).length).toNat
    rw [txAccSpecs_length, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt hB.1 (by decide))]
    exact N.len
  · change 9 ≤ (TxBuilderAuto.ixSlice (slots hB txPid)).len.toNat
    have h : (UInt64.ofNat txIx.size).toNat = txIx.size := (slots hB txPid).ixSlice_len_toNat
    change 9 ≤ (UInt64.ofNat txIx.size).toNat
    omega

theorem kind_read {k : UInt8} {hB : AgaveTxBounds c metas signers txIx} (N : Named hB txPid)
    (hP : InsPoolOff.size.toNat ≤ ((named N).acct pool).data.size)
    (hK : peekPoolKind ACC_MEM_LO txS = .ok k txS) : k = (DepositMeaning.poolOf (named N)).kind := by
  have f := addr_facts N pool
  have hSz : InsPoolOff.size.toNat = 168 := rfl
  have hLen : (txS).readU64 (addr hB txPid pool + ABI.accDataLenOffset) =
      UInt64.ofNat ((named N).acct pool).data.size := f.dataLen
  have hBig : (UInt64.ofNat ((named N).acct pool).data.size > InsPoolOff.poolKind) = True := by
    have hFit := addr_fits N pool
    have h3 : InsPoolOff.poolKind.toNat < 168 := by decide
    refine eq_true ?_
    rw [gt_iff_lt, UInt64.lt_iff_toNat_lt, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
    omega
  have hCount : (UInt64.ofNat (txAccSpecs c metas signers).length ≥ 1) = True := by
    refine eq_true ?_
    rw [ge_iff_le, UInt64.le_iff_toNat_le, txAccSpecs_length, UInt64.toNat_ofNat',
      Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt hB.1 (by decide))]
    exact Nat.le_trans (by decide) N.len
  have hParse : parseIxOnly ACC_MEM_LO txS = .ok _ txS :=
    ((slots hB txPid).validInputWithCpi cpi).parseIxOnly_valid
  have hView : AccountView.dataLen (addr hB txPid pool) txS =
      .ok (UInt64.ofNat ((named N).acct pool).data.size) txS := congrArg (SvmStep.ok · txS) hLen
  unfold peekPoolKind at hK
  rw [CheckedDispatch.bind_ok hParse] at hK
  dsimp only at hK
  have hK := (CheckedDispatch.bind_ok (m := AccountView.dataLen (addr hB txPid pool)) hView).symm.trans hK
  simp only [hBig, show (UInt64.ofNat (slots hB txPid).specs.length ≥ 1) = True from hCount, decide_true,
    Bool.and_self, ↓reduceIte] at hK
  have h := (SvmStep.ok.inj hK).1
  exact h.symm.trans (f.readU8 InsPoolOff.poolKind (by
    change 5 + 1 ≤ ((named N).acct pool).data.size
    omega))

variable {hB : AgaveTxBounds c metas signers txIx} {N : Named hB txPid} {a : DepositRead} {b : DepositPlan}
  {w mid m u t : SvmState} {call : LeanSVM.Verify.CpiCallArgs}

/-- The nine instruction bytes, read at the call. -/
theorem sent_bytes (M : Mid N a b mid)
    (T : Stages (.field pool InsPoolOff.percolatorProg) 544 72 (addr hB txPid core) (depositCpi.data a c.slot b)
      (depositCpi.entries a c.slot b) (cursor N) mid m u t call) :
    u.mem (call.inv u).dataPtr = a.op ∧ memReadU64 u.mem ((call.inv u).dataPtr + 1) = a.amount := by
  have hBytes : memReadBytes m.mem (mid.stackSp - 72) 9 = a.op :: u64ToLeBytes a.amount := T.bytes
  have hData : (call.inv u).dataPtr = m.stackSp := T.wire.dataPtr.trans T.sp.symm
  have hSp : m.stackSp = STACK_MEM_HI - 40 - 72 := by rw [T.sp, M.sp]
  have hAt : (m.stackSp + 1).toNat = m.stackSp.toNat + 1 := by
    rw [hSp]
    decide
  have hEnd : m.stackSp.toNat + 9 ≤ 2 ^ 64 := by
    rw [hSp]
    decide
  rw [hData]
  constructor
  · rw [T.wire.above _ (Nat.le_refl _), T.sp]
    exact (List.cons.inj hBytes).1
  · refine (readU64_eq_of_memEqRange (s1 := u) (s2 := m) (by omega) fun x hx => T.wire.above x (by
      have := hx.1
      omega)).trans ?_
    refine u64ToLeBytes_injective ((memReadBytes_8_eq_u64ToLeBytes ..).symm.trans ?_)
    rw [T.sp]
    exact (List.cons.inj hBytes).2

/-- The state just before the tables of the call are written, compared with the start of the transaction. -/
theorem before_call (M : Mid N a b mid) (W : Clocked hB txPid cpi [] w)
    (hMid : mid = Contract.writeWords ((slots hB txPid).dataPtr 1) (Contract.writeWords ((slots hB txPid).dataPtr 0) w
      ((deposit 0).fields 0 a c.slot b).words) ((deposit 0).fields 1 a c.slot b).words)
    (T : Stages (.field pool InsPoolOff.percolatorProg) 544 72 (addr hB txPid core) (depositCpi.data a c.slot b)
      (depositCpi.entries a c.slot b) (cursor N) mid m u t call) :
    m.stackSp = STACK_MEM_HI - 40 - 72 ∧ m.callerSlotPrivileges = (txS).callerSlotPrivileges ∧
      m.cpiHandler = cpi ∧ m.linkedCalleeProgs = [] ∧
      MemStackOr txS m (moduleWrites (addr hB txPid pool) (addr hB txPid receipt)) := by
  obtain ⟨m0, hm0⟩ := writeWords_mem ((slots hB txPid).dataPtr 0) w ((deposit 0).fields 0 a c.slot b).words
  obtain ⟨m1, hm1⟩ := writeWords_mem ((slots hB txPid).dataPtr 1) { w with mem := m0 }
    ((deposit 0).fields 1 a c.slot b).words
  rw [hm0, hm1] at hMid
  have hSp : m.stackSp = STACK_MEM_HI - 40 - 72 := by rw [T.sp, M.sp]
  have hPriv : m.callerSlotPrivileges = (txS).callerSlotPrivileges :=
    T.wire.privileges.symm.trans (T.privileges.trans (hMid ▸ W.privileges))
  have hHandler : m.cpiHandler = cpi := T.wire.handler.symm.trans (T.handler.trans (hMid ▸ W.handler))
  have hLinked : m.linkedCalleeProgs = [] := T.linkedBefore.trans (hMid ▸ W.linked)
  refine ⟨hSp, hPriv, hHandler, hLinked, ?_⟩
  intro x hx
  have hHi : STACK_MEM_HI.toNat ≤ x.toNat := Nat.le_of_not_lt fun h => hx (Or.inl h)
  refine (T.above x ?_).trans (M.mem x hHi (fun h => hx (Or.inr (Or.inr h))) fun h => hx (Or.inr (Or.inl h)))
  rw [M.sp]
  exact Nat.le_trans (by decide) hHi

/-- The declared share price is the pricing rule of the pool model. -/
theorem priced {amount total nav minted newTotal : UInt64} (hMinted : 0 < minted)
    (h : if total = 0 then amount.toNat = minted.toNat + DEAD_INS_SHARES.toNat ∧
        newTotal.toNat = nav.toNat + amount.toNat
      else 0 < nav.toNat ∧ minted.toNat = amount.toNat * total.toNat / nav.toNat ∧
        newTotal.toNat = total.toNat + minted.toNat) :
    DepositPricing amount.toNat total.toNat nav.toNat minted.toNat newTotal.toNat ∧
      total.toNat ≤ newTotal.toNat := by
  have hPos : 0 < minted.toNat := UInt64.lt_iff_toNat_lt.mp hMinted
  split at h
  · next hZero =>
    have hZ : total.toNat = 0 := congrArg UInt64.toNat hZero
    exact ⟨Or.inl ⟨hZ, by omega, by omega, h.2, by omega⟩, by omega⟩
  · next hSome =>
    have hT : 0 < total.toNat := Nat.pos_of_ne_zero fun e => hSome (UInt64.toNat_inj.mp e)
    exact ⟨Or.inr ⟨hT, h.1, hPos, h.2.1.trans (ite_eq_left nav.toNat_lt).symm, Nat.le_of_eq h.2.1, h.2.2⟩, by omega⟩

theorem owner_at (N : Named hB txPid) (i : Fin 10) : accOwner txS (addr hB txPid i) = ((named N).acct i).owner :=
  ((slots hB txPid).sPreCpi_readPubkey cpi _).trans (addr_facts N i).owner

theorem key_at_start (N : Named hB txPid) (i : Fin 10) : accKey txS (addr hB txPid i) = (named N).key i :=
  ((slots hB txPid).sPreCpi_readPubkey cpi _).trans (addr_facts N i).key

theorem len_at (N : Named hB txPid) (i : Fin 10) :
    ((txS).readU64 (addr hB txPid i + ABI.accDataLenOffset)).toNat = ((named N).acct i).data.size := by
  have h : (txS).readU64 (addr hB txPid i + ABI.accDataLenOffset) = UInt64.ofNat ((named N).acct i).data.size :=
    ((slots hB txPid).sPreCpi_readU64 cpi _).trans (addr_facts N i).dataLen
  have hFit := addr_fits N i
  rw [h, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]

theorem word_at (N : Named hB txPid) (i : Fin 10) (off : UInt64)
    (fit : off.toNat + 8 ≤ ((named N).acct i).data.size) :
    (txS).readU64 (AccountView.dataPtr (addr hB txPid i) + off) =
      byteArrayReadU64 ((named N).acct i).data off.toNat :=
  ((slots hB txPid).sPreCpi_readU64 cpi _).trans ((addr_facts N i).readU64 off fit)

theorem tag_at (N : Named hB txPid) (i : Fin 10) (off : UInt64)
    (fit : off.toNat + 4 ≤ ((named N).acct i).data.size) :
    (txS).readU32 (AccountView.dataPtr (addr hB txPid i) + off) =
      byteArrayReadU32 ((named N).acct i).data off.toNat :=
  ((slots hB txPid).sPreCpi_readU32 cpi _).trans ((addr_facts N i).readU32 off fit)

/-- What a deposit reads (`DepositRead`), as words of the serialized transaction. -/
theorem read_at {k : UInt8} (hIx : 17 ≤ txIx.size) (hRead : depositRead.eval (named N) = .ok a)
    (hKind : k = (DepositMeaning.poolOf (named N)).kind)
    (hP : InsPoolOff.size.toNat ≤ ((named N).acct pool).data.size)
    (hR : InsRecOff.size.toNat ≤ ((named N).acct receipt).data.size)
    (hM : MktOff.size.toNat ≤ ((named N).acct mkt).data.size) :
    let p := AccountView.dataPtr (addr hB txPid pool)
    let r := AccountView.dataPtr (addr hB txPid receipt)
    let m := AccountView.dataPtr (addr hB txPid mkt)
    a.op = poolDepositOp k ∧ (txS).readU64 ((TxBuilderAuto.ixSlice (slots hB txPid)).ptr + 1) = a.amount ∧
    (txS).readU64 (p + InsPoolOff.totalShares) = a.total ∧ (txS).readU64 (r + InsRecOff.minShares) = a.oldMin ∧
    recInitShares txS r = a.shares.toNat ∧
    (if k = 0 then ((txS).readU64 (m + MktOff.insurance)).toNat + ((txS).readU64 (m + MktOff.insFronted)).toNat
      else ((txS).readU64 (m + MktOff.buffer)).toNat) = a.nav.toNat := by
  obtain ⟨_, _, _, _, _, _, _, _, hFront, _, hRec, _, hA⟩ := DepositMeaning.read_ok hRead
  dsimp only
  refine ⟨(congrArg DepositRead.op hA).trans (congrArg poolDepositOp hKind.symm), ?_, ?_, ?_, ?_, ?_⟩
  · exact ((slots hB txPid).sPreCpi_readU64 cpi _).trans ((TxBuilderAuto.readIxWord (slots hB txPid) 1
      (Nat.le_trans (by decide) hIx)).trans (congrArg DepositRead.amount hA).symm)
  · rw [word_at N pool _ (Nat.le_trans (by decide) hP), congrArg DepositRead.total hA]
    rfl
  · rw [word_at N receipt _ (Nat.le_trans (by decide) hR), congrArg DepositRead.oldMin hA]
    rfl
  · unfold recInitShares
    rw [word_at N receipt _ (Nat.le_trans (by decide) hR), tag_at N receipt _ (Nat.le_trans (by decide) hR),
      congrArg DepositRead.shares hA]
    change (if (DepositMeaning.receiptOf (named N)).magic = 0 then 0
      else (DepositMeaning.receiptOf (named N)).shares.toNat) = _
    split at hRec
    · next h => rw [ite_eq_left h, hRec.2.1, UInt64.toNat_zero]
    · next h => rw [ite_eq_right h]
  · rw [word_at N mkt _ (Nat.le_trans (by decide) hM), word_at N mkt _ (Nat.le_trans (by decide) hM),
      word_at N mkt _ (Nat.le_trans (by decide) hM), congrArg DepositRead.nav hA, hKind]
    change (if (DepositMeaning.poolOf (named N)).kind = 0 then
      (DepositMeaning.marketOf (named N)).insurance.toNat + (DepositMeaning.marketOf (named N)).insFronted.toNat
      else (DepositMeaning.marketOf (named N)).buffer.toNat) = _
    split
    · next h => rw [hFront h, UInt64.toNat_zero, Nat.add_zero]
    · rfl

/-- Core credits the pool's cash with the amount and leaves the rest of the market's books alone. -/
theorem core_effects {k : UInt8} (M : Mid N a b mid) (W : Clocked hB txPid cpi [] w)
    (hMid : mid = Contract.writeWords ((slots hB txPid).dataPtr 1) (Contract.writeWords ((slots hB txPid).dataPtr 0) w
      ((deposit 0).fields 0 a c.slot b).words) ((deposit 0).fields 1 a c.slot b).words)
    (hCall : depositCpi.toAfter a c.slot b (cursor N) mid = .ok () t)
    (hM : MktOff.size.toNat ≤ ((named N).acct mkt).data.size)
    (hOwner : ((named N).acct mkt).owner = (named N).key Deposit.core) (hOp : a.op = poolDepositOp k)
    (writable : SplTokenSpecs.accCallerWritable txS (addr hB txPid mkt) = true)
    (layout : LiquidityLayout txS (addr hB txPid pool) (addr hB txPid receipt) (addr hB txPid dex)
      (addr hB txPid mkt) (addr hB txPid Deposit.core)
      [addr hB txPid dex, addr hB txPid mkt, addr hB txPid owner, addr hB txPid src, addr hB txPid mint,
        addr hB txPid vault, addr hB txPid token]
      [addr hB txPid dex, addr hB txPid mkt, addr hB txPid owner, addr hB txPid src, addr hB txPid mint,
        addr hB txPid vault, addr hB txPid token])
    (core : credit.contract (accKey txS (addr hB txPid Deposit.core)) cpi (poolDepositOp k) (poolCashOff k)) :
    let at_ := AccountView.dataPtr (addr hB txPid mkt)
    credit.allowed ((txS).readU64 (at_ + poolCashOff k)) a.amount ∧
    t.readU64 (at_ + poolCashOff k) = credit.update ((txS).readU64 (at_ + poolCashOff k)) a.amount ∧
    t.readU64 (at_ + MktOff.insFronted) = (txS).readU64 (at_ + MktOff.insFronted) ∧
    t.readU8 (at_ + MktOff.status) = (txS).readU8 (at_ + MktOff.status) := by
  have fMkt := addr_facts N mkt
  obtain ⟨m, u, call, T⟩ := call_stages M hCall
  obtain ⟨hSp, hPriv, hHandler, hLinked, hFrame⟩ := before_call M W hMid T
  obtain ⟨layout', hKey, hHdr, hSame, hWrt⟩ := layout.transport hFrame hPriv (List.Subset.refl _)
    (fun _ ha => Or.inr ha) (by simp) (by simp)
  have hMktHdr := hHdr (addr hB txPid mkt) (by simp)
  have old (off : UInt64) (h : off.toNat + 8 ≤ MktOff.size.toNat) :
      m.readU64 (AccountView.dataPtr (addr hB txPid mkt) + off) =
        (txS).readU64 (AccountView.dataPtr (addr hB txPid mkt) + off) := by
    have hAt : (AccountView.dataPtr (addr hB txPid mkt) + off).toNat =
        (AccountView.dataPtr (addr hB txPid mkt)).toNat + off.toNat := (fMkt.field (w := 8) (Nat.le_trans h hM)).1
    have h2 : (AccountView.dataPtr (addr hB txPid mkt) + off).toNat + 8 ≤ 2 ^ 64 :=
      (fMkt.field (w := 8) (Nat.le_trans h hM)).2.1
    refine readU64_eq_of_memEqRange h2 fun x hx => (hSame x ?_).symm
    have h3 := hx.1
    have h4 := hx.2
    have h8 : (8 : UInt64).toNat = 8 := rfl
    exact ⟨by omega, by omega⟩
  obtain ⟨hOpAt, hAmount⟩ := sent_bytes M T
  have hOwn : accOwner m (addr hB txPid mkt) = accKey m (addr hB txPid Deposit.core) :=
    (hMktHdr.owner.trans (owner_at N mkt)).trans (hOwner.trans ((key_at_start N Deposit.core).symm.trans hKey.symm))
  have hLen : MktOff.size.toNat ≤ (m.readU64 (addr hB txPid mkt + ABI.accDataLenOffset)).toNat := by
    rw [hMktHdr.dataLen, len_at N mkt]
    exact hM
  have hTop : m.stackSp.toNat ≤ STACK_MEM_HI.toNat ∧ 544 ≤ m.stackSp.toNat := by
    rw [hSp]
    decide
  have hCore : credit.contract (accKey m (addr hB txPid Deposit.core)) m.cpiHandler (poolDepositOp k)
      (poolCashOff k) := by
    rw [hHandler, hKey]
    exact core
  have wire : CpiInvokeSpec m u call (addr hB txPid Deposit.core) ⟨mid.stackSp - 72, 9⟩
      (coreMetas (addr hB txPid dex) (addr hB txPid mkt) (addr hB txPid owner) (addr hB txPid src)
        (addr hB txPid mint) (addr hB txPid vault) (addr hB txPid token))
      [addr hB txPid dex, addr hB txPid mkt, addr hB txPid owner, addr hB txPid src, addr hB txPid mint,
        addr hB txPid vault, addr hB txPid token] := T.wire
  have hEffects := (marketCallEffects (change := credit) (off := poolCashOff k) (op := poolDepositOp k)
    (amt := a.amount) layout' (fun _ ha => Or.inl ha) (poolCashOff_le k) hTop.1 wire T.signed
    (T.frame.relax hTop.2) wire.dataLen (hOpAt.trans hOp) hAmount hOwn hLen hCore hLinked
    (T.linked.trans T.linkedBefore.symm)).1 (hWrt.trans writable)
  obtain ⟨hAllowed, hCash, hFronted, hStat, _⟩ := hEffects
  rw [old _ (poolCashOff_le k)] at hAllowed hCash
  rw [old _ (by decide)] at hFronted
  have hAt : (AccountView.dataPtr (addr hB txPid mkt) + MktOff.status).toNat =
      (AccountView.dataPtr (addr hB txPid mkt)).toNat + MktOff.status.toNat :=
    (fMkt.field (w := 1) (Nat.le_trans (by decide) hM)).1
  have hIn : MktOff.status.toNat < MktOff.size.toNat := by decide
  exact ⟨hAllowed, hCash, hFronted, hStat.trans (hSame _ ⟨by omega, by omega⟩).symm⟩

end Percolator.Verify.DepositTx
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.DepositTx."
