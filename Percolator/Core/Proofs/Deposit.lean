import Percolator.Core.Audit.Deposit
import Percolator.Core.Proofs.Cash
import Percolator.Core.Proofs.Pots

/-! Proofs of the promises in `Audit/Deposit.lean`. -/
namespace Percolator.Core.Proofs.Deposit
open LeanSVM LeanSVM.Verify.ConstructiveChainAuto LeanSVM.Verify.HandlerContract
open LeanSVM.Verify hiding OnlyBalance OnlyBytes
open LeanSVM.Verify.VerifiedHandler LeanSVM.Verify.VerifiedCpiHandler LeanSVM.Verify.ConstructiveAuto
open LeanSVM.Verify.TxForward LeanSVM.Verify.CpiReadback
open LeanSVM.Verify.CheckedDispatch (bind_ok)
open Percolator Percolator.Core Percolator.Core.Audit Percolator.Core.Audit.Deposit
open Percolator.Core.VaultOps Percolator.Core.Impl Percolator.Core.Proofs Percolator.Core.Proofs.CashFrame
open Percolator.Verify.AbstractVaultSpecs Percolator.Verify.AbstractToken2022VaultCpi
open Percolator.Verify.TypedChainComposition LeanSVM.Verify.Token2022Transfer

/-! ### The three places in the records -/

def size : Goal → UInt64
  | .portfolio => PflOff.size
  | _ => Market.size
def magic : Goal → UInt32
  | .portfolio => MAGIC_PORTFOLIO
  | _ => MAGIC_MARKET
def linkOff : Goal → UInt64
  | .portfolio => PortfolioHeader.dexOff
  | _ => Market.dexOff
def heldOff : Goal → UInt64
  | .portfolio => PortfolioHeader.capitalOff
  | .insurance => Market.insuranceOff
  | .buffer => Market.bufferOff
def totalOff : Goal → UInt64
  | .portfolio => Dex.totalCapitalOff
  | .insurance => Dex.totalInsuranceOff
  | .buffer => Dex.totalBufferOff
def isMarket : Goal → Bool
  | .portfolio => false
  | _ => true
@[reducible] def handler (g : Goal) :=
  depositHandler (size g) (magic g) (linkOff g) (heldOff g) (totalOff g) (isMarket g)

theorem fit (g : Goal) : 4 ≤ (size g).toNat ∧ (linkOff g).toNat + 32 ≤ (size g).toNat ∧
    (heldOff g).toNat + 8 ≤ (size g).toNat ∧ (totalOff g).toNat + 8 ≤ Dex.size.toNat ∧
    (isMarket g = true → Market.statusOff.toNat + 1 ≤ (size g).toNat) := by
  cases g
  all_goals decide

theorem route_eq (g : Goal) (s : SvmState) : route g.op ACC_MEM_LO s = runVault7 (handler g) ACC_MEM_LO s := by
  cases g
  all_goals rfl

/-- The program runs the handler of this kind. -/
theorem routed {g : Goal} {c : Chain} {pid : Pubkey} {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray}
    {t : SvmState} (fits : AgaveTxBounds c ms sg ix) (is : byteArrayRead ix 0 = g.op)
    (hD : Percolator.Core.dispatch ACC_MEM_LO (serializeTx c ms sg ix pid) = .ok () t) :
    runVault7 (handler g) ACC_MEM_LO (withFrame .empty (serializeTxWithCpi c ms sg ix pid defaultCpiHandler)) =
      .ok () t := by
  obtain ⟨o, hCode, hHand⟩ := routeOK fits (hCpi := defaultCpiHandler) hD
  have hC := hCode.symm.trans is
  cases g with
  | portfolio =>
    have ho : o = .depositCollateral := by
      clear hHand
      cases o
      all_goals first | rfl | exact absurd hC (by decide)
    subst ho
    exact hHand
  | insurance =>
    have ho : o = .depositInsurance := by
      clear hHand
      cases o
      all_goals first | rfl | exact absurd hC (by decide)
    subst ho
    exact hHand
  | buffer =>
    have ho : o = .depositBuffer := by
      clear hHand
      cases o
      all_goals first | rfl | exact absurd hC (by decide)
    subst ho
    exact hHand

/-- A successful deposit, up to and including the payment. `s` is the memory just before the payment. -/
structure Paid (d : Call) (t : SvmState) (b : Slots d.c d.metas d.sg d.ix d.pid) (s : SvmState) : Prop where
  after : d.after = commitTx d.c d.metas d.sg t
  nd : ∀ i, b.nonDup i = true
  auth : Authorization b vaultSlots
  dex : StateSlot b 0 Dex.size
  dexIs : (b.acct 0).data.size = Dex.size.toNat ∧ (b.acct 0).owner = d.pid ∧
    byteArrayReadU32 (b.acct 0).data 0 = MAGIC_DEX
  goal : StateSlot b 1 (size d.kind)
  goalIs : (b.acct 1).data.size = (size d.kind).toNat ∧ (b.acct 1).owner = d.pid ∧
    byteArrayReadU32 (b.acct 1).data 0 = magic d.kind
  link : byteArrayReadPubkey (b.acct 1).data (linkOff d.kind).toNat = b.key 0
  open_ : isMarket d.kind = true → byteArrayRead (b.acct 1).data Market.statusOff.toNat = STATUS_ACTIVE ∨
    byteArrayRead (b.acct 1).data Market.statusOff.toNat = STATUS_WINDDOWN
  amount : 0 < d.amount ∧
    (byteArrayReadU64 (b.acct 1).data (heldOff d.kind).toNat).toNat + d.amount.toNat < 2 ^ 64 ∧
    (byteArrayReadU64 (b.acct 0).data (totalOff d.kind).toNat).toNat + d.amount.toNat < 2 ^ 64 ∧
    (byteArrayReadU64 (b.acct 0).data Dex.vaultBalanceOff.toNat).toNat + d.amount.toNat < 2 ^ 64
  stores : ∃ s1 s2, storeU64 (b.dataPtr 1) (heldOff d.kind)
        (byteArrayReadU64 (b.acct 1).data (heldOff d.kind).toNat + d.amount)
        (withFrame .empty (b.sPreCpi defaultCpiHandler)) = .ok () s1 ∧
      storeU64 (b.dataPtr 0) (totalOff d.kind)
        (byteArrayReadU64 (b.acct 0).data (totalOff d.kind).toNat + d.amount) s1 = .ok () s2 ∧
      storeU64 (b.dataPtr 0) Dex.vaultBalanceOff
        (byteArrayReadU64 (b.acct 0).data Dex.vaultBalanceOff.toNat + d.amount) s2 = .ok () s
  writes : MemStackOr b.sPre s (TxCommitFrame.dirtyData b [1, 0])
  paid : TokenEffectGen b 3 5 4 2 d.amount s t
  classic : d.tokProg.key = splTokenProgId
  allowed : splV1AuthOk (b.acct 3) (b.key 2) d.amount

/-- The payment into the vault is one transfer, and SPL Token does it. -/
theorem payment {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {pid : Pubkey}
    (b : Slots c ms sg ix pid) (nd : ∀ i, b.nonDup i = true) (auth : Authorization b vaultSlots) {s t : SvmState}
    (fw : MemStackOr b.sPre s (TxCommitFrame.dirtyData b [1, 0])) (hCpi : s.cpiHandler = defaultCpiHandler)
    (hCal : s.callerProgramId = pubkeyToBytes pid) (hPriv : s.callerSlotPrivileges = b.sPre.callerSlotPrivileges)
    (hLo : 376 ≤ s.stackSp.toNat) (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat) {amount : UInt64} {dec : UInt8}
    (run : CPI.tokenTransferChecked (b.slotPtr 6) (b.slotPtr 3) (b.slotPtr 4) (b.slotPtr 5) (b.slotPtr 2)
      amount dec s = .ok () t) : TokenEffectGen b 3 5 4 2 amount s t ∧ b.key 6 = splTokenProgId := by
  have hPol := defaultCpiHandler_satisfies_cpiPolicyAgave pid
  rcases auth.tokenProgram with tok | tok
  · exact ⟨transfer_effect_user_post b nd tok hPol fw (by decide) (by decide) hCpi hCal hPriv ⟨hLo, hHi⟩ run, tok⟩
  · obtain ⟨a, sA, _, hALo, hAHi, hAH, hAC, hAPriv, hASp, hAbvA, r0, r1, r2, r3, hExec⟩ :=
      unsigned_prep_sA (token := (6 : Fin 7)) (src := 3) (dst := 5) (mint := 4) (auth := 2) b hLo hHi run
    have key := (b.slot_hdr_info_of_unchanged (nd 6) (b.hdr_unchanged_of_inDirtyDataSlots fw (nd 6))).1
    have p := mirrorExecTransferChecked_prep (token := (6 : Fin 7)) (src := 3) (dst := 5) (mint := 4) (auth := 2)
      b nd hCpi hAH hAC hAPriv hASp hALo hAHi hAbvA r0 r1 r2 r3 (key.trans tok) hExec
    exact absurd p.hHandCall (Pots.not_2022 p.h22)

theorem paid (d : Call) (h : d.ok) : ∃ t b s, Paid d t b s := by
  obtain ⟨t, hD, hRun⟩ := run_of_ok h
  have ft := fit d.kind
  obtain ⟨b, s0, s1, s2, s, nd, _, dx, fd, a, fa, auth, hLink, hOpen, hPos, hF1, hF2, hF3, hs0, hSt1, hSt2, hSt3,
    hCpiS, hCalS, hPrivS, hSpLo, hSpHi, hXfer⟩ :=
    peel_depositHandler d.fits (size d.kind) (magic d.kind) (linkOff d.kind) (heldOff d.kind) (totalOff d.kind)
      (isMarket d.kind) ft.1 ft.2.1 ft.2.2.1 ft.2.2.2.1 ft.2.2.2.2 (routed d.fits d.isDeposit.2 hD)
  have fw := cash_fw_of_stores nd dx a ft.2.2.1 ft.2.2.2.1 hs0 hSt1 hSt2 hSt3
  have pay := payment b nd auth fw hCpiS hCalS hPrivS hSpLo hSpHi hXfer
  subst hs0
  exact ⟨t, b, s, hRun, nd, auth, dx, fd, a, fa, hLink, hOpen, ⟨hPos, hF1, hF2, hF3⟩, ⟨s1, s2, hSt1, hSt2, hSt3⟩,
    fw, pay.1, pay.2, cash_spl_auth_of_xfer nd pay.2 fw hCpiS hSpLo hSpHi hXfer⟩

variable {d : Call} {t : SvmState} {b : Slots d.c d.metas d.sg d.ix d.pid} {s : SvmState}

theorem Paid.frame (p : Paid d t b s) : FrameSlots b 3 5 b.sPre t :=
  frameGen_to_slots b p.nd (withdraw_frame b p.paid p.writes (by decide))

theorem Paid.keeps {i : Fin 7} (p : Paid d t b s) (h3 : i ≠ 3) (h5 : i ≠ 5)
    (w : metaIsWritable d.metas (b.key i) = true) (live : (b.acct i).lamports ≠ 0) :
    TxCommitFrame.SlotReadback b t i ∧
      ((commitTx d.c d.metas d.sg t).acctOrEmpty (b.key i)).lamports = (b.acct i).lamports :=
  TxCommitFrame.readback_of_header ⟨p.nd i, w⟩ live fun x hx =>
    (b.hdr_unchanged_of_inDirtyDataSlots p.writes (p.nd i) x hx).trans (clean_of_dirtySlots2 p.nd
      (eff_frame_slots p.nd p.paid) (slotPrefix (b := b) (i := i) (w := 88) (by decide)) h3 h5 x hx)

/-! ### The records after the call -/

/-- The three stores one by one: which slot each of them can change. -/
theorem Paid.steps (p : Paid d t b s) : ∃ s1 s2,
    storeU64 (b.dataPtr 1) (heldOff d.kind) (byteArrayReadU64 (b.acct 1).data (heldOff d.kind).toNat + d.amount)
      (withFrame .empty (b.sPreCpi defaultCpiHandler)) = .ok () s1 ∧
    storeU64 (b.dataPtr 0) (totalOff d.kind) (byteArrayReadU64 (b.acct 0).data (totalOff d.kind).toNat + d.amount)
      s1 = .ok () s2 ∧
    storeU64 (b.dataPtr 0) Dex.vaultBalanceOff
      (byteArrayReadU64 (b.acct 0).data Dex.vaultBalanceOff.toNat + d.amount) s2 = .ok () s ∧
    MemStackOr (withFrame .empty (b.sPreCpi defaultCpiHandler)) s1 (TxCommitFrame.dirtyData b [1]) ∧
    MemStackOr s1 s (TxCommitFrame.dirtyData b [0]) := by
  obtain ⟨s1, s2, h1, h2, h3⟩ := p.stores
  have ft := fit d.kind
  have g : (b.dataPtr 1).toNat + (size d.kind).toNat < 2 ^ 64 := p.goal.span.2
  have x : (b.dataPtr 0).toNat + Dex.size.toNat < 2 ^ 64 := p.dex.span.2
  have v : Dex.vaultBalanceOff.toNat + 8 ≤ Dex.size.toNat := by decide
  have n1 : (b.dataPtr 1 + heldOff d.kind).toNat + 8 ≤ 2 ^ 64 := by
    rw [u64_add_toNat_noWrap (by omega)]
    omega
  have n2 : (b.dataPtr 0 + totalOff d.kind).toNat + 8 ≤ 2 ^ 64 := by
    rw [u64_add_toNat_noWrap (by omega)]
    omega
  have n3 : (b.dataPtr 0 + Dex.vaultBalanceOff).toNat + 8 ≤ 2 ^ 64 := by
    rw [u64_add_toNat_noWrap (by omega)]
    omega
  exact ⟨s1, s2, h1, h2, h3,
    b.dirty_of_fieldWrite (p.nd 1) (by decide) p.goal.span p.goal.fits ft.2.2.1 (StructMemWrites.storeU64 n1 h1),
    (b.dirty_of_fieldWrite (p.nd 0) (by decide) p.dex.span p.dex.fits ft.2.2.2.1
      (StructMemWrites.storeU64 n2 h2)).trans_same
      (b.dirty_of_fieldWrite (p.nd 0) (by decide) p.dex.span p.dex.fits v (StructMemWrites.storeU64 n3 h3))⟩

theorem Paid.dexMid (p : Paid d t b s) : Dex.read s (b.dataPtr 0) = d.kind.dexAdds d.dexNow d.amount := by
  obtain ⟨s1, s2, -, h2, h3, f1, -⟩ := p.steps
  have old : Dex.read s1 (b.dataPtr 0) = d.dexNow :=
    ((p.dex.keep (svm_codec Dex) (p.nd 0) f1 (by decide)).trans ((frameDex ..).trans (readCpi Dex.read b _))).trans
      (Dex.readBytes_eq_read_pre b (p.nd 0) p.dex.fits).symm
  have v := (Dex.read_after_set_vaultBalance (b.dataPtr 0) _ s2 s p.dex.span h3).1
  revert h2
  cases d.kind with
  | portfolio =>
    intro h2
    rw [(Dex.read_after_set_totalCapital (b.dataPtr 0) _ s1 s2 p.dex.span h2).1, old] at v
    exact v
  | insurance =>
    intro h2
    rw [(Dex.read_after_set_totalInsurance (b.dataPtr 0) _ s1 s2 p.dex.span h2).1, old] at v
    exact v
  | buffer =>
    intro h2
    rw [(Dex.read_after_set_totalBuffer (b.dataPtr 0) _ s1 s2 p.dex.span h2).1, old] at v
    exact v

theorem Paid.dexAfter (p : Paid d t b s) (f : d.funded) :
    dexRec d.after d.dex.key = d.kind.dexAdds d.dexNow d.amount ∧ (d.after.acctOrEmpty d.dex.key).owner = d.pid ∧
    (d.after.acctOrEmpty d.dex.key).lamports = (d.c.acctOrEmpty d.dex.key).lamports ∧
    (d.after.acctOrEmpty d.dex.key).data.size = (d.c.acctOrEmpty d.dex.key).data.size := by
  obtain ⟨r, l⟩ := p.keeps (i := 0) (by decide) (by decide) p.dex.writable (f.1 d.dex.key (by simp))
  rw [p.after]
  exact ⟨((r.readStruct (svm_codec Dex) p.dex.fits).trans
    (xfer_keeps_state (svm_codec Dex) p.nd p.paid p.dex (by decide) (by decide))).trans p.dexMid,
    r.owner_eq.trans p.dexIs.2.1, l, r.data_size_eq⟩

/-- The portfolio after the call: more free money, the same positions. -/
theorem portfolioAfter {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {pid : Pubkey}
    {b : Slots c ms sg ix pid} {s0 s1 s t : SvmState} {amount v : UInt64} (nd : ∀ i, b.nonDup i = true)
    (start : s0 = withFrame .empty (b.sPreCpi defaultCpiHandler))
    (full : StateSlot b 1 portfolioLayout.totalSize) (size : portfolioLayout.totalSize.toNat = (b.acct 1).data.size)
    (h1 : storeU64 (b.dataPtr 1) PortfolioHeader.capitalOff v s0 = .ok () s1)
    (f2 : MemStackOr s1 s (TxCommitFrame.dirtyData b [0])) (e : TokenEffectGen b 3 5 4 2 amount s t)
    (r : TxCommitFrame.SlotReadback b t 1) :
    PortfolioHeader.readBytes ((commitTx c ms sg t).acctOrEmpty (b.key 1)).data =
      { PortfolioHeader.readBytes (b.acct 1).data with capital := v } ∧
    ∀ j < 8, portfolioLayout.readSlotBytes ((commitTx c ms sg t).acctOrEmpty (b.key 1)).data j =
      portfolioLayout.readSlotBytes (b.acct 1).data j := by
  let a := portfolioHeaderSlot full
  obtain ⟨new, w⟩ := PortfolioHeader.read_after_set_capital (b.dataPtr 1) _ _ s1 a.span h1
  have old : PortfolioHeader.read s0 (b.dataPtr 1) = PortfolioHeader.readBytes (b.acct 1).data := by
    rw [start]
    exact (show _ = PortfolioHeader.read b.sPre (b.dataPtr 1) from readCpi PortfolioHeader.read b _).trans
      (a.readPre (svm_codec PortfolioHeader) (nd 1)).symm
  rw [old] at new
  have fits := Nat.le_of_eq size
  have l1 : SameLegs b s t :=
    legs_of_slots_transfer (src := 3) (dst := 5) nd fits (eff_frame_slots nd e) (by decide) (by decide)
  have l2 : SameLegs b s1 s := legs_of_clean (nd 1) fits f2 (by decide)
  have l3 : SameLegs b b.sPre s1 := fun j hj =>
    (legLens.readElem_eq_of_hdr_structWrites full.span hj (fun _ hg => (List.mem_singleton.mp hg) ▸ by decide) w).trans
      (by
        rw [start]
        exact readCpi Leg.read b _)
  obtain ⟨x, hx, legs⟩ := commit_legs r fits fun j hj => (l1 j hj).trans ((l2 j hj).trans (l3 j hj))
  have back := r.readStruct (svm_codec PortfolioHeader) a.fits
  have sent := xfer_keeps_state (svm_codec PortfolioHeader) nd e a (by decide) (by decide)
  have kept := a.keep (svm_codec PortfolioHeader) (nd 1) f2 (by decide)
  refine ⟨back.trans (sent.trans (kept.trans new)), fun j hj => ?_⟩
  rw [lookup_eq hx]
  exact legs j hj

/-- The market after the call, for a store into one of its words. -/
theorem marketAfter {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {pid : Pubkey}
    {b : Slots c ms sg ix pid} {s0 s1 s t : SvmState} {amount : UInt64} {m : Market → Market}
    (nd : ∀ i, b.nonDup i = true) (start : s0 = withFrame .empty (b.sPreCpi defaultCpiHandler))
    (a : StateSlot b 1 Market.size) (new : Market.read s1 (b.dataPtr 1) = m (Market.read s0 (b.dataPtr 1)))
    (f2 : MemStackOr s1 s (TxCommitFrame.dirtyData b [0])) (e : TokenEffectGen b 3 5 4 2 amount s t)
    (r : TxCommitFrame.SlotReadback b t 1) :
    Market.readBytes ((commitTx c ms sg t).acctOrEmpty (b.key 1)).data = m (Market.readBytes (b.acct 1).data) := by
  have old : Market.read s0 (b.dataPtr 1) = Market.readBytes (b.acct 1).data := by
    rw [start]
    exact ((frameMarket ..).trans (readCpi Market.read b _)).trans (a.readPre (svm_codec Market) (nd 1)).symm
  rw [old] at new
  have back := r.readStruct (svm_codec Market) a.fits
  have sent := xfer_keeps_state (svm_codec Market) nd e a (by decide) (by decide)
  have kept := a.keep (svm_codec Market) (nd 1) f2 (by decide)
  exact back.trans (sent.trans (kept.trans new))

theorem Paid.goalAfter (p : Paid d t b s) (f : d.funded) :
    (match d.kind with
      | .portfolio => portfolioRec d.after d.goal.key = { d.portfolio with capital := d.portfolio.capital + d.amount } ∧
          ∀ j < MAX_LEGS.toNat,
            legAt (d.after.acctOrEmpty d.goal.key).data j = legAt (d.c.acctOrEmpty d.goal.key).data j
      | .insurance => marketRec d.after d.goal.key = { d.market with insurance := d.market.insurance + d.amount }
      | .buffer => marketRec d.after d.goal.key = { d.market with buffer := d.market.buffer + d.amount }) ∧
    (d.after.acctOrEmpty d.goal.key).owner = d.pid ∧
    (d.after.acctOrEmpty d.goal.key).lamports = (d.c.acctOrEmpty d.goal.key).lamports ∧
    (d.after.acctOrEmpty d.goal.key).data.size = (d.c.acctOrEmpty d.goal.key).data.size := by
  obtain ⟨r, l⟩ := p.keeps (i := 1) (by decide) (by decide) p.goal.writable (f.1 d.goal.key (by simp))
  obtain ⟨s1, s2, h1, -, -, -, f2⟩ := p.steps
  rw [p.after]
  refine ⟨?_, r.owner_eq.trans p.goalIs.2.1, l, r.data_size_eq⟩
  have g := p.goal
  have z := p.goalIs.1
  revert g h1 z
  cases d.kind with
  | portfolio => exact fun h1 g z => portfolioAfter p.nd rfl g z.symm h1 f2 p.paid r
  | insurance =>
    exact fun h1 g _ => marketAfter (m := fun m => { m with insurance := d.market.insurance + d.amount }) p.nd rfl g
      (Market.read_after_set_insurance (b.dataPtr 1) _ _ s1 g.span h1).1 f2 p.paid r
  | buffer =>
    exact fun h1 g _ => marketAfter (m := fun m => { m with buffer := d.market.buffer + d.amount }) p.nd rfl g
      (Market.read_after_set_buffer (b.dataPtr 1) _ _ s1 g.span h1).1 f2 p.paid r

/-! ### The two token accounts, and all others -/

theorem Paid.live (p : Paid d t b s) (f : d.funded) :
    t.readU64 (b.slotPtr 3 + ABI.accLamportsOffset) ≠ 0 ∧ t.readU64 (b.slotPtr 5 + ABI.accLamportsOffset) ≠ 0 := by
  refine p.paid.spl.funded p.paid.distinct (p.paid.srcLam.symm ▸ f.1 d.from_.key (by simp))
    (p.paid.dstLam.symm ▸ f.1 d.vault.key (by simp)) fun native => ?_
  have amt : splBalance s (b.slotPtr (3 : Fin 7).val) = (b.acct 3).splAmount :=
    congrArg VaultTokenFields.amount p.paid.srcRead
  rw [amt, p.paid.srcLam]
  have few := f.2 fun z => native ((congrArg VaultTokenFields.nativeOpt p.paid.srcRead).trans z)
  have held : tokens d.c d.from_.key = (d.c.acctOrEmpty d.from_.key).splAmount.toNat :=
    Money.tokens_eq (.inl p.paid.srcOwner)
  exact held ▸ few

theorem Paid.vault (p : Paid d t b s) (f : d.funded) :
    OnlyBalance (d.c.acctOrEmpty d.vault.key) (d.after.acctOrEmpty d.vault.key) ∧
    (d.after.acctOrEmpty d.vault.key).splAmount = splBalance t (b.slotPtr 5) := by
  rw [p.after]
  exact token_after (i := 5) p.nd p.paid p.writes (by decide) (.inr rfl) (by decide) (.inl ⟨rfl, rfl⟩) (p.live f).2

theorem Paid.payer (p : Paid d t b s) (f : d.funded) {hi : Nat}
    (tight : hi = 129 ∨ (d.c.acctOrEmpty d.from_.key).splDelegateOpt = 0 ∧ hi = 72) :
    OnlyBytes 64 hi (d.c.acctOrEmpty d.from_.key) (d.after.acctOrEmpty d.from_.key) ∧
    (d.after.acctOrEmpty d.from_.key).splAmount = splBalance t (b.slotPtr 3) := by
  rw [p.after]
  exact token_after (i := 3) p.nd p.paid p.writes (by decide) (.inl rfl) (by decide) (.inr tight) (p.live f).1

theorem Paid.isDex (p : Paid d t b s) : IsDex d.c d.pid d.dex.key := ⟨p.dexIs.2.1, p.dexIs.1, p.dexIs.2.2⟩

theorem Paid.genuine (p : Paid d t b s) : d.Genuine := by
  refine ⟨p.isDex, ?_⟩
  have g := p.goalIs
  have k := p.link
  have o := p.open_
  revert g k o
  cases d.kind with
  | portfolio => exact fun g k _ => ⟨g.2.1, g.1, g.2.2, k⟩
  | insurance => exact fun g k o => ⟨⟨g.2.1, g.1, g.2.2, k⟩, o rfl⟩
  | buffer => exact fun g k o => ⟨⟨g.2.1, g.1, g.2.2, k⟩, o rfl⟩

theorem Paid.others (p : Paid d t b s) {k : Pubkey} (hk : k ∉ [d.goal.key, d.dex.key, d.from_.key, d.vault.key]) :
    d.after.accts k = d.c.accts k ∨
      (metaIsWritable d.metas k = true ∧ (d.c.acctOrEmpty k).lamports = 0 ∧ d.after.accts k = none) := by
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hk
  rw [p.after]
  exact others_same b p.frame hk.2.1 hk.1 hk.2.2.1 hk.2.2.2

/-! ### The sentences -/

theorem tokensArrive : TokensArrive := by
  intro d h
  obtain ⟨t, b, s, p⟩ := paid d h
  have rd := Dex.readBytes_eq_read_pre b (p.nd 0) p.dex.fits
  have mint := p.auth.quoteMint.trans (congrArg Dex.quoteMint rd).symm
  refine ⟨p.amount.1, p.auth.vault.trans (congrArg Dex.vaultPda rd).symm, mint, p.classic,
    p.auth.mintOwner.trans p.classic, fun k hk => ?_, fun f => ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with rfl | rfl
    · exact ⟨p.paid.dstOwner, p.paid.dstSize, p.paid.dstMintPre.trans mint⟩
    · exact ⟨p.paid.srcOwner, p.paid.srcSize, p.paid.srcMintPre.trans mint⟩
  obtain ⟨_, enough, room, debit, credit⟩ := p.paid.spl.effect.2.resolve_left (p.paid.distinct ∘ And.left)
  have src : splBalance s (b.slotPtr 3) = (d.c.acctOrEmpty d.from_.key).splAmount :=
    congrArg VaultTokenFields.amount p.paid.srcRead
  have dst : splBalance s (b.slotPtr 5) = (d.c.acctOrEmpty d.vault.key).splAmount :=
    congrArg VaultTokenFields.amount p.paid.dstRead
  change _ ≤ (splBalance s (b.slotPtr 3)).toNat at enough
  change (splBalance s (b.slotPtr 5)).toNat + _ < _ at room
  change splBalance t (b.slotPtr 3) = splBalance s (b.slotPtr 3) - _ at debit
  change splBalance t (b.slotPtr 5) = splBalance s (b.slotPtr 5) + _ at credit
  have src0 : tokens d.c d.from_.key = (d.c.acctOrEmpty d.from_.key).splAmount.toNat :=
    Money.tokens_eq (.inl p.paid.srcOwner)
  have dst0 : tokens d.c d.vault.key = (d.c.acctOrEmpty d.vault.key).splAmount.toNat :=
    Money.tokens_eq (.inl p.paid.dstOwner)
  constructor
  · rw [Money.tokens_eq (.inl ((p.vault f).1.1.trans p.paid.dstOwner)), dst0, (p.vault f).2, credit,
      MathAuto.toNat_add_eq room, dst]
  · rw [Money.tokens_eq (.inl ((p.payer f (.inl rfl)).1.1.trans p.paid.srcOwner)), src0, (p.payer f (.inl rfl)).2,
      debit, UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr enough), ← src]
    omega

theorem goalGetsIt : GoalGetsIt := by
  intro d h
  obtain ⟨t, b, s, p⟩ := paid d h
  refine ⟨p.genuine, fun f => ?_⟩
  have a := (p.goalAfter f).1
  have room := p.amount.2.1
  revert a room
  cases d.kind with
  | portfolio => exact fun a room => ⟨room, a⟩
  | insurance => exact fun a room => ⟨room, a⟩
  | buffer => exact fun a room => ⟨room, a⟩

theorem theDexCounts : TheDexCounts := by
  intro d h f
  obtain ⟨t, b, s, p⟩ := paid d h
  refine ⟨?_, p.amount.2.2.2, (p.dexAfter f).1⟩
  have room := p.amount.2.2.1
  revert room
  cases d.kind
  all_goals exact id

theorem onlyWithPermission : OnlyWithPermission := by
  intro d h
  obtain ⟨t, b, s, p⟩ := paid d h
  exact ⟨p.auth.signer, p.allowed⟩

theorem nothingElseChanges : NothingElseChanges := by
  intro d h
  obtain ⟨t, b, s, p⟩ := paid d h
  refine ⟨fun k hk => p.others hk, fun k hk => ?_, fun f => ⟨fun k hk => ?_, (p.vault f).1, (p.payer f (.inl rfl)).1,
    fun none => (p.payer f (.inr ⟨none, rfl⟩)).1⟩⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with rfl | rfl | rfl | rfl
    · exact p.goal.writable
    · exact p.dex.writable
    · exact p.paid.srcWritable
    · exact p.paid.dstWritable
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with rfl | rfl
    · exact (p.goalAfter f).2
    · exact (p.dexAfter f).2

theorem seven {g : Goal} {c : Chain} {pid : Pubkey} {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray}
    (fits : AgaveTxBounds c ms sg ix) (is : byteArrayRead ix 0 = g.op) (h : coreOk c pid ms sg ix = true) :
    7 ≤ ms.length := by
  obtain ⟨t, hD, -⟩ := run_of_ok h
  have ft := fit g
  exact (peel_depositHandler fits (size g) (magic g) (linkOff g) (heldOff g) (totalOff g) (isMarket g)
    ft.1 ft.2.1 ft.2.2.1 ft.2.2.2.1 ft.2.2.2.2 (routed fits is hD)).choose.hLen

theorem refusalChangesNothing : RefusalChangesNothing :=
  ⟨fun _ h => refused_same h, fun _ _ _ _ _ _ fits _ is few =>
    Bool.eq_false_iff.mpr fun h => absurd (seven fits is h) (Nat.not_le.mpr few)⟩

/-! ### The same for a chain where every writable account holds lamports, for the traces of several calls -/

theorem acct_some {c : Chain} {k : Pubkey} (h : (c.acctOrEmpty k).data.size ≠ 0) :
    c.accts k = some (c.acctOrEmpty k) := by
  cases e : c.accts k with
  | none =>
    unfold Chain.acctOrEmpty at h
    rw [e] at h
    exact absurd rfl h
  | some a => rw [lookup_eq e]

theorem goal_size {d : Call} (h : d.Genuine) : (d.c.acctOrEmpty d.goal.key).data.size ≠ 0 := by
  have goalIs := h.2
  revert goalIs
  cases d.kind with
  | portfolio =>
    intro g
    rw [g.2.1]
    decide
  | insurance | buffer =>
    intro g
    rw [g.1.2.1]
    decide

theorem funded_of_live {d : Call} (h : d.ok) (live : VaultLive d.c d.metas) : d.funded := by
  obtain ⟨-, -, -, -, -, isTok, -⟩ := tokensArrive d h
  obtain ⟨genuine, -⟩ := goalGetsIt d h
  have dexIs := genuine.1
  have writable := (nothingElseChanges d h).2.1
  have src := isTok d.from_.key (by simp)
  have vlt := isTok d.vault.key (by simp)
  have size (k : Pubkey) (hk : k ∈ [d.goal.key, d.dex.key, d.from_.key, d.vault.key]) :
      (d.c.acctOrEmpty k).data.size ≠ 0 := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with rfl | rfl | rfl | rfl
    · exact goal_size genuine
    · rw [dexIs.2.1]
      decide
    · rw [src.2.1]
      decide
    · rw [vlt.2.1]
      decide
  refine ⟨fun k hk => ?_, fun native => ?_⟩
  · have hk' : k ∈ [d.goal.key, d.dex.key, d.from_.key, d.vault.key] := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hk ⊢
      exact or_left_comm.mp hk
    exact live.1 k (writable k hk') _ (acct_some (size k hk'))
  · rw [Money.tokens_eq (.inl src.1)]
    exact UInt64.lt_iff_toNat_lt.mp
      (live.2 _ (writable _ (by simp)) _ (acct_some (size _ (by simp))) src.1 src.2.1 native)

/-- The four accounts are there after the call, with their new balances, and every other account is the same. -/
theorem books {d : Call} (h : d.ok) (live : VaultLive d.c d.metas) : ∃ x g a v,
    d.after.accts d.dex.key = some x ∧ d.after.accts d.goal.key = some g ∧
    d.after.accts d.from_.key = some a ∧ d.after.accts d.vault.key = some v ∧
    Dex.readBytes x.data = d.kind.dexAdds d.dexNow d.amount ∧
    a.splAmount = (d.c.acctOrEmpty d.from_.key).splAmount - d.amount ∧
    v.splAmount = (d.c.acctOrEmpty d.vault.key).splAmount + d.amount ∧
    ∀ k ∉ [d.goal.key, d.dex.key, d.from_.key, d.vault.key], d.after.accts k = d.c.accts k := by
  have f := funded_of_live h live
  obtain ⟨-, -, -, -, -, isTok, moved⟩ := tokensArrive d h
  obtain ⟨arrive, leave⟩ := moved f
  obtain ⟨genuine, -⟩ := goalGetsIt d h
  have dexIs := genuine.1
  obtain ⟨others, -, kept⟩ := nothingElseChanges d h
  obtain ⟨own, vlt, src, -⟩ := kept f
  have srcNow := (isTok d.from_.key (by simp)).1
  have vltNow := (isTok d.vault.key (by simp)).1
  refine ⟨_, _, _, _, acct_some ?_, acct_some ?_, acct_some ?_, acct_some ?_, (theDexCounts d h f).2.2, ?_, ?_,
    fun k hk => ?_⟩
  · rw [(own d.dex.key (by simp)).2.2, dexIs.2.1]
    decide
  · rw [(own d.goal.key (by simp)).2.2]
    exact goal_size genuine
  · rw [src.2.1, (isTok d.from_.key (by simp)).2.1]
    decide
  · rw [vlt.2.1, (isTok d.vault.key (by simp)).2.1]
    decide
  · rw [Money.tokens_eq (.inl srcNow), Money.tokens_eq (.inl (src.1.trans srcNow))] at leave
    apply UInt64.toNat_inj.mp
    rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega))]
    omega
  · rw [Money.tokens_eq (.inl vltNow), Money.tokens_eq (.inl (vlt.1.trans vltNow))] at arrive
    apply UInt64.toNat_inj.mp
    have := (d.after.acctOrEmpty d.vault.key).splAmount.toNat_lt
    rw [MathAuto.toNat_add_eq (by omega)]
    exact arrive
  · refine (others k hk).elim id fun gone => ?_
    cases e : d.c.accts k with
    | none => exact gone.2.2
    | some a => exact absurd (lookup_eq e ▸ gone.2.1) (live.1 k gone.1 a e)

end Percolator.Core.Proofs.Deposit
