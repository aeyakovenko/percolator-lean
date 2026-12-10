import LeanSVM.Verify.TxForward
import LeanSVM.Verify.TxBuilderAuto
import LeanSVM.Verify.StructFrameAuto
import LeanSVM.Verify.ChainLiveness
import LeanSVM.Verify.ConstructiveChainAuto
import Percolator.Verify.TypedSimpleSpecs
import Percolator.Verify.TypedTradeAndLiqSpecs
import Percolator.Verify.TypedKernelSpecs
import Percolator.Verify.TypedChainComposition
namespace Percolator.Verify.TypedWindDownAndLiveness
open LeanSVM LeanSVM.Verify HandlerAuto ExecAuto SymExec TxBuilderAuto WireAuto WireAuto.CpiBufAuto
open TxCommitFrame TxForward FrameAuto ConstructiveChainAuto Percolator.TypedAccounts
open LeanSVM.Verify.ChainLiveness (serializeTx_slot_accIsWritable)
/-- Serialization resets the stack pointer independently of the persistent chain. -/
theorem serializeTx_stack_aligned (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey) (ix : ByteArray)
    (pid : Pubkey) : (serializeTx c metas signers ix pid).stackSp = 0x300000000 ∧
      (serializeTx c metas signers ix pid).stackSp.toNat % 8 = 0 :=
  ⟨rfl, show (0x300000000 : UInt64).toNat % 8 = 0 by decide⟩
theorem bind_step {α β : Type} {f : SolanaM α} {k : α → SolanaM β} {s t u : SvmState} {a : α} {b : β}
    (first : f s = .ok a t) (next : k a t = .ok b u) : (f >>= k) s = .ok b u := (bind_ok_iff ..).mpr ⟨a, t, first, next⟩
theorem guard {p : Bool} {err : UInt64} {s : SvmState} (h : p = true) : SolanaM.require p err s = .ok () s :=
  (require_ok_iff ..).mpr ⟨h, rfl⟩
theorem slot_acct {c metas sg ix pid n} (b : TxSlotBundle c metas sg ix pid n) {i : Fin n} {a : ChainAcct}
    (h : c.accts (b.key i) = some a) : b.acct i = a := by simp [TxSlotBundle.acct, Chain.acctOrEmpty, h]
private theorem read_pre {c metas sg ix pid n} {α : Type} (codec : TypedStructCodec α)
    (b : TxSlotBundle c metas sg ix pid n) {i : Fin n} (nd : b.nonDup i = true) {a : ChainAcct}
    (ha : c.accts (b.key i) = some a) (le : codec.size.toNat ≤ (b.acct i).data.size) :
    codec.readBytes a.data = codec.read b.sPre (b.dataPtr i.val) := by
  simpa only [slot_acct b ha, TxSlotBundle.dataPtr] using ((slotFacts b i.isLt nd).readStruct codec le).symm
theorem writable {c metas sg ix pid n} (b : TxSlotBundle c metas sg ix pid n) {i : Fin n} (nd : b.nonDup i = true)
    (hw : metaIsWritable metas (b.key i) = true) :
    AccountView.requireWritable (b.slotPtr i.val) Err.invalidAccountData b.sPre = .ok () b.sPre :=
  (fwd_checkWritable _ _ _ ((serializeTx_slot_accIsWritable c metas sg ix pid b.hB
    (Nat.lt_of_lt_of_le i.isLt b.hLen) (b.hNonDup i nd)).mpr hw)).run
theorem owned_magic {c metas sg ix pid n} (b : TxSlotBundle c metas sg ix pid n) {i : Fin n} (nd : b.nonDup i = true)
    {a : ChainAcct} {size : UInt64} {magic : UInt32} (ha : c.accts (b.key i) = some a) (ho : a.owner = pid)
    (hs : a.data.size = size.toNat) (fit : 4 ≤ size.toNat) (hm : byteArrayReadU32 a.data 0 = magic) {err : UInt64} :
    checkOwnedMagic (b.slotPtr i.val) b.progIdPtr size magic err b.sPre = .ok () b.sPre := by
  obtain ⟨sf, ae⟩ : _ ∧ _ := ⟨slotFacts b i.isLt nd, slot_acct b ha⟩
  have mag := sf.readU32 0 (ae ▸ hs ▸ fit)
  rw [UInt64.toNat_zero, ae, hm] at mag
  exact bind_step (fwd_checkOwned _ _ _ _ (sf.owner.trans (ae ▸ ho) |>.trans b.lift_progId.symm)
    (sf.dataLen.trans (by rw [ae, hs, UInt64.ofNat_toNat]))).run
    (fwd_checkMagic _ _ _ _ (by simpa only [u64_add_0, TxSlotBundle.dataPtr] using mag)).run
theorem clock_sample {c metas sg ix pid n} (b : TxSlotBundle c metas sg ix pid n) :
    ∃ t, Core.Kernels.getClockSlot b.sPre = .ok c.slot t ∧
      MemStackOr b.sPre t (fun _ => False) ∧ t.stackSp = STACK_MEM_HI - 40 := by
  obtain ⟨sr, sa⟩ : MathSpecs.StackRoom b.sPre 41 ∧ b.sPre.stackSp.toNat % 8 = 0 :=
    ⟨⟨show 41 ≤ STACK_MEM_HI.toNat by decide, show STACK_MEM_HI.toNat ≤ _ by decide⟩,
      show STACK_MEM_HI.toNat % 8 = 0 by decide⟩
  obtain ⟨_, t, exec, hrl, sp⟩ := fwd_getClockSlot b.sPre sr sa
  unfold LeanSVM.getClockSlot at exec
  obtain ⟨_, _, a, rest⟩ := (bind_ok_iff ..).mp exec.run
  obtain ⟨_, _, r, rest⟩ := (bind_ok_iff ..).mp rest
  obtain ⟨chk, next⟩ := SvmPeel.bind_require_ok rest
  exact ⟨t, bind_step a (bind_step r (bind_step (guard chk)
    (by simpa only [LeanSVM.loadU64, u64_add_0, show b.sPre.slot = c.slot from rfl, hrl] using next))), exec.mem, sp⟩
theorem route_serialized {c metas sg ix pid} (bounds : AgaveTxBounds c metas sg ix) (hlen : 0 < ix.size) :
    Core.dispatch ACC_MEM_LO (serializeTx c metas sg ix pid) =
      TypedChainComposition.route (byteArrayRead ix 0) ACC_MEM_LO (serializeTx c metas sg ix pid) := by
  have hB := bounds.2.2
  have len : 1 ≤ (UInt64.ofNat ix.size).toNat := by
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
    exact hlen
  have byte := ChainLiveness.serializeTx_ix_readU8 c metas sg ix pid bounds 0 hlen
  rw [show (UInt64.ofNat 0) = 0 from rfl, u64_add_0] at byte
  rw [TypedChainComposition.dispatch_eq_route
    (serializeTx_valid_input_of_bounds c metas sg ix pid bounds).parseIxOnly_valid len, byte]
private theorem leg_in_pfl {p : Ptr} (fspan : SpanValid p portfolioLayout.totalSize) {idx : UInt64}
    (hi : idx.toNat < 8) {x : Ptr} (hx : inSpan (Core.Kernels.legPtrAt p idx) Leg.size x) :
    inSpan p portfolioLayout.totalSize x := by
  have hf := portfolioLayout.frame_of_spanValid fspan
  have hNW := hf.noWrap
  have hBH : (portfolioLayout.arrBase p).toNat = p.toNat + portfolioLayout.hdr.size.toNat :=
    u64_add_toNat_noWrap (by omega)
  have hxA := (portfolioLayout.tailFrame hf).inSpan_slotAddr_sub hi (by
    change inSpan (portfolioLayout.slotPtr p idx) portfolioLayout.stride x at hx
    rwa [portfolioLayout.slotPtr_eq_slotAddr] at hx)
  unfold inSpan at hxA ⊢
  rw [hBH, (portfolioLayout.tailFrame hf).totalBytes_toNat, portfolioLayout.totalSize_toNat] at *
  exact ⟨by omega, by omega⟩
private theorem slot_prep {c metas sg ix pid n} (b : TxSlotBundle c metas sg ix pid n) (i : Fin n)
    {a : ChainAcct} {sz : UInt64} {magic : UInt32} (nd : b.nonDup i = true) (ha : c.accts (b.key i) = some a)
    (ho : a.owner = pid) (hs : a.data.size = sz.toNat) (fit : 4 ≤ sz.toNat) (hm : byteArrayReadU32 a.data 0 = magic) :
    checkOwnedMagic (b.slotPtr i.val) b.progIdPtr sz magic PErr.invalidMagic b.sPre = .ok () b.sPre ∧
      SpanValid (b.dataPtr i.val) sz ∧ sz.toNat ≤ (b.acct i).data.size := by
  have om := owned_magic b nd ha ho hs fit hm (err := PErr.invalidMagic)
  obtain ⟨-, -, -, -, -, -, sp⟩ := b.lift_checkOwnedMagic nd fit om
  exact ⟨om, sp, slot_acct b ha ▸ Nat.le_of_eq hs.symm⟩
private theorem struct_frame {p : Ptr} {sa sb : SvmState} {W : Ptr → Prop} {sz off wd : UInt64}
    (sp : SpanValid p sz) (fit : off.toNat + wd.toNat ≤ sz.toNat) (hw : StructMemWrites p [⟨off, wd⟩] sa sb)
    (sub : ∀ x, inSpan p sz x → W x) : MemStackOr sa sb W :=
  MemStackOr.weaken (fun _ ⟨_, hg, hx⟩ => by
    cases List.mem_singleton.mp hg
    exact sub _ (sp.inSpan_sub fit hx)) hw
def windDownMetas (mktKey : Pubkey) : List TxAccMeta := [⟨mktKey, true⟩]
def windDownIx : ByteArray := ⟨#[IxOp.startWindDown]⟩
/-- A permissionless Op 14 commits the complete market record with only its
status changed, and preserves the rest of the account database. -/
theorem op14_startWindDown_constructive (c : Chain) (pid mktKey : Pubkey) (a : ChainAcct) (ha : c.accts mktKey = some a)
    (ho : a.owner = pid) (hs : a.data.size = Market.size.toNat) (hm : (Market.readBytes a.data).magic = MAGIC_MARKET)
    (active : (Market.readBytes a.data).status = STATUS_ACTIVE)
    (stale : (Market.readBytes a.data).lastOracleSlot.toNat +
      (Market.readBytes a.data).maxStaleness.toNat < c.slot.toNat)
    (bounds : AgaveTxBounds c (windDownMetas mktKey) [] windDownIx) :
    ∃ t, Core.dispatch ACC_MEM_LO (serializeTx c (windDownMetas mktKey) [] windDownIx pid) = .ok () t ∧
      let post := commitTx c (windDownMetas mktKey) [] t
      (∃ a', post.accts mktKey = some a' ∧ a'.owner = pid ∧ a'.data.size = Market.size.toNat ∧
        Market.readBytes a'.data = { Market.readBytes a.data with status := STATUS_WINDDOWN }) ∧
      ∀ key, key ≠ mktKey → post.accts key = c.accts key := by
  let b : TxSlotBundle c (windDownMetas mktKey) [] windDownIx pid 1 :=
    AgaveConstructiveStep.ofBounds bounds (by simp [windDownMetas])
  have wr := ChainLiveness.metaIsWritable_of_getElem (windDownMetas mktKey) (by decide : 0 < 1) rfl
  obtain ⟨ownM, span, ms⟩ := slot_prep b 0 rfl ha ho hs (by decide) hm
  have pre := read_pre (svm_codec Market) b (i := 0) rfl ha ms
  obtain ⟨clk, hclk, hframe, _⟩ := clock_sample b
  have clkRead := (Market.read_eq_of_memStackOr span hframe (by simp)).trans pre.symm
  have le : (Market.readBytes a.data).lastOracleSlot ≤ c.slot := UInt64.le_iff_toNat_le.mpr (by omega)
  have age : (Market.readBytes a.data).maxStaleness < c.slot - (Market.readBytes a.data).lastOracleSlot :=
    UInt64.lt_iff_toNat_lt.mpr (UInt64.toNat_sub_of_le _ _ le ▸ by omega)
  have hRun : Core.SimpleOps.handleStartWindDown ACC_MEM_LO b.sPre =
      .ok () (clk.writeU8 (b.dataPtr 0 + Market.statusOff) STATUS_WINDDOWN) := by
    unfold Core.SimpleOps.handleStartWindDown
    refine bind_step (bind_step (fwd_unpack1 b _ (by decide) (fun _ _ => rfl)).run
      (bind_step (writable b (i := 0) rfl wr) (bind_step ownM rfl))) <|
      bind_step ((Market.get_status_ok_iff ..).mpr ⟨rfl, rfl⟩) <|
      bind_step (guard (beq_iff_eq.mpr ((congrArg Market.status pre).symm.trans active))) <| bind_step hclk <|
      bind_step ((Market.get_lastOracleSlot_ok_iff ..).mpr ⟨congrArg Market.lastOracleSlot clkRead.symm, rfl⟩) <|
      bind_step ((Market.get_maxStaleness_ok_iff ..).mpr ⟨congrArg Market.maxStaleness clkRead.symm, rfl⟩)
      (bind_step (guard (decide_eq_true (ite_eq_left le ▸ age))) rfl)
  obtain ⟨rdPost, wPost⟩ := Market.read_after_set_status _ STATUS_WINDDOWN clk _ span rfl
  have wrU8 := struct_frame span (by decide) wPost fun _ =>
    in_dirtyData_base (dirty := [0]) (i := (0 : Fin 1)) (by decide) rfl (Nat.le_trans ms (Nat.le_add_right ..))
  obtain ⟨a', found, newOwner, newSize, _, read⟩ := Market.readBytes_commitTx b rfl
    ((hframe.weaken (fun _ h => h.elim)).trans_same wrU8) (rfl : b.nonDup 0 = true) ha (Nat.le_of_eq hs.symm) wr
  exact ⟨_, (route_serialized bounds (by decide)).trans hRun, ⟨a', found, newOwner.trans ho, newSize.trans hs,
    read.trans (rdPost.trans (congrArg (fun M => { M with status := STATUS_WINDDOWN }) clkRead))⟩,
    fun key hne => commitTx_not_writable_eq _ _ _ _ (by simp [windDownMetas, metaIsWritable, hne.symm])⟩
def resolveMetas (dexKey mktKey : Pubkey) : List TxAccMeta := [⟨dexKey, true⟩, ⟨mktKey, true⟩]
def resolveIx : ByteArray := ⟨#[IxOp.resolveMarket]⟩
/-- An empty wind-down market with outstanding positive PnL can resolve in one
transaction. Positive PnL leaves the dust sweep inactive during resolution. -/
theorem op16_resolveMarket_constructive (c : Chain) (pid dexKey mktKey : Pubkey) (d m : ChainAcct)
    (distinct : dexKey ≠ mktKey) (hd : c.accts dexKey = some d) (hm : c.accts mktKey = some m) (do' : d.owner = pid)
    (mo : m.owner = pid) (ds : d.data.size = Dex.size.toNat) (ms : m.data.size = Market.size.toNat)
    (dm : (Dex.readBytes d.data).magic = MAGIC_DEX) (mm : (Market.readBytes m.data).magic = MAGIC_MARKET)
    (linked : (Market.readBytes m.data).dex = dexKey) (wind : (Market.readBytes m.data).status = STATUS_WINDDOWN)
    (ol : (Market.readBytes m.data).oiLong = 0) (os : (Market.readBytes m.data).oiShort = 0)
    (rl : (Market.readBytes m.data).rawBasisLong = 0) (rs : (Market.readBytes m.data).rawBasisShort = 0)
    (flat : (Market.readBytes m.data).activeLegs = 0) (pnl : (Market.readBytes m.data).totalPosPnl ≠ 0)
    (bounds : AgaveTxBounds c (resolveMetas dexKey mktKey) [] resolveIx) :
    ∃ t, Core.dispatch ACC_MEM_LO (serializeTx c (resolveMetas dexKey mktKey) [] resolveIx pid) = .ok () t ∧
      let post := commitTx c (resolveMetas dexKey mktKey) [] t
      ∃ d' m', post.accts dexKey = some d' ∧ post.accts mktKey = some m' ∧ d'.owner = pid ∧ m'.owner = pid ∧
        d'.data.size = d.data.size ∧ m'.data.size = m.data.size ∧ Dex.readBytes d'.data = Dex.readBytes d.data ∧
        Market.readBytes m'.data = { Market.readBytes m.data with
          status := STATUS_RESOLVED
          resolvedNum := min (Market.readBytes m.data).realizedPool (Market.readBytes m.data).totalPosPnl
          resolvedDen := (Market.readBytes m.data).totalPosPnl, insFronted := 0 } := by
  let b : TxSlotBundle c (resolveMetas dexKey mktKey) [] resolveIx pid 2 :=
    AgaveConstructiveStep.ofBounds bounds (by simp [resolveMetas, distinct])
  have wk (i : Fin 2) : metaIsWritable (resolveMetas dexKey mktKey) (b.key i) = true :=
    ChainLiveness.metaIsWritable_of_getElem (resolveMetas dexKey mktKey) i.isLt (match i with | ⟨0, _⟩ | ⟨1, _⟩ => rfl)
  obtain ⟨ownD, dspan, dsLe⟩ := slot_prep b 0 rfl hd do' ds (by decide) dm
  obtain ⟨ownM, mspan, msLe⟩ := slot_prep b 1 rfl hm mo ms (by decide) mm
  have preD : Dex.readBytes d.data = Dex.read b.sPre (b.dataPtr 0) := by
    simpa only [slot_acct b (i := 0) hd, Fin.val_zero] using Dex.readBytes_eq_read_pre b (rfl : b.nonDup 0 = true) dsLe
  have preM : Market.readBytes m.data = Market.read b.sPre (b.dataPtr 1) := by
    simpa only [slot_acct b (i := 1) hm, Fin.val_one] using
      Market.readBytes_eq_read_pre b (rfl : b.nonDup 1 = true) msLe
  let M := Market.readBytes m.data
  let num := if M.realizedPool < M.totalPosPnl then M.realizedPool else M.totalPosPnl
  let s1 := b.sPre.writeU64 (b.dataPtr 1 + Market.resolvedNumOff) num
  let s2 := s1.writeU64 (b.dataPtr 1 + Market.resolvedDenOff) M.totalPosPnl
  let s3 := s2.writeU8 (b.dataPtr 1 + Market.statusOff) STATUS_RESOLVED
  let s4 := s3.writeU64 (b.dataPtr 1 + Market.insFrontedOff) 0
  obtain ⟨rd1, w1⟩ := Market.read_after_set_resolvedNum (b.dataPtr 1) num b.sPre s1 mspan rfl
  obtain ⟨rd2, w2⟩ := Market.read_after_set_resolvedDen (b.dataPtr 1) M.totalPosPnl s1 s2 mspan rfl
  obtain ⟨rd3, w3⟩ := Market.read_after_set_status (b.dataPtr 1) STATUS_RESOLVED s2 s3 mspan rfl
  obtain ⟨rd4, w4⟩ := Market.read_after_set_insFronted (b.dataPtr 1) 0 s3 s4 mspan rfl
  have rM4 : Market.read s4 (b.dataPtr 1) =
      { M with status := STATUS_RESOLVED, resolvedNum := num, resolvedDen := M.totalPosPnl, insFronted := 0 } := by
    rw [rd4, rd3, rd2, rd1, ← preM]
  have pnl4 : s4.readU64 (b.dataPtr 1 + Market.totalPosPnlOff) ≠ 0 :=
    fun h => pnl ((congrArg Market.totalPosPnl rM4).symm.trans h)
  have mkF {sa sb : SvmState} {off wd : UInt64} (fit : off.toNat + wd.toNat ≤ Market.size.toNat)
      (hw : StructMemWrites (b.dataPtr 1) [⟨off, wd⟩] sa sb) : MemStackOr sa sb (dirtyData b [(1 : Fin 2)]) :=
    struct_frame mspan fit hw fun _ =>
      in_dirtyData_base (i := (1 : Fin 2)) (by simp) rfl (Nat.le_trans msLe (Nat.le_add_right ..))
  have dirtyF := ((mkF (by decide) w1).trans_same (mkF (by decide) w2)).trans_same
    ((mkF (by decide) w3).trans_same (mkF (by decide) w4))
  have hRun : Core.SimpleOps.handleResolveMarket ACC_MEM_LO b.sPre = .ok () s4 := by
    unfold Core.SimpleOps.handleResolveMarket Core.Kernels.sweepResolvedDust
    refine bind_step (bind_step (fwd_unpack2 b _ (by decide) (fun _ _ => rfl)).run <|
      bind_step (writable b (i := 0) rfl (wk 0)) (bind_step (writable b (i := 1) rfl (wk 1)) rfl)) <|
      bind_step ownD <| bind_step ownM <| bind_step ((Market.require_dex_ok_iff ..).mpr
        ⟨(congrArg Market.dex preM).symm.trans (linked.trans (b.lift_read_keyPtr (i := 0) rfl).symm), rfl⟩) <|
      bind_step ((Market.get_status_ok_iff ..).mpr ⟨rfl, rfl⟩) <|
      bind_step (guard (beq_iff_eq.mpr ((congrArg Market.status preM).symm.trans wind))) <|
      bind_step ((Market.get_oiLong_ok_iff ..).mpr ⟨ol.symm.trans (congrArg Market.oiLong preM), rfl⟩) <|
      bind_step ((Market.get_oiShort_ok_iff ..).mpr ⟨os.symm.trans (congrArg Market.oiShort preM), rfl⟩) <|
      bind_step ((Market.get_rawBasisLong_ok_iff ..).mpr ⟨rl.symm.trans (congrArg Market.rawBasisLong preM), rfl⟩) <|
      bind_step ((Market.get_rawBasisShort_ok_iff ..).mpr ⟨rs.symm.trans (congrArg Market.rawBasisShort preM), rfl⟩) <|
      bind_step ((Market.get_activeLegs_ok_iff ..).mpr ⟨flat.symm.trans (congrArg Market.activeLegs preM), rfl⟩) <|
      bind_step (guard rfl) <|
      bind_step ((Market.get_realizedPool_ok_iff ..).mpr ⟨congrArg Market.realizedPool preM, rfl⟩) <|
      bind_step ((Market.get_totalPosPnl_ok_iff ..).mpr ⟨congrArg Market.totalPosPnl preM, rfl⟩) <|
      bind_step rfl <| bind_step rfl <| bind_step rfl <| bind_step rfl <|
      bind_step ((Market.get_totalPosPnl_ok_iff ..).mpr ⟨rfl, rfl⟩)
        (ite_eq_right (fun h => pnl4 (beq_iff_eq.mp h)) ▸ rfl)
  obtain ⟨d', hd', dOwn, dSz, _, dRead⟩ :=
    Dex.readBytes_commitTx b rfl dirtyF (rfl : b.nonDup 0 = true) hd (Nat.le_of_eq ds.symm) (wk 0)
  obtain ⟨m', hm', mOwn, mSz, _, mRead⟩ :=
    Market.readBytes_commitTx b rfl dirtyF (rfl : b.nonDup 1 = true) hm (Nat.le_of_eq ms.symm) (wk 1)
  have dUnch := Dex.read_eq_of_memStackOr dspan dirtyF (Avoids.clean_slot
    (slot_data_span (i := (0 : Fin 2)) rfl (Nat.le_trans dsLe (Nat.le_add_right ..))) rfl (by decide))
  have numMin : num = min M.realizedPool M.totalPosPnl := by
    rw [UInt64.min_def]
    by_cases hlt : M.realizedPool < M.totalPosPnl
    · simp [num, hlt, UInt64.le_of_lt hlt]
    · rcases Nat.lt_or_eq_of_le (UInt64.not_lt.mp hlt) with hgt | heq
      · simp [num, hlt, UInt64.not_le.mpr hgt]
      · simp [num, UInt64.toNat_inj.mp heq]
  exact ⟨s4, (route_serialized bounds (by decide)).trans hRun, d', m', hd', hm', dOwn.trans do', mOwn.trans mo,
    slot_acct b (i := 0) hd ▸ dSz, slot_acct b (i := 1) hm ▸ mSz,
    dRead.trans (dUnch.trans preD.symm), mRead.trans (rM4 ▸ numMin ▸ rfl)⟩
theorem ceil_sat_run {a b d : UInt64} {s : SvmState} (den : d ≠ 0) (room : MathSpecs.StackRoom s 8) :
    ∃ q t, Core.Kernels.mulDiv64CeilSat a b d s = .ok q t ∧
      q.toNat = min (2 ^ 64 - 1) ((a.toNat * b.toNat + d.toNat - 1) / d.toNat) ∧ MemStackOr s t (fun _ => False) := by
  have execution : ∃ q t, Core.Kernels.mulDiv64CeilSat a b d s = .ok q t := by
    unfold Core.Kernels.mulDiv64CeilSat
    by_cases h : d ≤ Core.Kernels.mulHi64 a b
    · exact ⟨0xFFFFFFFFFFFFFFFF, s, ite_eq_left h ▸ rfl⟩
    · rw [ite_eq_right h]
      obtain ⟨q, t, run, _⟩ := MathSpecs.mulDiv64_succeeds_full a b d s den (Core.Kernels.Specs.mulHi_lt
        (UInt64.lt_iff_toNat_lt.mpr (Nat.lt_of_not_ge fun le => h (UInt64.le_iff_toNat_le.mpr le)))) room
      have tail : ∃ out, (if (q == 0xFFFFFFFFFFFFFFFF) = true then pure (0xFFFFFFFFFFFFFFFF : UInt64)
          else if (a ||| b) ≤ 0xFFFFFFFF then if ((a * b) % d == 0) = true then pure q else pure (q + 1)
          else if (q * d == a * b) = true then pure q else pure (q + 1) : SolanaM UInt64) t = .ok out t := by
        repeat (first | exact ⟨_, rfl⟩ | split)
      exact tail.imp fun out hOut => ⟨t, bind_step run hOut⟩
  obtain ⟨q, t, run⟩ := execution
  obtain ⟨v, st⟩ := Core.Kernels.Specs.mulDiv64CeilSat_spec
    (Nat.pos_of_ne_zero fun h => den (UInt64.toNat_inj.mp h)) room run
  exact ⟨q, t, run, v, st.2.1⟩
theorem find_leg {s : SvmState} {base mid target start : UInt64} (targetLt : target.toNat < 8)
    (startLe : start.toNat ≤ target.toNat) (matchTarget : Core.Kernels.Specs.LegMatch s base mid target)
    (skip : ∀ j : UInt64, start.toNat ≤ j.toNat → j.toNat < target.toNat →
      ¬ Core.Kernels.Specs.LegMatch s base mid j) : Core.Kernels.findLegLoop base mid start s = .ok target s := by
  induction start using Core.Kernels.findLegLoop.induct base with
  | case1 x h => exact absurd (show (8 : Nat) ≤ x.toNat from UInt64.le_iff_toNat_le.mp h) (by omega)
  | case2 x h ih =>
    rw [Core.Kernels.findLegLoop, dite_eq_right h]
    refine bind_step ((Leg.get_active_ok_iff ..).mpr ⟨rfl, rfl⟩) ?_
    by_cases hx : x = target
    · subst hx
      rw [ite_eq_left (bne_iff_ne.mpr matchTarget.1)]
      exact bind_step ((Leg.get_marketId_ok_iff ..).mpr ⟨rfl, rfl⟩) (ite_eq_left (beq_iff_eq.mpr matchTarget.2) ▸ rfl)
    have lt : x.toNat < target.toNat := Nat.lt_of_le_of_ne startLe fun e => hx (UInt64.toNat_inj.mp e)
    have add : (x + 1).toNat = x.toNat + 1 := u64_add_toNat_noWrap (show x.toNat + 1 < 2 ^ 64 by omega)
    have next := ih (by omega) fun j lo hi => skip j (by omega) hi
    split
    · refine bind_step ((Leg.get_marketId_ok_iff ..).mpr ⟨rfl, rfl⟩) ?_
      rw [ite_eq_right fun e => skip x (Nat.le_refl _) lt ⟨bne_iff_ne.mp ‹_›, beq_iff_eq.mp e⟩]
      exact next
    · exact next
theorem find_leg_from_slots {s : SvmState} {p mid idx : UInt64} {data : ByteArray} (idxLt : idx.toNat < 8)
    (read : ∀ j : UInt64, j.toNat < 8 → portfolioLayout.readSlot s p j = portfolioLayout.readSlotBytes data j.toNat)
    (first : ∀ j < idx.toNat, let l := portfolioLayout.readSlotBytes data j
      l.active = 0 ∨ l.marketId ≠ mid)
    (target : let l := portfolioLayout.readSlotBytes data idx.toNat
      l.active ≠ 0 ∧ l.marketId = mid) : Core.Kernels.findLegLoop p mid 0 s = .ok idx s :=
  find_leg idxLt (Nat.zero_le _)
    (by change (portfolioLayout.readSlot s p idx).active ≠ 0 ∧ (portfolioLayout.readSlot s p idx).marketId = mid
        rwa [read idx idxLt])
    fun j _ hj hit => (first j.toNat hj).elim (fun e => hit.1 ((congrArg Leg.active (read j (by omega))).trans e))
      fun o => o ((congrArg Leg.marketId (read j (by omega))).symm.trans hit.2)
theorem leg_read_of_frame {s t : SvmState} {f idx : Ptr} (span : SpanValid f portfolioLayout.totalSize)
    (hi : idx.toNat < 8) (frame : MemStackOr s t (fun _ => False)) :
    portfolioLayout.readSlot t f idx = portfolioLayout.readSlot s f idx :=
  Leg.read_eq_of_memStackOr (portfolioLayout.slot_spanValid (portfolioLayout.frame_of_spanValid span) hi)
    frame (by simp)
def probeMetas (dexKey mktKey pflKey : Pubkey) : List TxAccMeta := [⟨dexKey, true⟩, ⟨mktKey, true⟩, ⟨pflKey, true⟩]
def probeIx : ByteArray := ⟨#[IxOp.refreshLeg, 2]⟩
theorem dexMarketPortfolio_unpack {c : Chain} {metas : List TxAccMeta} {ix : ByteArray} {pid : Pubkey}
    (b : TxSlotBundle c metas [] ix pid 3) (ndD : b.nonDup 0 = true) (ndM : b.nonDup 1 = true)
    (ndF : b.nonDup 2 = true) : Core.TradeAndLiqOps.DexMarketPortfolioAccs.unpack ACC_MEM_LO b.sPre =
      .ok (b.slotPtr 0, b.slotPtr 1, b.slotPtr 2,
        (⟨afterAccsPtr ACC_MEM_LO b.specs + 8, UInt64.ofNat ix.size⟩ : LeanSVM.ByteSlice), b.progIdPtr) b.sPre :=
  bind_step (fwd_unpack3 b _ (by decide) fun j _ => match j with
    | ⟨0, _⟩ => ndD | ⟨1, _⟩ => ndM | ⟨2, _⟩ => ndF | ⟨k + 3, hj⟩ => absurd hj (by omega)).run rfl
private theorem zero_words_total (base off nWords : UInt64) (s : SvmState) :
    ∃ s', Core.Kernels.zeroWordsLoop base off nWords s = .ok () s' := by
  induction off, nWords using Core.Kernels.zeroWordsLoop.induct generalizing s with
  | case1 off n h =>
    refine ⟨s, ?_⟩
    rw [Core.Kernels.zeroWordsLoop, dite_eq_left h]
    rfl
  | case2 off n h ih =>
    obtain ⟨t, ht⟩ := ih (s.writeU64 (base + off) 0)
    refine ⟨t, ?_⟩
    rw [Core.Kernels.zeroWordsLoop, dite_eq_right h]
    exact bind_step rfl ht
theorem op17_freeLeg_total (p i : UInt64) (s : SvmState) : ∃ s', Core.Kernels.freeLegIfEmpty p i s = .ok () s' := by
  by_cases hA : (s.readU8 (Core.Kernels.legPtrAt p i + Leg.activeOff) != 0) = true
  all_goals by_cases hE : (s.readU8 (Core.Kernels.legPtrAt p i + Leg.sideOff) == SIDE_FLAT &&
      s.readU64 (Core.Kernels.legPtrAt p i + Leg.rawBasisOff) == 0 &&
      s.readU64 (Core.Kernels.legPtrAt p i + Leg.posPnlOff) == 0 &&
      s.readU64 (Core.Kernels.legPtrAt p i + Leg.lockedMmOff) == 0) = true
  all_goals
    obtain ⟨_, t, run, -⟩ : ExecOk (Core.Kernels.freeLegIfEmpty p i) s (fun _ _ => True) := by
      svm_fwd using [zero_words_total]
    exact ⟨t, run⟩
theorem op17_sub_ok {ptr off delta err : UInt64} {s : SvmState} (h : delta.toNat ≤ (s.readU64 (ptr + off)).toNat) :
    ∃ r s', subU64At ptr off delta err s = .ok r s' :=
  ⟨_, _, (subU64At_ok_iff ..).mpr ⟨h, rfl, UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr h), rfl⟩⟩
theorem op17_add_ok {ptr off delta err : UInt64} {s : SvmState}
    (h : (s.readU64 (ptr + off)).toNat + delta.toNat < 2 ^ 64) : ∃ r s', addU64AtErr ptr off delta err s = .ok r s' :=
  ⟨_, _, (addU64AtErr_ok_iff ..).mpr ⟨h, rfl, (UInt64.toNat_add _ _).trans (Nat.mod_eq_of_lt h), rfl⟩⟩
open Core.Kernels.Specs in
def Op17Wall (d m p lp : Ptr) (x : Ptr) : Prop :=
  inSpan d Dex.size x ∨ inSpan m Market.size x ∨ inSpan p PortfolioHeader.size x ∨ inSpan lp Leg.size x
open Core.Kernels.Specs in
theorem op17_wall_of_ctx {d m p lp : Ptr} (f : Frame d m p lp) {s0 s : SvmState}
    {D : Dex} {M : Market} {H : PortfolioHeader} {L : Leg} (c : Ctx s0 s d m p lp D M H L) :
    MemStackOr s0 s (Op17Wall d m p lp) :=
  c.w.weaken fun _ h => h.imp (inFieldSpans_inSpan f.vd (by decide)) <| Or.imp (inFieldSpans_inSpan f.vm (by decide)) <|
    Or.imp (inFieldSpans_inSpan f.vp (by decide)) (inFieldSpans_inSpan f.vl (by decide))
open Core.Kernels.Specs in
theorem op17_other_leg {d m p : Ptr} {i j : UInt64} {s t : SvmState} (pf : PFrame d m p) (hi : i.toNat < 8)
    (hj : j.toNat < 8) (hne : j ≠ i) (wall : MemStackOr s t (Op17Wall d m p (Core.Kernels.legPtrAt p i))) :
    Leg.read t (Core.Kernels.legPtrAt p j) = Leg.read s (Core.Kernels.legPtrAt p j) :=
  Leg.read_eq_of_memStackOr (pf.leg hj).vl wall fun _ hx hW =>
    hW.elim (not_inSpan_of_spansDisjoint (pf.leg hj).dl hx) fun h => h.elim (not_inSpan_of_spansDisjoint
      (pf.leg hj).ml hx) fun h => h.elim (not_inSpan_of_spansDisjoint (pf.leg hj).pl hx)
        (not_inSpan_of_spansDisjoint (Core.Kernels.Specs.legs_disj pf hi hj (Ne.symm hne)) hx)
def op17Metas (dexKey mktKey pflKey : Pubkey) : List TxAccMeta := [⟨dexKey, true⟩, ⟨mktKey, true⟩, ⟨pflKey, true⟩]
def op17Ix : ByteArray := ⟨#[IxOp.claimResolved]⟩
theorem op17_wall_slots {c : Chain} {metas : List TxAccMeta} {ix : ByteArray} {pid : Pubkey}
    (b : TxSlotBundle c metas [] ix pid 3) (ndD : b.nonDup 0 = true) (ndM : b.nonDup 1 = true)
    (ndF : b.nonDup 2 = true) (ds : Dex.size.toNat ≤ (b.acct 0).data.size)
    (ms : Market.size.toNat ≤ (b.acct 1).data.size) (fs : portfolioLayout.totalSize.toNat ≤ (b.acct 2).data.size)
    {idx : UInt64} (idxLt : idx.toNat < 8) (fspan : SpanValid (b.dataPtr 2) portfolioLayout.totalSize)
    {x : UInt64} (hx : Op17Wall (b.dataPtr 0) (b.dataPtr 1) (b.dataPtr 2)
      (Core.Kernels.legPtrAt (b.dataPtr 2) idx) x) : b.inDirtyDataSlots [0, 1, 2] x := by
  change dirtyData b [0, 1, 2] x
  rcases hx with h | h | h | h
  · exact in_dirtyData_base (i := 0) (by decide) ndD (Nat.le_trans ds (Nat.le_add_right ..)) h
  · exact in_dirtyData_base (i := 1) (by decide) ndM (Nat.le_trans ms (Nat.le_add_right ..)) h
  · exact in_dirtyData_base (i := 2) (by decide) ndF
      (Nat.le_trans (by decide) (Nat.le_trans fs (Nat.le_add_right ..))) h
  · exact in_dirtyData_base (i := 2) (by decide) ndF (Nat.le_trans fs (Nat.le_add_right ..)) (leg_in_pfl fspan idxLt h)
section
variable {c : Chain} {pid dexKey mktKey pflKey : Pubkey} {d m f : ChainAcct} {ix : ByteArray}
/-- Shared 3-account bundle & prefix/commit helpers for Op 10, Op 13, and Op 17. -/
private structure DmpSetup (c : Chain) (pid dexKey mktKey pflKey : Pubkey) (d m f : ChainAcct) (ix : ByteArray) where
  b : TxSlotBundle c [⟨dexKey, true⟩, ⟨mktKey, true⟩, ⟨pflKey, true⟩] [] ix pid 3
  nd : ∀ i : Fin 3, b.nonDup i = true
  wi : ∀ i : Fin 3, metaIsWritable [⟨dexKey, true⟩, ⟨mktKey, true⟩, ⟨pflKey, true⟩] (b.key i) = true
  getD : c.accts (b.key 0) = some d
  getM : c.accts (b.key 1) = some m
  getF : c.accts (b.key 2) = some f
  owner : d.owner = pid ∧ m.owner = pid ∧ f.owner = pid
  size : d.data.size = Dex.size.toNat ∧ m.data.size = Market.size.toNat ∧ f.data.size = portfolioLayout.totalSize.toNat
  fspan : SpanValid (b.dataPtr 2) portfolioLayout.totalSize
  hdrSpan : SpanValid (b.dataPtr 2) PortfolioHeader.size
  pf : Core.Kernels.Specs.PFrame (b.dataPtr 0) (b.dataPtr 1) (b.dataPtr 2)
  preD : Dex.readBytes d.data = Dex.read b.sPre (b.dataPtr 0)
  preM : Market.readBytes m.data = Market.read b.sPre (b.dataPtr 1)
  preF : PortfolioHeader.readBytes f.data = PortfolioHeader.read b.sPre (b.dataPtr 2)
  leg0 : ∀ j : UInt64, j.toNat < 8 →
    portfolioLayout.readSlot b.sPre (b.dataPtr 2) j = portfolioLayout.readSlotBytes f.data j.toNat
  pfx : ∀ {β : Type} (cont : Unit → SolanaM β) {r : β} {t : SvmState}, cont () b.sPre = .ok r t →
    ((do AccountView.requireWritable (b.slotPtr 0)
         AccountView.requireWritable (b.slotPtr 1)
         AccountView.requireWritable (b.slotPtr 2)
         checkOwnedMagic (b.slotPtr 0) b.progIdPtr Dex.size MAGIC_DEX PErr.invalidMagic
         checkOwnedMagic (b.slotPtr 1) b.progIdPtr Market.size MAGIC_MARKET PErr.invalidMagic
         checkOwnedMagic (b.slotPtr 2) b.progIdPtr PflOff.size MAGIC_PORTFOLIO PErr.invalidMagic) >>= fun _ =>
      Market.require_dex (b.dataPtr 1) (AccountView.keyPtr (b.slotPtr 0)) PErr.dexMismatch >>= fun _ =>
      PortfolioHeader.require_dex (b.dataPtr 2) (AccountView.keyPtr (b.slotPtr 0)) PErr.dexMismatch >>= cont)
      b.sPre = .ok r t
private def dmpSetup_of (bounds : AgaveTxBounds c [⟨dexKey, true⟩, ⟨mktKey, true⟩, ⟨pflKey, true⟩] [] ix)
    (distinct : [dexKey, mktKey, pflKey].Nodup) (hd : c.accts dexKey = some d) (hm : c.accts mktKey = some m)
    (hf : c.accts pflKey = some f) (owner : d.owner = pid ∧ m.owner = pid ∧ f.owner = pid)
    (size : d.data.size = Dex.size.toNat ∧ m.data.size = Market.size.toNat ∧
      f.data.size = portfolioLayout.totalSize.toNat)
    (magic : (Dex.readBytes d.data).magic = MAGIC_DEX ∧ (Market.readBytes m.data).magic = MAGIC_MARKET ∧
      (PortfolioHeader.readBytes f.data).magic = MAGIC_PORTFOLIO)
    (linked : (Market.readBytes m.data).dex = dexKey ∧ (PortfolioHeader.readBytes f.data).dex = dexKey) :
    DmpSetup c pid dexKey mktKey pflKey d m f ix := by
  let b : TxSlotBundle c [⟨dexKey, true⟩, ⟨mktKey, true⟩, ⟨pflKey, true⟩] [] ix pid 3 :=
    AgaveConstructiveStep.ofBounds bounds (by simpa only [List.map_cons, List.map_nil] using distinct)
  obtain ⟨ownD, dspan, ds⟩ := slot_prep b 0 rfl hd owner.1 size.1 (by decide) magic.1
  obtain ⟨ownM, mspan, ms⟩ := slot_prep b 1 rfl hm owner.2.1 size.2.1 (by decide) magic.2.1
  obtain ⟨ownF, fspan, fs⟩ := slot_prep b 2 rfl hf owner.2.2 size.2.2 (by decide) magic.2.2 (sz := PflOff.size)
  have preD : Dex.readBytes d.data = Dex.read b.sPre (b.dataPtr 0) :=
    by simpa only [slot_acct b (i := 0) hd, Fin.val_zero] using Dex.readBytes_eq_read_pre b (rfl : b.nonDup 0 = true) ds
  have preM : Market.readBytes m.data = Market.read b.sPre (b.dataPtr 1) := by
    simpa only [slot_acct b (i := 1) hm, Fin.val_one] using Market.readBytes_eq_read_pre b (rfl : b.nonDup 1 = true) ms
  have hL := portfolioLayout.readBytes_pre b (i := (2 : Fin 3)) rfl fs
  have preF : PortfolioHeader.readBytes f.data = PortfolioHeader.read b.sPre (b.dataPtr 2) := by
    have h1 : PortfolioHeader.readBytes (b.acct (2 : Fin 3)).data =
      PortfolioHeader.read b.sPre (b.dataPtr (2 : Fin 3).val) := hL.1
    simpa only [slot_acct b (i := 2) hf, Fin.val_two] using h1
  have dkey := b.lift_read_keyPtr (i := 0) rfl
  have wi (i : Fin 3) : metaIsWritable [⟨dexKey, true⟩, ⟨mktKey, true⟩, ⟨pflKey, true⟩] (b.key i) = true :=
    ChainLiveness.metaIsWritable_of_getElem _ i.isLt (by match i with | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ => rfl)
  exact {
    b, nd := fun _ => rfl, wi, getD := hd, getM := hm, getF := hf, owner, size, fspan,
    hdrSpan := (portfolioLayout.frame_of_spanValid fspan).hdr_spanValid,
    pf := ⟨dspan, mspan, fspan, b.lift_disj_data (i := 0) (j := 1) (by decide) rfl rfl ds ms,
      b.lift_disj_data (i := 0) (j := 2) (by decide) rfl rfl ds fs,
      b.lift_disj_data (i := 1) (j := 2) (by decide) rfl rfl ms fs⟩,
    preD, preM, preF,
    leg0 := fun j hj => by
      simpa only [slot_acct b (i := 2) hf, Fin.val_two, UInt64.ofNat_toNat] using (hL.2.1 j.toNat hj).symm,
    pfx := @fun _ cont _ _ hk => bind_step (bind_step (writable b (i := ⟨0, by decide⟩) rfl (wi 0)) <|
      bind_step (writable b (i := ⟨1, by decide⟩) rfl (wi 1)) <| bind_step (writable b (i := ⟨2, by decide⟩) rfl (wi 2))
      <| bind_step ownD (bind_step ownM ownF)) <| bind_step ((Market.require_dex_ok_iff ..).mpr
      ⟨(congrArg Market.dex preM).symm.trans (linked.1.trans dkey.symm), rfl⟩) <|
      bind_step ((PortfolioHeader.require_dex_ok_iff ..).mpr
        ⟨(congrArg PortfolioHeader.dex preF).symm.trans (linked.2.trans dkey.symm), rfl⟩) hk }
private theorem dmp_findLeg (S : DmpSetup c pid dexKey mktKey pflKey d m f ix)
    {s : SvmState} (frame : MemStackOr S.b.sPre s (fun _ => False)) {idx : UInt64} (idxLt : idx.toNat < 8)
    (first : ∀ j < idx.toNat, let l := portfolioLayout.readSlotBytes f.data j
      l.active = 0 ∨ l.marketId ≠ (Market.readBytes m.data).marketId)
    (target : let l := portfolioLayout.readSlotBytes f.data idx.toNat
      l.active ≠ 0 ∧ l.marketId = (Market.readBytes m.data).marketId ∧ l.market = mktKey)
    {β : Type} (cont : UInt64 → SolanaM β) {r : β} {t : SvmState} (hCont : cont idx s = .ok r t) :
    (do let mid ← Market.get_marketId (S.b.dataPtr 1)
        let slotIdx ← Core.Kernels.findLegLoop (S.b.dataPtr 2) mid 0
        SolanaM.require (slotIdx < MAX_LEGS) PErr.legNotFound
        Leg.require_market (Core.Kernels.legPtrAt (S.b.dataPtr 2) slotIdx)
          (AccountView.keyPtr (S.b.slotPtr 1)) PErr.marketMismatch
        cont slotIdx) s = .ok r t := by
  have marketS := (Market.read_eq_of_memStackOr S.pf.vm frame (by simp)).trans S.preM.symm
  have legS (j : UInt64) (hj : j.toNat < 8) := (leg_read_of_frame S.fspan hj frame).trans (S.leg0 j hj)
  have mkeyS : readPubkey s (AccountView.keyPtr (S.b.slotPtr 1)) = mktKey := by
    have eq := frame.readPubkey_outside (S.b.keyPtr_spanValid (i := 1) (S.nd 1)) (off := 0) (by decide) (by simp)
    rw [u64_add_0] at eq
    exact eq.trans (S.b.lift_read_keyPtr (i := 1) (S.nd 1))
  exact bind_step ((Market.get_marketId_ok_iff ..).mpr ⟨congrArg Market.marketId marketS.symm, rfl⟩) <|
    bind_step (find_leg_from_slots idxLt legS first ⟨target.1, target.2.1⟩) <|
    bind_step (guard (decide_eq_true (UInt64.lt_iff_toNat_lt.mpr idxLt))) <|
    bind_step ((Leg.require_market_ok_iff ..).mpr
      ⟨(congrArg Leg.market (legS idx idxLt)).trans (target.2.2.trans mkeyS.symm), rfl⟩) hCont
private theorem dmp_commit_wall (S : DmpSetup c pid dexKey mktKey pflKey d m f ix)
    {idx : UInt64} (idxLt : idx.toNat < 8) {s0 t : SvmState} (stk : MemStackOr S.b.sPre s0 (fun _ => False))
    (wall : MemStackOr s0 t (Op17Wall (S.b.dataPtr 0) (S.b.dataPtr 1) (S.b.dataPtr 2)
      (Core.Kernels.legPtrAt (S.b.dataPtr 2) idx))) :
    let post := commitTx c [⟨dexKey, true⟩, ⟨mktKey, true⟩, ⟨pflKey, true⟩] [] t
    (∃ d' m' f', post.accts dexKey = some d' ∧ post.accts mktKey = some m' ∧ post.accts pflKey = some f' ∧
      d'.owner = pid ∧ m'.owner = pid ∧ f'.owner = pid ∧
      d'.data.size = d.data.size ∧ m'.data.size = m.data.size ∧ f'.data.size = f.data.size ∧
      Dex.readBytes d'.data = Dex.read t (S.b.dataPtr 0) ∧ Market.readBytes m'.data = Market.read t (S.b.dataPtr 1) ∧
      PortfolioHeader.readBytes f'.data = PortfolioHeader.read t (S.b.dataPtr 2) ∧
      ∀ j, j < 8 → portfolioLayout.readSlotBytes f'.data j =
        Leg.read t (Core.Kernels.legPtrAt (S.b.dataPtr 2) (UInt64.ofNat j))) ∧
    ∀ key, key ≠ dexKey → key ≠ mktKey → key ≠ pflKey → post.accts key = c.accts key := by
  have written : MemStackOr S.b.sPre t (S.b.inDirtyDataSlots [0, 1, 2]) := WireAuto.MemStackOr.stack_then stk
    (wall.weaken fun _ => op17_wall_slots S.b (S.nd 0) (S.nd 1) (S.nd 2)
      (Nat.le_of_eq (by rw [slot_acct S.b S.getD, S.size.1]))
      (Nat.le_of_eq (by rw [slot_acct S.b S.getM, S.size.2.1]))
      (Nat.le_of_eq (by rw [slot_acct S.b S.getF, S.size.2.2])) idxLt S.fspan)
  obtain ⟨d', hd', dOwn, dSz, _, dRead⟩ :=
    Dex.readBytes_commitTx S.b rfl written (S.nd 0) S.getD (Nat.le_of_eq S.size.1.symm) (S.wi 0)
  obtain ⟨m', hm', mOwn, mSz, _, mRead⟩ :=
    Market.readBytes_commitTx S.b rfl written (S.nd 1) S.getM (Nat.le_of_eq S.size.2.1.symm) (S.wi 1)
  obtain ⟨f', hf', fOwn, fSz, _, fHdr, fSlots, _⟩ :=
    portfolioLayout.readBytes_commitTx S.b rfl written (S.nd 2) S.getF (Nat.le_of_eq S.size.2.2.symm) (S.wi 2)
  exact ⟨⟨d', m', f', hd', hm', hf', dOwn.trans S.owner.1, mOwn.trans S.owner.2.1, fOwn.trans S.owner.2.2,
    dSz, mSz, fSz, dRead, mRead, fHdr, fSlots⟩, fun key h1 h2 h3 =>
      commitTx_not_writable_eq _ _ _ _ (by simp [metaIsWritable, h1.symm, h2.symm, h3.symm])⟩
end
/-- A loss greater than PnL, free capital and isolated margin stamps an open
leg's bankruptcy mark and refresh slot. The checked sums fit by the loss bound. -/
theorem op10_probeBankrupt_constructive (c : Chain) (pid dexKey mktKey pflKey : Pubkey) (d m f : ChainAcct)
    (bounds : AgaveTxBounds c (probeMetas dexKey mktKey pflKey) [] probeIx)
    (distinct : [dexKey, mktKey, pflKey].Nodup) (hd : c.accts dexKey = some d) (hm : c.accts mktKey = some m)
    (hf : c.accts pflKey = some f) (owner : d.owner = pid ∧ m.owner = pid ∧ f.owner = pid)
    (size : d.data.size = Dex.size.toNat ∧ m.data.size = Market.size.toNat ∧
      f.data.size = portfolioLayout.totalSize.toNat)
    (magic : (Dex.readBytes d.data).magic = MAGIC_DEX ∧ (Market.readBytes m.data).magic = MAGIC_MARKET ∧
      (PortfolioHeader.readBytes f.data).magic = MAGIC_PORTFOLIO)
    (linked : (Market.readBytes m.data).dex = dexKey ∧ (PortfolioHeader.readBytes f.data).dex = dexKey)
    (live : (Market.readBytes m.data).status = STATUS_ACTIVE ∨ (Market.readBytes m.data).status = STATUS_WINDDOWN)
    (idx : UInt64) (idxLt : idx.toNat < 8) (first : ∀ j < idx.toNat, let l := portfolioLayout.readSlotBytes f.data j
      l.active = 0 ∨ l.marketId ≠ (Market.readBytes m.data).marketId)
    (target : let l := portfolioLayout.readSlotBytes f.data idx.toNat
      l.active ≠ 0 ∧ l.marketId = (Market.readBytes m.data).marketId ∧ l.market = mktKey ∧
        l.side ≠ SIDE_FLAT ∧ 0 < l.rawBasis) (loss : let l := portfolioLayout.readSlotBytes f.data idx.toNat
      let r := Market.readBytes m.data
      let k := if l.side == SIDE_LONG then r.kLong else r.kShort
      k < l.entryK ∧ l.posPnl.toNat + (PortfolioHeader.readBytes f.data).capital.toNat + l.lockedMm.toNat <
        min (2 ^ 64 - 1) ((l.rawBasis.toNat * (l.entryK - k).toNat + (POS_SCALE * K_SCALE).toNat - 1) /
          (POS_SCALE * K_SCALE).toNat)) :
    ∃ t f', Core.dispatch ACC_MEM_LO (serializeTx c (probeMetas dexKey mktKey pflKey) [] probeIx pid) = .ok () t ∧
      (commitTx c (probeMetas dexKey mktKey pflKey) [] t).accts pflKey = some f' ∧
      portfolioLayout.readSlotBytes f'.data idx.toNat =
        { portfolioLayout.readSlotBytes f.data idx.toNat with bankruptMark := 1, lastRefreshSlot := c.slot } := by
  have S := dmpSetup_of bounds distinct hd hm hf owner size magic linked
  let L := portfolioLayout.readSlotBytes f.data idx.toNat
  let M := Market.readBytes m.data
  let H := PortfolioHeader.readBytes f.data
  let lp := Core.Kernels.legPtrAt (S.b.dataPtr 2) idx
  let k := if L.side == SIDE_LONG then M.kLong else M.kShort
  obtain ⟨clk, clock, clockFrame, sp⟩ := clock_sample S.b
  have legI : Leg.read clk lp = L := (leg_read_of_frame S.fspan idxLt clockFrame).trans (S.leg0 idx idxLt)
  obtain ⟨lossV, ls, runLoss, hLoss, lossFrame⟩ := ceil_sat_run (a := L.rawBasis) (b := L.entryK - k)
    (d := POS_SCALE * K_SCALE) (by decide) (show 8 ≤ clk.stackSp.toNat ∧ _ from sp ▸ by decide)
  have legL : Leg.read ls lp = L := (leg_read_of_frame S.fspan idxLt lossFrame).trans legI
  have portL : PortfolioHeader.read ls (S.b.dataPtr 2) = H := (PortfolioHeader.read_eq_of_memStackOr
    S.hdrSpan (clockFrame.trans_same lossFrame) (by simp)).trans S.preF.symm
  have available : L.posPnl.toNat + H.capital.toNat + L.lockedMm.toNat < lossV.toNat := hLoss.symm ▸ loss.2
  have enough1 : L.posPnl.toNat + H.capital.toNat < 2 ^ 64 :=
    Nat.lt_of_le_of_lt (Nat.le_add_right _ _) (Nat.lt_trans available lossV.toNat_lt)
  have enough2 : (L.posPnl + H.capital).toNat + L.lockedMm.toNat < 2 ^ 64 :=
    u64_add_toNat_noWrap enough1 ▸ Nat.lt_trans available lossV.toNat_lt
  have greater : L.posPnl + H.capital + L.lockedMm < lossV := by
    rw [UInt64.lt_iff_toNat_lt, u64_add_toNat_noWrap enough2, u64_add_toNat_noWrap enough1]
    exact available
  have opt : loadU8 (ixSlice S.b).ptr 1 clk = .ok 2 clk := (loadU8_ok_iff ..).mpr
    ⟨((clockFrame.readU8_outside S.b.ixSpanValid (S.b.ixSlice_len_toNat ▸ by decide) (by simp)).trans
      (ChainLiveness.serializeTx_ix_readU8 c (probeMetas dexKey mktKey pflKey) [] probeIx pid
        bounds 1 (by decide))).symm, rfl⟩
  have market := (Market.read_eq_of_memStackOr S.pf.vm clockFrame (by simp)).trans S.preM.symm
  let sMark := ls.writeU8 (lp + Leg.bankruptMarkOff) 1
  let sStamp := sMark.writeU64 (lp + Leg.lastRefreshSlotOff) c.slot
  have kTail : (Leg.get_entryK lp >>= fun entryK => do
      SolanaM.require (decide (entryK > k)) PErr.positionHealthy
      let loss ← Core.Kernels.mulDiv64CeilSat L.rawBasis (entryK - k) (POS_SCALE * K_SCALE)
      let __do_lift ← Leg.get_posPnl lp
      let __do_lift_1 ← PortfolioHeader.get_capital (S.b.dataPtr 2)
      let avail1 ← checkedAdd64 __do_lift __do_lift_1
      let __do_lift ← Leg.get_lockedMm lp
      let availTot ← checkedAdd64 avail1 __do_lift
      SolanaM.require (decide (loss > availTot)) PErr.positionHealthy
      Leg.set_bankruptMark lp 1
      Leg.set_lastRefreshSlot lp c.slot) clk = .ok () sStamp :=
    bind_step ((Leg.get_entryK_ok_iff ..).mpr ⟨congrArg Leg.entryK legI.symm, rfl⟩) <|
    bind_step (guard (decide_eq_true loss.1)) <| bind_step runLoss <|
    bind_step ((Leg.get_posPnl_ok_iff ..).mpr ⟨congrArg Leg.posPnl legL.symm, rfl⟩) <|
    bind_step ((PortfolioHeader.get_capital_ok_iff ..).mpr ⟨congrArg PortfolioHeader.capital portL.symm, rfl⟩) <|
    bind_step (checkedAdd64_succeeds L.posPnl H.capital ls enough1) <|
    bind_step ((Leg.get_lockedMm_ok_iff ..).mpr ⟨congrArg Leg.lockedMm legL.symm, rfl⟩) <|
    bind_step (checkedAdd64_succeeds _ _ ls enough2) (bind_step (guard (decide_eq_true greater)) rfl)
  have hrun : Core.TradeAndLiqOps.handleRefreshLeg ACC_MEM_LO S.b.sPre = .ok () sStamp := by
    unfold Core.TradeAndLiqOps.handleRefreshLeg
    refine bind_step (dexMarketPortfolio_unpack S.b (S.nd 0) (S.nd 1) (S.nd 2)) ?_
    dsimp only
    refine S.pfx _ <| bind_step ((Market.get_status_ok_iff ..).mpr ⟨congrArg Market.status S.preM, rfl⟩) <|
      bind_step (guard ((Bool.or_eq_true _ _).mpr (live.imp beq_iff_eq.mpr beq_iff_eq.mpr))) <|
      bind_step clock <| dmp_findLeg S clockFrame idxLt first ⟨target.1, target.2.1, target.2.2.1⟩ _ ?_
    rw [ite_eq_left (show UInt64.ofNat probeIx.size ≥ 2 by decide)]
    refine bind_step opt <| bind_step ((Leg.get_side_ok_iff ..).mpr ⟨congrArg Leg.side legI.symm, rfl⟩) <|
      bind_step ((Leg.get_rawBasis_ok_iff ..).mpr ⟨congrArg Leg.rawBasis legI.symm, rfl⟩) <|
      bind_step (guard ((Bool.and_eq_true _ _).mpr ⟨bne_iff_ne.mpr target.2.2.2.1, decide_eq_true target.2.2.2.2⟩)) ?_
    by_cases hs : (L.side == SIDE_LONG) = true
    · rw [ite_eq_left hs]
      exact bind_step ((Market.get_kLong_ok_iff ..).mpr
        ⟨(ite_eq_left hs : k = _).trans (congrArg Market.kLong market.symm), rfl⟩) kTail
    · rw [ite_eq_right hs]
      exact bind_step ((Market.get_kShort_ok_iff ..).mpr
        ⟨(ite_eq_right hs : k = _).trans (congrArg Market.kShort market.symm), rfl⟩) kTail
  have span := portfolioLayout.slot_spanValid (portfolioLayout.frame_of_spanValid S.fspan) idxLt
  obtain ⟨readMark, writeMark⟩ := Leg.read_after_set_bankruptMark lp 1 ls sMark span rfl
  obtain ⟨readStamp, writeStamp⟩ := Leg.read_after_set_lastRefreshSlot lp c.slot sMark sStamp span rfl
  have wf {sa sb : SvmState} {off wd : UInt64} (fit : off.toNat + wd.toNat ≤ Leg.size.toNat)
      (w : StructMemWrites lp [⟨off, wd⟩] sa sb) :
      MemStackOr sa sb (Op17Wall (S.b.dataPtr 0) (S.b.dataPtr 1) (S.b.dataPtr 2) lp) :=
    struct_frame span fit w fun _ hx => Or.inr (Or.inr (Or.inr hx))
  obtain ⟨⟨_, _, f', _, _, hf', _, _, _, _, _, _, _, _, _, fSlots⟩, _⟩ := dmp_commit_wall S idxLt
    (clockFrame.trans_same lossFrame) ((wf (by decide) writeMark).trans_same (wf (by decide) writeStamp))
  refine ⟨sStamp, f', (route_serialized bounds (by decide)).trans hrun, hf', ?_⟩
  rw [fSlots idx.toNat idxLt, UInt64.ofNat_toNat]
  change Leg.read sStamp lp = _
  rw [readStamp, readMark]
  exact congrArg (fun l => { l with bankruptMark := 1, lastRefreshSlot := c.slot }) legL
/-- The active-market leg-close kernel requires zero side OI. Op 13 passes the
market's entry status to this kernel, independently of the bankruptcy mark. -/
theorem clearDeadLeg_active_side_requires_zero_oi (s t : SvmState) (m oiOff rawOff adlOff raw : UInt64)
    (run : Core.Kernels.closeSingleLegSide m oiOff rawOff adlOff raw false s = .ok () t) :
    s.readU64 (m + oiOff) = 0 := by
  unfold Core.Kernels.closeSingleLegSide at run
  change (loadU64 m oiOff >>= _) s = .ok () t at run
  svm_symexec run 4
  first | assumption | exact beq_iff_eq.mp (by assumption)
/-- A successful Op 0 requires a preallocated DEX account. In particular an
account database with every account absent cannot take a successful first
InitDex step in an Op 0 → Op 2 → tick → Op 14 trace. -/
theorem initDex_requires_preallocated_account {c : Chain} {pid : Pubkey} {metas : List TxAccMeta}
    {signers : List Pubkey} {ix : ByteArray} {t : SvmState} (bounds : AgaveTxBounds c metas signers ix)
    (hlen : 0 < ix.size) (opcode : byteArrayRead ix 0 = IxOp.initDex)
    (run : Core.dispatch ACC_MEM_LO (serializeTx c metas signers ix pid) = .ok () t) :
    ∃ key a, c.accts key = some a ∧ a.owner = pid ∧ a.data.size = Dex.size.toNat := by
  rw [route_serialized bounds hlen, opcode] at run
  change Core.SimpleOps.handleInitDex ACC_MEM_LO (serializeTx c metas signers ix pid) = .ok () t at run
  unfold Core.SimpleOps.handleInitDex at run
  obtain ⟨⟨_, _, _, _, _, _, _, _⟩, _, parse, run⟩ := (bind_ok_iff ..).mp run
  obtain ⟨rfl, b, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := Lifecycle.InitDexAccs.unpack_sound bounds parse
  obtain ⟨⟨⟩, _, signer, run⟩ := (bind_ok_iff ..).mp (bind_require_ok run).2
  obtain ⟨_, rfl⟩ := b.tx.lift_checkSigner (b.allNonDup ⟨1, by decide⟩) signer
  obtain ⟨_, run⟩ := bind_pureM_unit_ok (PureM.requireWritable _ _) run
  obtain ⟨_, _, run⟩ := bind_pureM_ok (PureM.isSigner _) run
  obtain ⟨⟨⟩, _, check, _⟩ := (bind_ok_iff ..).mp (bind_require_ok run).2
  obtain ⟨_, check⟩ := bind_pureM_unit_ok (PureM.requireWritable _ _) check
  obtain ⟨⟨⟩, _, owned, _⟩ := (bind_ok_iff ..).mp check
  obtain ⟨_, a, hget, owner, size, _⟩ := b.tx.lift_checkOwned (b.allNonDup 0) (by decide) owned
  exact ⟨b.dexKey, a, hget, owner, size⟩
open Core.Kernels.Specs in
theorem op17_before_sweep {d m p : Ptr} {i : UInt64} (pf : PFrame d m p) (hi : i.toNat < 8) {s : SvmState}
    (pay posPnl : UInt64) (hpos : 0 < posPnl.toNat) (hRP : pay.toNat ≤ (Market.read s m).realizedPool.toNat)
    (hRes : pay.toNat ≤ (Dex.read s d).totalResidual.toNat)
    (hCap : (PortfolioHeader.read s p).capital.toNat + pay.toNat < 2 ^ 64)
    (hTC : (Dex.read s d).totalCapital.toNat + pay.toNat < 2 ^ 64)
    (hPP : posPnl.toNat ≤ (Market.read s m).totalPosPnl.toNat)
    (act : (Leg.read s (Core.Kernels.legPtrAt p i)).active ≠ 0)
    (flat : (Leg.read s (Core.Kernels.legPtrAt p i)).side = SIDE_FLAT)
    (raw : (Leg.read s (Core.Kernels.legPtrAt p i)).rawBasis = 0) :
    ∃ post, (∀ (finish : SolanaM Unit) {t}, finish post = .ok () t → (do
        if pay > 0 then
          let _ ← Market.sub_realizedPool m pay
          let _ ← Dex.sub_totalResidual d pay
          let _ ← PortfolioHeader.add_capital p pay
          let _ ← Dex.add_totalCapital d pay
        if posPnl > 0 then let _ ← Market.sub_totalPosPnl m posPnl
        Leg.set_posPnl (Core.Kernels.legPtrAt p i) 0
        Core.Kernels.freeLegIfEmpty p i
        finish) s = .ok () t) ∧
      Dex.read post d = { Dex.read s d with
        totalResidual := (Dex.read s d).totalResidual - pay, totalCapital := (Dex.read s d).totalCapital + pay } ∧
      Market.read post m = { Market.read s m with
        realizedPool := (Market.read s m).realizedPool - pay, totalPosPnl := (Market.read s m).totalPosPnl - posPnl } ∧
      PortfolioHeader.read post p =
        { PortfolioHeader.read s p with capital := (PortfolioHeader.read s p).capital + pay } ∧
      Leg.read post (Core.Kernels.legPtrAt p i) =
        (if (Leg.read s (Core.Kernels.legPtrAt p i)).lockedMm = 0 then Core.Kernels.Specs.zeroLeg
          else { Leg.read s (Core.Kernels.legPtrAt p i) with posPnl := 0 }) ∧
      (∀ j : UInt64, j.toNat < 8 → j ≠ i →
        Leg.read post (Core.Kernels.legPtrAt p j) = Leg.read s (Core.Kernels.legPtrAt p j)) ∧
      MemStackOr s post (Op17Wall d m p (Core.Kernels.legPtrAt p i)) := by
  have f := pf.leg hi
  obtain ⟨s4, c4, hk⟩ : ∃ s4, Ctx s s4 d m p (Core.Kernels.legPtrAt p i)
        { Dex.read s d with
          totalResidual := (Dex.read s d).totalResidual - pay, totalCapital := (Dex.read s d).totalCapital + pay }
        { Market.read s m with realizedPool := (Market.read s m).realizedPool - pay }
        { PortfolioHeader.read s p with capital := (PortfolioHeader.read s p).capital + pay }
        (Leg.read s (Core.Kernels.legPtrAt p i)) ∧
      ∀ {β : Type} (k : SolanaM β) {r : β} {s' : SvmState}, k s4 = .ok r s' → (if pay > 0 then (do
        let _ ← Market.sub_realizedPool m pay
        let _ ← Dex.sub_totalResidual d pay
        let _ ← PortfolioHeader.add_capital p pay
        let _ ← Dex.add_totalCapital d pay
        k) else k) s = .ok r s' := by
    by_cases hp : pay > 0
    · obtain ⟨_, s1, h1⟩ := op17_sub_ok (err := Err.arithmeticOverflow) (ptr := m) (off := Market.realizedPoolOff) hRP
      obtain ⟨rd1, -, -, -, w1⟩ := Market.read_after_sub_realizedPool _ _ _ _ _ _ f.vm h1
      have c1 := Ctx.init.wM f (by decide) (by decide) rd1 w1
      obtain ⟨_, s2, h2⟩ := op17_sub_ok (err := Err.arithmeticOverflow) (ptr := d) (off := Dex.totalResidualOff)
        (c1.rd ▸ hRes : pay.toNat ≤ (Dex.read s1 d).totalResidual.toNat)
      obtain ⟨rd2, -, -, -, w2⟩ := Dex.read_after_sub_totalResidual _ _ _ _ _ _ f.vd h2
      have c2 := c1.wD f (by decide) (by decide) (c1.rd ▸ rd2) w2
      obtain ⟨_, s3, h3⟩ := op17_add_ok (err := Err.arithmeticOverflow) (ptr := p) (off := PortfolioHeader.capitalOff)
        (c2.rh ▸ hCap : (PortfolioHeader.read s2 p).capital.toNat + pay.toNat < 2 ^ 64)
      obtain ⟨rd3, -, -, -, w3⟩ := PortfolioHeader.read_after_add_capital _ _ _ _ _ f.vp h3
      have c3 := c2.wH f (by decide) (by decide) (c2.rh ▸ rd3) w3
      obtain ⟨_, s4, h4⟩ := op17_add_ok (err := Err.arithmeticOverflow) (ptr := d) (off := Dex.totalCapitalOff)
        (c3.rd ▸ hTC : (Dex.read s3 d).totalCapital.toNat + pay.toNat < 2 ^ 64)
      obtain ⟨rd4, -, -, -, w4⟩ := Dex.read_after_add_totalCapital _ _ _ _ _ f.vd h4
      exact ⟨s4, c3.wD f (by decide) (by decide) (by simpa only [c3.rd] using rd4) w4,
        @fun _ k _ _ h => ite_eq_left hp ▸ bind_step h1 (bind_step h2 (bind_step h3 (bind_step h4 h)))⟩
    · have hz := u64_eq_zero_of_not_pos hp
      subst hz
      exact ⟨s, by simpa using (Ctx.init : Ctx s s d m p _ _ _ _ _), @fun _ k _ _ h => ite_eq_right hp ▸ h⟩
  obtain ⟨_, s5, h5⟩ := op17_sub_ok (err := Err.arithmeticOverflow) (ptr := m) (off := Market.totalPosPnlOff)
    (s := s4) (c4.rm ▸ hPP : posPnl.toNat ≤ (Market.read s4 m).totalPosPnl.toNat)
  obtain ⟨rd5, -, -, -, w5⟩ := Market.read_after_sub_totalPosPnl _ _ _ _ _ _ f.vm h5
  have c5 := c4.wM f (by decide) (by decide) (c4.rm ▸ rd5) w5
  have h6 : Leg.set_posPnl (Core.Kernels.legPtrAt p i) 0 s5 =
      .ok () (s5.writeU64 (Core.Kernels.legPtrAt p i + Leg.posPnlOff) 0) := rfl
  obtain ⟨hr6, w6⟩ := Leg.read_after_set_posPnl _ _ _ _ f.vl h6
  have c6 := c5.wL f (by decide) (by decide) (c5.rl ▸ hr6) w6
  obtain ⟨s7, h7⟩ := op17_freeLeg_total p i _
  obtain ⟨w7, z7, nz7, o7, hh7, dd7, mm7⟩ := Core.Kernels.Specs.freeLegIfEmpty_spec pf i hi _ s7 h7
  have wall6 := op17_wall_of_ctx f c6
  refine ⟨s7, fun _ _ run => hk _ (ite_eq_left (Core.Kernels.Specs.u64_pos_iff.mpr hpos) ▸
      bind_step h5 (bind_step h6 (bind_step h7 run))),
    dd7.trans c6.rd, mm7.trans c6.rm, hh7.trans c6.rh, ?_,
    fun j hj hne => (o7 j hj hne).trans (op17_other_leg pf hi hj hne wall6),
    wall6.trans_same (MemStackOr.weaken (fun _ ⟨g, hg, hx⟩ => by
      cases List.mem_singleton.mp hg
      exact Or.inr (Or.inr (Or.inr (by simpa only [inFieldSpan, u64_add_0] using hx)))) w7)⟩
  by_cases hl : (Leg.read s (Core.Kernels.legPtrAt p i)).lockedMm = 0
  · exact (ite_eq_left hl).symm ▸ z7 (c6.rl ▸ ⟨act, flat, raw, rfl, hl⟩)
  · rw [ite_eq_right hl, nz7 fun h => hl ((congrArg Leg.lockedMm c6.rl).symm.trans h.2.2.2.2), c6.rl]
/-- A resolved-market claim for a flat leg with positive PnL pays
`posPnl * resolvedNum / resolvedDen` into portfolio capital. -/
theorem op17_claimResolved_constructive (c : Chain) (pid dexKey mktKey pflKey : Pubkey) (d m f : ChainAcct)
    (bounds : AgaveTxBounds c (op17Metas dexKey mktKey pflKey) [] op17Ix) (distinct : [dexKey, mktKey, pflKey].Nodup)
    (hd : c.accts dexKey = some d) (hm : c.accts mktKey = some m) (hf : c.accts pflKey = some f)
    (owner : d.owner = pid ∧ m.owner = pid ∧ f.owner = pid) (size : d.data.size = Dex.size.toNat ∧
      m.data.size = Market.size.toNat ∧ f.data.size = portfolioLayout.totalSize.toNat)
    (magic : (Dex.readBytes d.data).magic = MAGIC_DEX ∧ (Market.readBytes m.data).magic = MAGIC_MARKET ∧
      (PortfolioHeader.readBytes f.data).magic = MAGIC_PORTFOLIO)
    (linked : (Market.readBytes m.data).dex = dexKey ∧ (PortfolioHeader.readBytes f.data).dex = dexKey)
    (resolved : (Market.readBytes m.data).status = STATUS_RESOLVED) (idx : UInt64) (idxLt : idx.toNat < 8)
    (first : ∀ j < idx.toNat, let l := portfolioLayout.readSlotBytes f.data j
      l.active = 0 ∨ l.marketId ≠ (Market.readBytes m.data).marketId)
    (target : let l := portfolioLayout.readSlotBytes f.data idx.toNat
      l.active ≠ 0 ∧ l.marketId = (Market.readBytes m.data).marketId ∧ l.market = mktKey ∧
        l.side = SIDE_FLAT ∧ l.rawBasis = 0 ∧ 0 < l.posPnl.toNat) (den : (Market.readBytes m.data).resolvedDen ≠ 0)
    (payFits : (portfolioLayout.readSlotBytes f.data idx.toNat).posPnl.toNat *
      (Market.readBytes m.data).resolvedNum.toNat / (Market.readBytes m.data).resolvedDen.toNat < 2 ^ 64)
    (payPool : (portfolioLayout.readSlotBytes f.data idx.toNat).posPnl.toNat *
      (Market.readBytes m.data).resolvedNum.toNat / (Market.readBytes m.data).resolvedDen.toNat ≤
      (Market.readBytes m.data).realizedPool.toNat)
    (payResidual : (portfolioLayout.readSlotBytes f.data idx.toNat).posPnl.toNat *
      (Market.readBytes m.data).resolvedNum.toNat / (Market.readBytes m.data).resolvedDen.toNat ≤
      (Dex.readBytes d.data).totalResidual.toNat) (capFits : (PortfolioHeader.readBytes f.data).capital.toNat +
      (portfolioLayout.readSlotBytes f.data idx.toNat).posPnl.toNat *
      (Market.readBytes m.data).resolvedNum.toNat / (Market.readBytes m.data).resolvedDen.toNat < 2 ^ 64)
    (totalCapFits : (Dex.readBytes d.data).totalCapital.toNat +
      (portfolioLayout.readSlotBytes f.data idx.toNat).posPnl.toNat *
      (Market.readBytes m.data).resolvedNum.toNat / (Market.readBytes m.data).resolvedDen.toNat < 2 ^ 64)
    (pnlRemains : (portfolioLayout.readSlotBytes f.data idx.toNat).posPnl.toNat <
      (Market.readBytes m.data).totalPosPnl.toNat) :
    ∃ t, Core.dispatch ACC_MEM_LO (serializeTx c (op17Metas dexKey mktKey pflKey) [] op17Ix pid) = .ok () t ∧
      let post := commitTx c (op17Metas dexKey mktKey pflKey) [] t
      let pay : UInt64 := UInt64.ofNat ((portfolioLayout.readSlotBytes f.data idx.toNat).posPnl.toNat *
        (Market.readBytes m.data).resolvedNum.toNat / (Market.readBytes m.data).resolvedDen.toNat)
      (∃ d' m' f', post.accts dexKey = some d' ∧ post.accts mktKey = some m' ∧ post.accts pflKey = some f' ∧
        d'.owner = pid ∧ m'.owner = pid ∧ f'.owner = pid ∧ d'.data.size = d.data.size ∧ m'.data.size = m.data.size ∧
        f'.data.size = f.data.size ∧ Dex.readBytes d'.data = { Dex.readBytes d.data with
          totalResidual := (Dex.readBytes d.data).totalResidual - pay
          totalCapital := (Dex.readBytes d.data).totalCapital + pay } ∧
        Market.readBytes m'.data = { Market.readBytes m.data with
          realizedPool := (Market.readBytes m.data).realizedPool - pay
          totalPosPnl :=
            (Market.readBytes m.data).totalPosPnl - (portfolioLayout.readSlotBytes f.data idx.toNat).posPnl } ∧
        PortfolioHeader.readBytes f'.data = { PortfolioHeader.readBytes f.data with
          capital := (PortfolioHeader.readBytes f.data).capital + pay } ∧
        portfolioLayout.readSlotBytes f'.data idx.toNat =
          (if (portfolioLayout.readSlotBytes f.data idx.toNat).lockedMm = 0 then Core.Kernels.Specs.zeroLeg
            else { portfolioLayout.readSlotBytes f.data idx.toNat with posPnl := 0 }) ∧
        (∀ j, j < 8 → j ≠ idx.toNat →
          portfolioLayout.readSlotBytes f'.data j = portfolioLayout.readSlotBytes f.data j)) ∧
      ∀ key, key ≠ dexKey → key ≠ mktKey → key ≠ pflKey → post.accts key = c.accts key := by
  have S := dmpSetup_of bounds distinct hd hm hf owner size magic linked
  let L := portfolioLayout.readSlotBytes f.data idx.toNat
  let M := Market.readBytes m.data
  have sr : MathSpecs.StackRoom S.b.sPre 8 :=
    ⟨show 8 ≤ STACK_MEM_HI.toNat by decide, show STACK_MEM_HI.toNat ≤ _ by decide⟩
  obtain ⟨q, s1, runQ, hq, _, _, hstk, _⟩ :=
    MathSpecs.mulDiv64_succeeds_full L.posPnl M.resolvedNum M.resolvedDen S.b.sPre den payFits sr
  have frame1 : MemStackOr S.b.sPre s1 (fun _ => False) := Core.Kernels.Specs.memStackOr_false_of_stack hstk
  have c1 := Core.Kernels.Specs.Ctx.stackOnly Core.Kernels.Specs.Ctx.init (S.pf.leg idxLt) frame1
  obtain ⟨rD, rM, rH, rL⟩ : _ ∧ _ ∧ _ ∧ _ := ⟨c1.rd.trans S.preD.symm, c1.rm.trans S.preM.symm,
    c1.rh.trans S.preF.symm, c1.rl.trans (S.leg0 idx idxLt)⟩
  obtain ⟨t, finish, tD, tM, tH, tL, tO, tW⟩ := op17_before_sweep S.pf idxLt (s := s1) q L.posPnl
    target.2.2.2.2.2 (by rwa [rM, hq]) (by rwa [rD, hq]) (by rwa [rH, hq]) (by rwa [rD, hq])
    (rM ▸ Nat.le_of_lt pnlRemains) (rL ▸ target.1) (rL ▸ target.2.2.2.1) (rL ▸ target.2.2.2.2.1)
  have pnlNonzero : (Market.read t (S.b.dataPtr 1)).totalPosPnl ≠ 0 := by
    rw [tM, rM]
    intro h
    have hz : (M.totalPosPnl - L.posPnl).toNat = 0 := congrArg UInt64.toNat h
    rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (Nat.le_of_lt pnlRemains))] at hz
    exact Nat.ne_of_gt (Nat.sub_pos_of_lt pnlRemains) hz
  have sweep : Core.Kernels.sweepResolvedDust (S.b.dataPtr 0) (S.b.dataPtr 1) t = .ok () t :=
    bind_step ((Market.get_totalPosPnl_ok_iff ..).mpr ⟨rfl, rfl⟩)
      (ite_eq_right (fun h => pnlNonzero (beq_iff_eq.mp h)) ▸ rfl)
  have hcond : ¬ ((M.resolvedDen == 0 || L.posPnl == 0) = true) := fun h => ((Bool.or_eq_true _ _).mp h).elim
    (fun h => den (beq_iff_eq.mp h)) fun h =>
      Nat.lt_irrefl 0 (congrArg UInt64.toNat (beq_iff_eq.mp h) ▸ target.2.2.2.2.2 : 0 < (0 : UInt64).toNat)
  have hrun : Core.TradeAndLiqOps.handleClaimResolved ACC_MEM_LO S.b.sPre = .ok () t := by
    unfold Core.TradeAndLiqOps.handleClaimResolved
    refine bind_step (dexMarketPortfolio_unpack S.b (S.nd 0) (S.nd 1) (S.nd 2)) ?_
    dsimp only
    refine S.pfx _ <| bind_step ((Market.get_status_ok_iff ..).mpr ⟨congrArg Market.status S.preM, rfl⟩) <|
      bind_step (guard (beq_iff_eq.mpr resolved)) <|
      dmp_findLeg S (.refl _ _) idxLt first ⟨target.1, target.2.1, target.2.2.1⟩ _ ?_
    refine bind_step ((Leg.get_side_ok_iff ..).mpr ⟨congrArg Leg.side (S.leg0 idx idxLt).symm, rfl⟩) <|
      bind_step ((Leg.get_rawBasis_ok_iff ..).mpr ⟨congrArg Leg.rawBasis (S.leg0 idx idxLt).symm, rfl⟩) <|
      bind_step (guard ((Bool.and_eq_true _ _).mpr ⟨beq_iff_eq.mpr target.2.2.2.1, beq_iff_eq.mpr target.2.2.2.2.1⟩)) <|
      bind_step ((Leg.get_posPnl_ok_iff ..).mpr ⟨congrArg Leg.posPnl (S.leg0 idx idxLt).symm, rfl⟩) <|
      bind_step ((Market.get_resolvedNum_ok_iff ..).mpr ⟨congrArg Market.resolvedNum S.preM, rfl⟩) <|
      bind_step ((Market.get_resolvedDen_ok_iff ..).mpr ⟨congrArg Market.resolvedDen S.preM, rfl⟩) ?_
    rw [ite_eq_right hcond]
    exact bind_step runQ (finish _ sweep)
  obtain ⟨⟨d', m', f', hd', hm', hf', dOwn, mOwn, fOwn, dSz, mSz, fSz, dRead, mRead, fHdr, fSlots⟩, clean⟩ :=
    dmp_commit_wall S idxLt frame1 tW
  have hqpay : q = UInt64.ofNat (L.posPnl.toNat * M.resolvedNum.toNat / M.resolvedDen.toNat) :=
    (show q.toNat = L.posPnl.toNat * M.resolvedNum.toNat / M.resolvedDen.toNat from hq) ▸ UInt64.ofNat_toNat.symm
  refine ⟨t, (route_serialized bounds (by decide)).trans hrun, ⟨d', m', f', hd', hm', hf', dOwn, mOwn, fOwn,
    dSz, mSz, fSz, by rw [dRead, tD, rD, hqpay], by rw [mRead, tM, rM, hqpay], by rw [fHdr, tH, rH, hqpay],
    (fSlots idx.toNat idxLt).trans (by rw [UInt64.ofNat_toNat, tL, rL]), fun j hj hne => ?_⟩, clean⟩
  have hjn : (UInt64.ofNat j).toNat = j := Nat.mod_eq_of_lt (by omega)
  rw [fSlots j hj, tO _ (by omega) fun e => hne (hjn.symm.trans (congrArg UInt64.toNat e)),
    Leg.read_eq_of_memStackOr (S.pf.leg (by omega : (UInt64.ofNat j).toNat < 8)).vl frame1 (fun _ _ h => h)]
  exact (S.leg0 (UInt64.ofNat j) (by omega)).trans (by rw [hjn])
end Percolator.Verify.TypedWindDownAndLiveness
