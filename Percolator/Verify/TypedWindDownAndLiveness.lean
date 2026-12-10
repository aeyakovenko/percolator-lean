import LeanSVM.Verify.SymExec
import LeanSVM.Verify.TxForward
import LeanSVM.Verify.TxBuilderAuto
import LeanSVM.Verify.StructFrameAuto
import LeanSVM.Verify.ExecAuto
import LeanSVM.Verify.ChainLiveness
import LeanSVM.Verify.TypedCpiExt
import Percolator.Verify.TypedSimpleSpecs
import Percolator.Verify.TypedTradeAndLiqSpecs
import Percolator.Verify.TypedKernelSpecs
import Percolator.Verify.TypedChainComposition

namespace Percolator.Verify.TypedWindDownAndLiveness

open LeanSVM LeanSVM.Verify
open HandlerAuto ExecAuto SymExec TxBuilderAuto WireAuto TxCommitFrame TxForward
open LeanSVM.Verify.ChainLiveness (txAccSpecs_all_nonDup_of_nodup serializeTx_slot_accIsWritable)
open Percolator.TypedAccounts

/-- Serialization resets the stack pointer independently of the persistent chain. -/
theorem serializeTx_stack_aligned (c : Chain) (metas : List TxAccMeta)
    (signers : List Pubkey) (ix : ByteArray) (pid : Pubkey) :
    (serializeTx c metas signers ix pid).stackSp = 0x300000000 ∧
      (serializeTx c metas signers ix pid).stackSp.toNat % 8 = 0 :=
  ⟨rfl, show (0x300000000 : UInt64).toNat % 8 = 0 by decide⟩

theorem bind_step {α β : Type} {f : SolanaM α} {k : α → SolanaM β}
    {s t u : SvmState} {a : α} {b : β}
    (first : f s = .ok a t) (next : k a t = .ok b u) :
    (f >>= k) s = .ok b u :=
  (bind_ok_iff ..).mpr ⟨a, t, first, next⟩

theorem guard {p : Bool} {err : UInt64} {s : SvmState} (h : p = true) :
    SolanaM.require p err s = .ok () s :=
  (require_ok_iff ..).mpr ⟨h, rfl⟩

theorem slot_acct {c metas sg ix pid n} (b : TxSlotBundle c metas sg ix pid n)
    {i : Fin n} {a : ChainAcct} (h : c.accts (b.key i) = some a) : b.acct i = a := by
  change c.acctOrEmpty (b.key i) = a
  rw [Chain.acctOrEmpty, h]

theorem writable {c metas sg ix pid n} (b : TxSlotBundle c metas sg ix pid n)
    {i : Fin n} (nd : b.nonDup i = true) (hw : metaIsWritable metas (b.key i) = true) :
    AccountView.requireWritable (b.slotPtr i.val) Err.invalidAccountData b.sPre = .ok () b.sPre := by
  exact (fwd_checkWritable _ _ _ ((serializeTx_slot_accIsWritable c metas sg ix pid b.hB
    (Nat.lt_of_lt_of_le i.isLt b.hLen) (b.hNonDup i nd)).mpr hw)).run

theorem owned_magic {c metas sg ix pid n} (b : TxSlotBundle c metas sg ix pid n)
    {i : Fin n} (nd : b.nonDup i = true) {a : ChainAcct} {size : UInt64} {magic : UInt32}
    (ha : c.accts (b.key i) = some a) (ho : a.owner = pid) (hs : a.data.size = size.toNat)
    (fit : 4 ≤ size.toNat) (hm : byteArrayReadU32 a.data 0 = magic) {err : UInt64} :
    checkOwnedMagic (b.slotPtr i.val) b.progIdPtr size magic err b.sPre = .ok () b.sPre := by
  have owner := (b.slot_info (i := i) nd).2.2.2.2.1
  rw [slot_acct b ha, ho] at owner
  have len := (b.slot_info (i := i) nd).2.2.2.2.2.2.1
  rw [slot_acct b ha, hs, UInt64.ofNat_toNat] at len
  have mag := serializeTx_slot_readU32 c metas sg ix pid b.hB
    (Nat.lt_of_lt_of_le i.isLt b.hLen) (b.hNonDup i nd) 0
    (show 0 + 4 ≤ (b.acct i).data.size by rwa [slot_acct b ha, hs])
  change b.sPre.readU32 (b.dataPtr i.val + 0) = byteArrayReadU32 (b.acct i).data 0 at mag
  rw [slot_acct b ha, hm] at mag
  exact bind_step (fwd_checkOwned _ _ _ _ (owner.trans b.lift_progId.symm) len).run
    (fwd_checkMagic _ _ _ _ (by simpa only [u64_add_0, TxSlotBundle.dataPtr] using mag)).run

theorem clock_sample {c metas sg ix pid n} (b : TxSlotBundle c metas sg ix pid n) :
    ∃ t, Core.Kernels.getClockSlot b.sPre = .ok c.slot t ∧
      MemStackOr b.sPre t (fun _ => False) ∧ t.stackSp = STACK_MEM_HI - 40 := by
  have room : MathSpecs.StackRoom b.sPre 41 :=
    show 41 ≤ STACK_MEM_HI.toNat ∧ STACK_MEM_HI.toNat ≤ STACK_MEM_HI.toNat from by decide
  obtain ⟨_, t, exec, rfl, sp⟩ := fwd_getClockSlot b.sPre room
    (show STACK_MEM_HI.toNat % 8 = 0 from by decide)
  unfold LeanSVM.getClockSlot at exec
  have run := exec.run
  obtain ⟨buf, st, alloc, rest⟩ := (bind_ok_iff ..).mp run
  obtain ⟨rc, clk, read, rest⟩ := (bind_ok_iff ..).mp rest
  obtain ⟨checked, next⟩ := SvmPeel.bind_require_ok rest
  change rawLoadU64 buf clk = .ok c.slot t at next
  exact ⟨t, bind_step alloc (bind_step read (bind_step (guard checked)
    (by simpa only [LeanSVM.loadU64, u64_add_0] using next))), exec.mem, sp⟩

theorem route_serialized {c metas sg ix pid}
    (bounds : AgaveTxBounds c metas sg ix) (hlen : 0 < ix.size) :
    Core.dispatch ACC_MEM_LO (serializeTx c metas sg ix pid) =
      TypedChainComposition.route (byteArrayRead ix 0) ACC_MEM_LO
        (serializeTx c metas sg ix pid) := by
  have parse := (serializeTx_valid_input_of_bounds c metas sg ix pid bounds).parseIxOnly_valid
  have size := bounds.2.2
  have len : 1 ≤ (UInt64.ofNat ix.size).toNat := by
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
    exact hlen
  rw [TypedChainComposition.dispatch_eq_route parse len]
  have byte := LeanSVM.Verify.ChainLiveness.serializeTx_ix_readU8 c metas sg ix pid bounds 0 hlen
  rw [show (UInt64.ofNat 0) = 0 from rfl, u64_add_0] at byte
  rw [byte]

def windDownMetas (mktKey : Pubkey) : List TxAccMeta := [⟨mktKey, true⟩]

def windDownIx : ByteArray := ⟨#[IxOp.startWindDown]⟩

/-- A permissionless Op 14 commits the complete market record with only its
status changed, and preserves the rest of the account database. -/
theorem op14_startWindDown_constructive
    (c : Chain) (pid mktKey : Pubkey) (a : ChainAcct)
    (ha : c.accts mktKey = some a) (ho : a.owner = pid)
    (hs : a.data.size = Market.size.toNat)
    (hm : (Market.readBytes a.data).magic = MAGIC_MARKET)
    (active : (Market.readBytes a.data).status = STATUS_ACTIVE)
    (stale : (Market.readBytes a.data).lastOracleSlot.toNat +
      (Market.readBytes a.data).maxStaleness.toNat < c.slot.toNat)
    (bounds : AgaveTxBounds c (windDownMetas mktKey) [] windDownIx) :
    ∃ t,
      Core.dispatch ACC_MEM_LO (serializeTx c (windDownMetas mktKey) [] windDownIx pid) =
        .ok () t ∧
      let post := commitTx c (windDownMetas mktKey) [] t
      (∃ a', post.accts mktKey = some a' ∧ a'.owner = pid ∧
        a'.data.size = Market.size.toNat ∧
        Market.readBytes a'.data = { Market.readBytes a.data with status := STATUS_WINDDOWN }) ∧
      ∀ key, key ≠ mktKey → post.accts key = c.accts key := by
  let metas := windDownMetas mktKey
  let b : TxSlotBundle c metas [] windDownIx pid 1 :=
    mkStrictBundle bounds (by simp [metas, windDownMetas]) (fun i =>
      txAccSpecs_all_nonDup_of_nodup c metas [] (by simp [metas, windDownMetas]) i.val i.isLt)
  have nd : b.nonDup 0 = true := rfl
  have ha' : c.accts (b.key 0) = some a := ha
  have wr : metaIsWritable metas (b.key 0) = true := ChainLiveness.metaIsWritable_of_getElem _ _ rfl
  have pre := Market.readBytes_eq_read_pre b nd (by simp only [slot_acct b ha', hs, Nat.le_refl])
  rw [slot_acct b ha'] at pre
  have unpack : StartWindDownAccs.unpack ACC_MEM_LO b.sPre = .ok (b.slotPtr 0, ixSlice b, b.progIdPtr) b.sPre :=
    bind_step (fwd_unpack1 b _ (by decide) (fun _ _ => rfl)).run (bind_step (writable b (i := 0) nd wr)
      (bind_step (owned_magic b (i := 0) nd ha' ho hs (by decide) hm (err := PErr.invalidMagic)) rfl))
  obtain ⟨clk, hclk, hframe, _⟩ := clock_sample b
  have len := (b.slot_info (i := 0) nd).2.2.2.2.2.2.1
  rw [slot_acct b ha', hs, UInt64.ofNat_toNat] at len
  have clkRead :=
    (Market.read_eq_of_memStackOr (b.slot_dataSpanValid_of_eq (i := 0) nd len) hframe (by simp)).trans pre.symm
  have le : (Market.readBytes a.data).lastOracleSlot ≤ c.slot := UInt64.le_iff_toNat_le.mpr (by omega)
  have age : (Market.readBytes a.data).maxStaleness < c.slot - (Market.readBytes a.data).lastOracleSlot := by
    rw [UInt64.lt_iff_toNat_lt, UInt64.toNat_sub_of_le _ _ le]
    omega
  have hRun : Core.SimpleOps.handleStartWindDown ACC_MEM_LO b.sPre =
      .ok () (clk.writeU8 (b.dataPtr 0 + Market.statusOff) STATUS_WINDDOWN) := by
    unfold Core.SimpleOps.handleStartWindDown
    refine bind_step unpack (bind_step ((Market.get_status_ok_iff ..).mpr ⟨rfl, rfl⟩) ?_)
    refine bind_step (guard (beq_iff_eq.mpr ((congrArg Market.status pre).symm.trans active))) (bind_step hclk ?_)
    refine bind_step ((Market.get_lastOracleSlot_ok_iff ..).mpr ⟨congrArg Market.lastOracleSlot clkRead.symm, rfl⟩) ?_
    refine bind_step ((Market.get_maxStaleness_ok_iff ..).mpr ⟨congrArg Market.maxStaleness clkRead.symm, rfl⟩) ?_
    exact bind_step (guard (decide_eq_true (by rwa [ite_eq_left le]))) rfl
  obtain ⟨checked, _, _, ⟨a', found, newOwner, newSize, read⟩, _⟩ :=
    TypedSimpleSpecs.handleStartWindDown_spec bounds hRun
  have old : checked.mktAcct = a := Option.some.inj (checked.mkt_some.symm.trans ha)
  refine ⟨_, (route_serialized bounds (by decide)).trans hRun, ⟨a', found, newOwner, newSize, old ▸ read⟩,
    fun key hne => commitTx_not_writable_eq _ _ _ _ (by simp [windDownMetas, metaIsWritable, hne.symm])⟩

def resolveMetas (dexKey mktKey : Pubkey) : List TxAccMeta :=
  [⟨dexKey, true⟩, ⟨mktKey, true⟩]

def resolveIx : ByteArray := ⟨#[IxOp.resolveMarket]⟩

theorem resolve_writes {d m : Ptr} {s : SvmState} (span : SpanValid m Market.size)
    (pnl : (Market.read s m).totalPosPnl ≠ 0) :
    ∃ t, (do
      let pool ← Market.get_realizedPool m
      let total ← Market.get_totalPosPnl m
      Market.set_resolvedNum m (if pool < total then pool else total)
      Market.set_resolvedDen m total
      Market.set_status m STATUS_RESOLVED
      Market.set_insFronted m 0
      Core.Kernels.sweepResolvedDust d m) s = .ok () t ∧
      MemStackOr s t (inSpan m Market.size) := by
  let pre := Market.read s m
  let num := if pre.realizedPool < pre.totalPosPnl then pre.realizedPool else pre.totalPosPnl
  let s1 := s.writeU64 (m + Market.resolvedNumOff) num
  let s2 := s1.writeU64 (m + Market.resolvedDenOff) pre.totalPosPnl
  let s3 := s2.writeU8 (m + Market.statusOff) STATUS_RESOLVED
  let s4 := s3.writeU64 (m + Market.insFrontedOff) 0
  have unchanged : s4.readU64 (m + Market.totalPosPnlOff) = s.readU64 (m + Market.totalPosPnlOff) := by
    svm_field_eq
  have e1 : s1 = s.writeU64 (m + Market.resolvedNumOff) num := rfl
  have e2 : s2 = s1.writeU64 (m + Market.resolvedDenOff) pre.totalPosPnl := rfl
  have e3 : s3 = s2.writeU8 (m + Market.statusOff) STATUS_RESOLVED := rfl
  have e4 : s4 = s3.writeU64 (m + Market.insFrontedOff) 0 := rfl
  refine ⟨s4, bind_step rfl (bind_step rfl (bind_step rfl (bind_step rfl (bind_step rfl (bind_step rfl ?_))))),
    by svm_frame_close⟩
  unfold Core.Kernels.sweepResolvedDust
  exact bind_step ((Market.get_totalPosPnl_ok_iff ..).mpr ⟨unchanged.symm, rfl⟩)
    (ite_eq_right (fun h => pnl (beq_iff_eq.mp h)) ▸ rfl)

/-- An empty wind-down market with outstanding positive PnL can resolve in one
transaction. Positive PnL leaves the dust sweep inactive during resolution. -/
theorem op16_resolveMarket_constructive
    (c : Chain) (pid dexKey mktKey : Pubkey) (d m : ChainAcct)
    (distinct : dexKey ≠ mktKey)
    (hd : c.accts dexKey = some d) (hm : c.accts mktKey = some m)
    (do' : d.owner = pid) (mo : m.owner = pid)
    (ds : d.data.size = Dex.size.toNat) (ms : m.data.size = Market.size.toNat)
    (dm : (Dex.readBytes d.data).magic = MAGIC_DEX)
    (mm : (Market.readBytes m.data).magic = MAGIC_MARKET)
    (linked : (Market.readBytes m.data).dex = dexKey)
    (wind : (Market.readBytes m.data).status = STATUS_WINDDOWN)
    (ol : (Market.readBytes m.data).oiLong = 0)
    (os : (Market.readBytes m.data).oiShort = 0)
    (rl : (Market.readBytes m.data).rawBasisLong = 0)
    (rs : (Market.readBytes m.data).rawBasisShort = 0)
    (flat : (Market.readBytes m.data).activeLegs = 0)
    (pnl : (Market.readBytes m.data).totalPosPnl ≠ 0)
    (bounds : AgaveTxBounds c (resolveMetas dexKey mktKey) [] resolveIx) :
    ∃ t,
      Core.dispatch ACC_MEM_LO (serializeTx c (resolveMetas dexKey mktKey) [] resolveIx pid) =
        .ok () t ∧
      let post := commitTx c (resolveMetas dexKey mktKey) [] t
      ∃ d' m', post.accts dexKey = some d' ∧ post.accts mktKey = some m' ∧
        d'.owner = pid ∧ m'.owner = pid ∧
        d'.data.size = d.data.size ∧ m'.data.size = m.data.size ∧
        Dex.readBytes d'.data = Dex.readBytes d.data ∧
        Market.readBytes m'.data = { Market.readBytes m.data with
          status := STATUS_RESOLVED
          resolvedNum := min (Market.readBytes m.data).realizedPool (Market.readBytes m.data).totalPosPnl
          resolvedDen := (Market.readBytes m.data).totalPosPnl
          insFronted := 0 } := by
  let metas := resolveMetas dexKey mktKey
  let b : TxSlotBundle c metas [] resolveIx pid 2 :=
    mkStrictBundle bounds (by simp [metas, resolveMetas]) (fun i =>
      txAccSpecs_all_nonDup_of_nodup c metas [] (by simp [metas, resolveMetas, distinct]) i.val i.isLt)
  have ni : b.nonDup 0 = true := rfl
  have nj : b.nonDup 1 = true := rfl
  have hi : c.accts (b.key 0) = some d := hd
  have hj : c.accts (b.key 1) = some m := hm
  have wi : metaIsWritable metas (b.key 0) = true := ChainLiveness.metaIsWritable_of_getElem _ _ rfl
  have wj : metaIsWritable metas (b.key 1) = true := ChainLiveness.metaIsWritable_of_getElem _ _ rfl
  have ownM := owned_magic b (i := 1) nj hj mo ms (by decide) mm (err := PErr.invalidMagic)
  have sz : Market.size.toNat ≤ (b.acct 1).data.size := by simp only [slot_acct b hj, ms, Nat.le_refl]
  have pre := Market.readBytes_eq_read_pre b nj sz
  rw [slot_acct b hj] at pre
  obtain ⟨-, -, -, -, -, -, span⟩ := b.lift_checkOwnedMagic nj (by decide) ownM
  have assoc : Market.require_dex (b.dataPtr 1) (AccountView.keyPtr (b.slotPtr 0))
      PErr.dexMismatch b.sPre = .ok () b.sPre := by
    refine (Market.require_dex_ok_iff ..).mpr ⟨?_, rfl⟩
    change (Market.read b.sPre (b.dataPtr (1 : Fin 2).val)).dex =
      readPubkey b.sPre (AccountView.keyPtr (b.slotPtr (0 : Fin 2).val))
    rw [← pre, linked, b.lift_read_keyPtr (i := 0) ni]
    rfl
  obtain ⟨t, finish, tW⟩ := resolve_writes (d := b.dataPtr 0) span (pre ▸ pnl)
  have hRun : Core.SimpleOps.handleResolveMarket ACC_MEM_LO b.sPre = .ok () t := by
    unfold Core.SimpleOps.handleResolveMarket
    refine bind_step (bind_step (fwd_unpack2 b _ (by decide) (fun _ _ => rfl)).run
      (bind_step (writable b (i := 0) ni wi) (bind_step (writable b (i := 1) nj wj) rfl))) ?_
    refine bind_step (owned_magic b (i := 0) ni hi do' ds (by decide) dm) (bind_step ownM (bind_step assoc ?_))
    refine bind_step ((Market.get_status_ok_iff ..).mpr ⟨rfl, rfl⟩)
      (bind_step (guard (beq_iff_eq.mpr ((congrArg Market.status pre).symm.trans wind))) ?_)
    refine bind_step ((Market.get_oiLong_ok_iff ..).mpr ⟨ol.symm.trans (congrArg Market.oiLong pre), rfl⟩) ?_
    refine bind_step ((Market.get_oiShort_ok_iff ..).mpr ⟨os.symm.trans (congrArg Market.oiShort pre), rfl⟩) ?_
    refine bind_step ((Market.get_rawBasisLong_ok_iff ..).mpr
      ⟨rl.symm.trans (congrArg Market.rawBasisLong pre), rfl⟩) ?_
    refine bind_step ((Market.get_rawBasisShort_ok_iff ..).mpr
      ⟨rs.symm.trans (congrArg Market.rawBasisShort pre), rfl⟩) ?_
    refine bind_step ((Market.get_activeLegs_ok_iff ..).mpr
      ⟨flat.symm.trans (congrArg Market.activeLegs pre), rfl⟩) ?_
    exact bind_step (guard rfl) finish
  obtain ⟨_, dx, mx, hdx, hmx, _, _, _, _, _, _, readback⟩ :=
    TypedSimpleSpecs.handleResolveMarket_spec bounds hRun
  obtain rfl : dx = d := Option.some.inj (hdx.symm.trans hd)
  obtain rfl : mx = m := Option.some.inj (hmx.symm.trans hm)
  have dirtyFrame : MemStackOr b.sPre t (b.inDirtyDataSlots [1]) :=
    tW.weaken fun x hx => ⟨1, by decide, nj, by
      have h2 : inSpan (b.dataPtr (1 : Fin 2).val) Market.size x := hx
      simp only [inSpan, inSpanNat] at h2 ⊢
      omega⟩
  obtain ⟨d', hd', dOwn, dSz, _⟩ := Dex.readBytes_commitTx b rfl dirtyFrame ni hi (Nat.le_of_eq ds.symm) wi
  obtain ⟨m', hm', mOwn, mSz, _⟩ := Market.readBytes_commitTx b rfl dirtyFrame nj hj (Nat.le_of_eq ms.symm) wj
  obtain ⟨dx', mx', hdx', hmx', rd, rm⟩ := readback.2 pnl
  obtain rfl : dx' = d' := Option.some.inj (hdx'.symm.trans hd')
  obtain rfl : mx' = m' := Option.some.inj (hmx'.symm.trans hm')
  exact ⟨t, (route_serialized bounds (by decide)).trans hRun, dx', mx', hd', hm', dOwn.trans do', mOwn.trans mo,
    dSz, mSz, rd, rm⟩

theorem ceil_sat_run {a b d : UInt64} {s : SvmState}
    (den : d ≠ 0) (room : MathSpecs.StackRoom s 8) :
    ∃ q t, Core.Kernels.mulDiv64CeilSat a b d s = .ok q t ∧
      q.toNat = min (2 ^ 64 - 1) ((a.toNat * b.toNat + d.toNat - 1) / d.toNat) ∧
      MemStackOr s t (fun _ => False) := by
  have execution : ∃ q t, Core.Kernels.mulDiv64CeilSat a b d s = .ok q t := by
    unfold Core.Kernels.mulDiv64CeilSat
    by_cases h : d ≤ Core.Kernels.mulHi64 a b
    · rw [ite_eq_left h]
      exact ⟨_, s, rfl⟩
    · rw [ite_eq_right h]
      obtain ⟨q, t, run, _⟩ :=
        MathSpecs.mulDiv64_succeeds_full a b d s den
          (Core.Kernels.Specs.mulHi_lt (UInt64.lt_iff_toNat_lt.mpr
            (Nat.lt_of_not_ge (fun le => h (UInt64.le_iff_toNat_le.mpr le))))) room
      have tail : ∃ out, (if (q == 0xFFFFFFFFFFFFFFFF) = true then pure (0xFFFFFFFFFFFFFFFF : UInt64)
          else if (a ||| b) ≤ 0xFFFFFFFF then
            if ((a * b) % d == 0) = true then pure q else pure (q + 1)
          else if (q * d == a * b) = true then pure q else pure (q + 1) : SolanaM UInt64) t =
            .ok out t := by
        split
        · exact ⟨_, rfl⟩
        · split <;> split <;> exact ⟨_, rfl⟩
      obtain ⟨out, hOut⟩ := tail
      exact ⟨out, t, bind_step run hOut⟩
  obtain ⟨q, t, run⟩ := execution
  have dpos : 0 < d.toNat := Nat.pos_of_ne_zero (fun h => den (UInt64.toNat_inj.mp h))
  obtain ⟨value, step⟩ := Core.Kernels.Specs.mulDiv64CeilSat_spec dpos room run
  exact ⟨q, t, run, value, step.2.1⟩

theorem find_leg {s : SvmState} {base mid target start : UInt64}
    (targetLt : target.toNat < 8) (startLe : start.toNat ≤ target.toNat)
    (matchTarget : Core.Kernels.Specs.LegMatch s base mid target)
    (skip : ∀ j : UInt64, start.toNat ≤ j.toNat → j.toNat < target.toNat →
      ¬ Core.Kernels.Specs.LegMatch s base mid j) :
    Core.Kernels.findLegLoop base mid start s = .ok target s := by
  induction start using Core.Kernels.findLegLoop.induct base with
  | case1 x h =>
    have := UInt64.le_iff_toNat_le.mp h
    change 8 ≤ x.toNat at this
    omega
  | case2 x h ih =>
    rw [Core.Kernels.findLegLoop, dite_eq_right h]
    refine bind_step ((Leg.get_active_ok_iff ..).mpr ⟨rfl, rfl⟩) ?_
    by_cases hx : x = target
    · subst hx
      rw [ite_eq_left (bne_iff_ne.mpr matchTarget.1)]
      refine bind_step ((Leg.get_marketId_ok_iff ..).mpr ⟨rfl, rfl⟩) ?_
      rw [ite_eq_left (beq_iff_eq.mpr matchTarget.2)]
      rfl
    have lt : x.toNat < target.toNat := Nat.lt_of_le_of_ne startLe fun e => hx (UInt64.toNat_inj.mp e)
    have add : (x + 1).toNat = x.toNat + 1 := u64_add_toNat_noWrap (show x.toNat + 1 < 2 ^ 64 by omega)
    have next := ih (by omega) fun j lo hi => skip j (by omega) hi
    split
    · refine bind_step ((Leg.get_marketId_ok_iff ..).mpr ⟨rfl, rfl⟩) ?_
      rw [ite_eq_right fun e => skip x (Nat.le_refl _) lt ⟨bne_iff_ne.mp ‹_›, beq_iff_eq.mp e⟩]
      exact next
    · exact next

theorem find_leg_from_slots {s : SvmState} {p mid idx : UInt64} {data : ByteArray}
    (idxLt : idx.toNat < 8)
    (read : ∀ j : UInt64, j.toNat < 8 →
      portfolioLayout.readSlot s p j = portfolioLayout.readSlotBytes data j.toNat)
    (first : ∀ j < idx.toNat, let l := portfolioLayout.readSlotBytes data j
      l.active = 0 ∨ l.marketId ≠ mid)
    (target : let l := portfolioLayout.readSlotBytes data idx.toNat
      l.active ≠ 0 ∧ l.marketId = mid) :
    Core.Kernels.findLegLoop p mid 0 s = .ok idx s := by
  apply find_leg idxLt (Nat.zero_le _)
  · change (portfolioLayout.readSlot s p idx).active ≠ 0 ∧ (portfolioLayout.readSlot s p idx).marketId = mid
    rwa [read idx idxLt]
  · intro j _ hj hit
    have view := read j (by omega)
    rcases first j.toNat hj with empty | other
    · exact hit.1 ((congrArg Leg.active view).trans empty)
    · exact other ((congrArg Leg.marketId view).symm.trans hit.2)

theorem leg_read_of_frame {s t : SvmState} {f idx : Ptr}
    (span : SpanValid f portfolioLayout.totalSize) (hi : idx.toNat < 8)
    (frame : MemStackOr s t (fun _ => False)) :
    portfolioLayout.readSlot t f idx = portfolioLayout.readSlot s f idx :=
  Leg.read_eq_of_memStackOr
    (portfolioLayout.slot_spanValid (portfolioLayout.frame_of_spanValid span) hi) frame (by simp)

def probeMetas (dexKey mktKey pflKey : Pubkey) : List TxAccMeta :=
  [⟨dexKey, true⟩, ⟨mktKey, true⟩, ⟨pflKey, true⟩]

def probeIx : ByteArray := ⟨#[IxOp.refreshLeg, 2]⟩

theorem dexMarketPortfolio_unpack {c : Chain} {metas : List TxAccMeta} {ix : ByteArray} {pid : Pubkey}
    (b : TxSlotBundle c metas [] ix pid 3) (ndD : b.nonDup 0 = true) (ndM : b.nonDup 1 = true)
    (ndF : b.nonDup 2 = true) :
    Core.TradeAndLiqOps.DexMarketPortfolioAccs.unpack ACC_MEM_LO b.sPre =
      .ok (b.slotPtr 0, b.slotPtr 1, b.slotPtr 2,
        (⟨afterAccsPtr ACC_MEM_LO b.specs + 8, UInt64.ofNat ix.size⟩ : LeanSVM.ByteSlice),
        b.progIdPtr) b.sPre := by
  unfold Core.TradeAndLiqOps.DexMarketPortfolioAccs.unpack
  refine bind_step (fwd_unpack3 b _ (by decide) (fun j _ => by
    have cases' : j = 0 ∨ j = 1 ∨ j = 2 := by
      have h := j.isLt
      simp only [← Fin.val_inj]
      change j.val = 0 ∨ j.val = 1 ∨ j.val = 2
      omega
    rcases cases' with rfl | rfl | rfl <;> assumption)).run rfl

/-- A loss greater than PnL, free capital and isolated margin stamps an open
leg's bankruptcy mark and refresh slot. The checked sums fit by the loss bound. -/
theorem op10_probeBankrupt_constructive
    (c : Chain) (pid dexKey mktKey pflKey : Pubkey) (d m f : ChainAcct)
    (bounds : AgaveTxBounds c (probeMetas dexKey mktKey pflKey) [] probeIx)
    (distinct : [dexKey, mktKey, pflKey].Nodup)
    (hd : c.accts dexKey = some d) (hm : c.accts mktKey = some m)
    (hf : c.accts pflKey = some f)
    (owner : d.owner = pid ∧ m.owner = pid ∧ f.owner = pid)
    (size : d.data.size = Dex.size.toNat ∧ m.data.size = Market.size.toNat ∧
      f.data.size = portfolioLayout.totalSize.toNat)
    (magic : (Dex.readBytes d.data).magic = MAGIC_DEX ∧
      (Market.readBytes m.data).magic = MAGIC_MARKET ∧
      (PortfolioHeader.readBytes f.data).magic = MAGIC_PORTFOLIO)
    (linked : (Market.readBytes m.data).dex = dexKey ∧ (PortfolioHeader.readBytes f.data).dex = dexKey)
    (live : (Market.readBytes m.data).status = STATUS_ACTIVE ∨
      (Market.readBytes m.data).status = STATUS_WINDDOWN)
    (idx : UInt64) (idxLt : idx.toNat < 8)
    (first : ∀ j < idx.toNat, let l := portfolioLayout.readSlotBytes f.data j
      l.active = 0 ∨ l.marketId ≠ (Market.readBytes m.data).marketId)
    (target : let l := portfolioLayout.readSlotBytes f.data idx.toNat
      l.active ≠ 0 ∧ l.marketId = (Market.readBytes m.data).marketId ∧ l.market = mktKey ∧
        l.side ≠ SIDE_FLAT ∧ 0 < l.rawBasis)
    (loss : let l := portfolioLayout.readSlotBytes f.data idx.toNat
      let r := Market.readBytes m.data
      let k := if l.side == SIDE_LONG then r.kLong else r.kShort
      k < l.entryK ∧
        l.posPnl.toNat + (PortfolioHeader.readBytes f.data).capital.toNat + l.lockedMm.toNat <
          min (2 ^ 64 - 1) ((l.rawBasis.toNat * (l.entryK - k).toNat +
            (POS_SCALE * K_SCALE).toNat - 1) / (POS_SCALE * K_SCALE).toNat)) :
    ∃ t f',
      Core.dispatch ACC_MEM_LO (serializeTx c (probeMetas dexKey mktKey pflKey) [] probeIx pid) =
        .ok () t ∧
      (commitTx c (probeMetas dexKey mktKey pflKey) [] t).accts pflKey = some f' ∧
      portfolioLayout.readSlotBytes f'.data idx.toNat =
        { portfolioLayout.readSlotBytes f.data idx.toNat with
          bankruptMark := 1, lastRefreshSlot := c.slot } := by
  let metas := probeMetas dexKey mktKey pflKey
  let b : TxSlotBundle c metas [] probeIx pid 3 :=
    mkStrictBundle bounds (by simp [metas, probeMetas]) (fun j =>
      txAccSpecs_all_nonDup_of_nodup c metas [] (by simpa only [metas, probeMetas, List.map_cons,
        List.map_nil] using distinct) j.val j.isLt)
  let mp := b.dataPtr (1 : Fin 3).val
  let fp := b.dataPtr (2 : Fin 3).val
  let L := portfolioLayout.readSlotBytes f.data idx.toNat
  let M := Market.readBytes m.data
  let H := PortfolioHeader.readBytes f.data
  let lp := Core.Kernels.legPtrAt fp idx
  have ndD : b.nonDup 0 = true := rfl
  have ndM : b.nonDup 1 = true := rfl
  have ndF : b.nonDup 2 = true := rfl
  have getM : c.accts (b.key 1) = some m := hm
  have getF : c.accts (b.key 2) = some f := hf
  have wD : metaIsWritable metas (b.key 0) = true := ChainLiveness.metaIsWritable_of_getElem _ _ rfl
  have wM : metaIsWritable metas (b.key 1) = true := ChainLiveness.metaIsWritable_of_getElem _ _ rfl
  have wF : metaIsWritable metas (b.key 2) = true := ChainLiveness.metaIsWritable_of_getElem _ _ rfl
  have ownD := owned_magic b (i := 0) ndD hd owner.1 size.1 (by decide) magic.1 (err := PErr.invalidMagic)
  have ownM := owned_magic b (i := 1) ndM getM owner.2.1 size.2.1 (by decide) magic.2.1 (err := PErr.invalidMagic)
  have ownF := owned_magic b (i := 2) ndF getF owner.2.2 size.2.2 (by decide) magic.2.2 (err := PErr.invalidMagic)
  obtain ⟨_, _, _, _, _, _, mspan⟩ := b.lift_checkOwnedMagic ndM (by decide) ownM
  obtain ⟨_, _, _, _, _, _, fspan⟩ := b.lift_checkOwnedMagic ndF (by decide) ownF
  have fs : portfolioLayout.totalSize.toNat ≤ (b.acct 2).data.size := by
    simp only [slot_acct b getF, size.2.2, Nat.le_refl]
  have preM := Market.readBytes_eq_read_pre b ndM (by simp only [slot_acct b getM, size.2.1, Nat.le_refl])
  rw [slot_acct b getM] at preM
  obtain ⟨preF, preLeg, _⟩ := portfolioLayout.readBytes_pre b ndF fs
  rw [slot_acct b getF] at preF preLeg
  change H = PortfolioHeader.read b.sPre fp at preF
  obtain ⟨clk, clock, clockFrame, sp⟩ := clock_sample b
  have market : Market.read clk mp = M := (Market.read_eq_of_memStackOr mspan clockFrame (by simp)).trans preM.symm
  have port : PortfolioHeader.read clk fp = H :=
    (PortfolioHeader.read_eq_of_memStackOr (portfolioLayout.frame_of_spanValid fspan).hdr_spanValid
      clockFrame (by simp)).trans preF.symm
  have leg (j : UInt64) (hj : j.toNat < 8) :
      portfolioLayout.readSlot clk fp j = portfolioLayout.readSlotBytes f.data j.toNat := by
    rw [leg_read_of_frame fspan hj clockFrame]
    simpa only [UInt64.ofNat_toNat] using (preLeg j.toNat hj).symm
  have legI : Leg.read clk lp = L := leg idx idxLt
  have room : MathSpecs.StackRoom clk 8 := show 8 ≤ clk.stackSp.toNat ∧ _ from sp ▸ by decide
  let k := if L.side == SIDE_LONG then M.kLong else M.kShort
  obtain ⟨lossV, ls, runLoss, hLoss, lossFrame⟩ :=
    ceil_sat_run (a := L.rawBasis) (b := L.entryK - k) (d := POS_SCALE * K_SCALE) (by decide) room
  have legL : Leg.read ls lp = L := (leg_read_of_frame fspan idxLt lossFrame).trans legI
  have portL : PortfolioHeader.read ls fp = H := (PortfolioHeader.read_eq_of_memStackOr
    (portfolioLayout.frame_of_spanValid fspan).hdr_spanValid lossFrame (by simp)).trans port
  have available : L.posPnl.toNat + H.capital.toNat + L.lockedMm.toNat < lossV.toNat := hLoss.symm ▸ loss.2
  have enough1 : L.posPnl.toNat + H.capital.toNat < 2 ^ 64 :=
    Nat.lt_of_le_of_lt (Nat.le_add_right _ _) (Nat.lt_trans available lossV.toNat_lt)
  have sum1 : (L.posPnl + H.capital).toNat = L.posPnl.toNat + H.capital.toNat := u64_add_toNat_noWrap enough1
  have enough2 : (L.posPnl + H.capital).toNat + L.lockedMm.toNat < 2 ^ 64 := by
    rw [sum1]
    exact Nat.lt_trans available lossV.toNat_lt
  have greater : L.posPnl + H.capital + L.lockedMm < lossV := by
    rw [UInt64.lt_iff_toNat_lt, u64_add_toNat_noWrap enough2, sum1]
    exact available
  have dexKeyRead := b.lift_read_keyPtr (i := 0) ndD
  have mkey := b.lift_read_keyPtr (i := 1) ndM
  have mkeyClock : readPubkey clk (AccountView.keyPtr (b.slotPtr 1)) = mktKey := by
    have eq := clockFrame.readPubkey_outside (b.keyPtr_spanValid (i := 1) ndM) (off := 0) (by decide) (by simp)
    rw [u64_add_0] at eq
    exact eq.trans mkey
  have opt : loadU8 (ixSlice b).ptr 1 clk = .ok 2 clk := by
    have pre := LeanSVM.Verify.ChainLiveness.serializeTx_ix_readU8 c metas [] probeIx pid bounds 1 (by decide)
    have fit : (1 : UInt64).toNat + 1 ≤ b.ixSlice.len.toNat := by
      rw [b.ixSlice_len_toNat]
      decide
    exact (loadU8_ok_iff ..).mpr ⟨((clockFrame.readU8_outside b.ixSpanValid fit (by simp)).trans pre).symm, rfl⟩
  have kL (hs : (L.side == SIDE_LONG) = true) : Market.get_kLong mp clk = .ok k clk :=
    (Market.get_kLong_ok_iff ..).mpr ⟨(ite_eq_left hs : k = _).trans (congrArg Market.kLong market.symm), rfl⟩
  have kS (hs : ¬(L.side == SIDE_LONG) = true) : Market.get_kShort mp clk = .ok k clk :=
    (Market.get_kShort_ok_iff ..).mpr ⟨(ite_eq_right hs : k = _).trans (congrArg Market.kShort market.symm), rfl⟩
  have hrun : Core.TradeAndLiqOps.handleRefreshLeg ACC_MEM_LO b.sPre =
      .ok () ((ls.writeU8 (lp + Leg.bankruptMarkOff) 1).writeU64 (lp + Leg.lastRefreshSlotOff) c.slot) := by
    unfold Core.TradeAndLiqOps.handleRefreshLeg
    refine bind_step (dexMarketPortfolio_unpack b ndD ndM ndF) ?_
    dsimp only
    refine bind_step (bind_step (writable b (i := 0) ndD wD) (bind_step (writable b (i := 1) ndM wM)
      (bind_step (writable b (i := 2) ndF wF) (bind_step ownD (bind_step ownM ownF))))) ?_
    refine bind_step ((Market.require_dex_ok_iff ..).mpr ⟨(congrArg Market.dex preM).symm.trans
      (linked.1.trans dexKeyRead.symm), rfl⟩) ?_
    refine bind_step ((PortfolioHeader.require_dex_ok_iff ..).mpr ⟨(congrArg PortfolioHeader.dex preF).symm.trans
      (linked.2.trans dexKeyRead.symm), rfl⟩) ?_
    refine bind_step ((Market.get_status_ok_iff ..).mpr ⟨congrArg Market.status preM, rfl⟩) ?_
    refine bind_step (guard ((Bool.or_eq_true _ _).mpr (live.imp beq_iff_eq.mpr beq_iff_eq.mpr))) (bind_step clock ?_)
    refine bind_step ((Market.get_marketId_ok_iff ..).mpr ⟨congrArg Market.marketId market.symm, rfl⟩)
      (bind_step (find_leg_from_slots idxLt leg first ⟨target.1, target.2.1⟩)
        (bind_step (guard (decide_eq_true (UInt64.lt_iff_toNat_lt.mpr idxLt))) ?_))
    refine bind_step ((Leg.require_market_ok_iff ..).mpr
      ⟨(congrArg Leg.market legI).trans (target.2.2.1.trans mkeyClock.symm), rfl⟩) ?_
    rw [ite_eq_left (show UInt64.ofNat probeIx.size ≥ 2 by decide)]
    refine bind_step opt (bind_step ((Leg.get_side_ok_iff ..).mpr ⟨congrArg Leg.side legI.symm, rfl⟩) ?_)
    refine bind_step ((Leg.get_rawBasis_ok_iff ..).mpr ⟨congrArg Leg.rawBasis legI.symm, rfl⟩) ?_
    refine bind_step (guard ((Bool.and_eq_true _ _).mpr
      ⟨bne_iff_ne.mpr target.2.2.2.1, decide_eq_true target.2.2.2.2⟩)) ?_
    by_cases hs : (L.side == SIDE_LONG) = true
    all_goals first | rw [ite_eq_left hs] | rw [ite_eq_right hs]
    all_goals first
      | refine bind_step (kL hs) ?_
      | refine bind_step (kS hs) ?_
    all_goals
      refine bind_step ((Leg.get_entryK_ok_iff ..).mpr ⟨congrArg Leg.entryK legI.symm, rfl⟩) ?_
      refine bind_step (guard (decide_eq_true loss.1)) (bind_step runLoss ?_)
      refine bind_step ((Leg.get_posPnl_ok_iff ..).mpr ⟨congrArg Leg.posPnl legL.symm, rfl⟩) ?_
      refine bind_step ((PortfolioHeader.get_capital_ok_iff ..).mpr
        ⟨congrArg PortfolioHeader.capital portL.symm, rfl⟩) ?_
      refine bind_step (checkedAdd64_succeeds L.posPnl H.capital ls enough1) ?_
      refine bind_step ((Leg.get_lockedMm_ok_iff ..).mpr ⟨congrArg Leg.lockedMm legL.symm, rfl⟩) ?_
      exact bind_step (checkedAdd64_succeeds _ _ ls enough2) (bind_step (guard (decide_eq_true greater)) rfl)
  have span := portfolioLayout.slot_spanValid (portfolioLayout.frame_of_spanValid fspan) idxLt
  have mark : Leg.set_bankruptMark lp 1 ls = .ok () (ls.writeU8 (lp + Leg.bankruptMarkOff) 1) := rfl
  obtain ⟨readMark, writeMark⟩ := Leg.read_after_set_bankruptMark _ _ _ _ span mark
  obtain ⟨readStamp, writeStamp⟩ := Leg.read_after_set_lastRefreshSlot _ _ _ _ span rfl
  have writeFrame : MemStackOr b.sPre _ (b.inDirtyDataSlots [2]) :=
    ((clockFrame.trans_same lossFrame).weaken (fun _ h => h.elim)).trans_same
      ((portfolioLayout.memStackOr_of_slotWrite (portfolioLayout.frame_of_spanValid fspan) idxLt
        (fun _ hg => List.mem_singleton.mp hg ▸ (by decide)) writeMark).trans_same
          (portfolioLayout.memStackOr_of_slotWrite (portfolioLayout.frame_of_spanValid fspan) idxLt
            (fun _ hg => List.mem_singleton.mp hg ▸ (by decide)) writeStamp) |>.weaken fun x hx =>
        ⟨2, by decide, ndF, by
          simp only [inSpan, inSpanNat] at hx ⊢
          omega⟩)
  obtain ⟨f', found, _, _, _, _, read, _⟩ :=
    portfolioLayout.readBytes_commitTx b rfl writeFrame ndF getF (Nat.le_of_eq size.2.2.symm) wF
  refine ⟨_, f', (route_serialized bounds (by decide)).trans hrun, found, ?_⟩
  rw [read idx.toNat idxLt, UInt64.ofNat_toNat]
  change Leg.read _ (portfolioLayout.slotPtr fp idx) = _
  rw [readStamp, readMark, show Leg.read ls (portfolioLayout.slotPtr fp idx) = L from legL]

/-- The active-market leg-close kernel requires zero side OI. Op 13 passes the
market's entry status to this kernel, independently of the bankruptcy mark. -/
theorem clearDeadLeg_active_side_requires_zero_oi
    (s t : SvmState) (m oiOff rawOff adlOff raw : UInt64)
    (run : Core.Kernels.closeSingleLegSide m oiOff rawOff adlOff raw false s = .ok () t) :
    s.readU64 (m + oiOff) = 0 := by
  unfold Core.Kernels.closeSingleLegSide at run
  change (loadU64 m oiOff >>= _) s = .ok () t at run
  svm_symexec run 4
  first
  | assumption
  | exact beq_iff_eq.mp (by assumption)

/-- A successful Op 0 requires a preallocated DEX account. In particular an
account database with every account absent cannot take a successful first
InitDex step in an Op 0 → Op 2 → tick → Op 14 trace. -/
theorem initDex_requires_preallocated_account
    {c : Chain} {pid : Pubkey} {metas : List TxAccMeta} {signers : List Pubkey}
    {ix : ByteArray} {t : SvmState} (bounds : AgaveTxBounds c metas signers ix)
    (hlen : 0 < ix.size) (opcode : byteArrayRead ix 0 = IxOp.initDex)
    (run : Core.dispatch ACC_MEM_LO (serializeTx c metas signers ix pid) = .ok () t) :
    ∃ key a, c.accts key = some a ∧ a.owner = pid ∧ a.data.size = Dex.size.toNat := by
  rw [route_serialized bounds hlen, opcode] at run
  change Core.SimpleOps.handleInitDex ACC_MEM_LO (serializeTx c metas signers ix pid) =
    .ok () t at run
  unfold Core.SimpleOps.handleInitDex at run
  obtain ⟨⟨_, _, _, _, _, _, _, _⟩, _, parse, run⟩ := (bind_ok_iff ..).mp run
  obtain ⟨rfl, b, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ :=
    Lifecycle.InitDexAccs.unpack_sound bounds parse
  have run := (bind_require_ok run).2
  obtain ⟨⟨⟩, _, signer, run⟩ := (bind_ok_iff ..).mp run
  obtain ⟨_, rfl⟩ := b.tx.lift_checkSigner (b.allNonDup ⟨1, by decide⟩) signer
  obtain ⟨_, run⟩ := bind_pureM_unit_ok (PureM.requireWritable _ _) run
  obtain ⟨_, _, run⟩ := bind_pureM_ok (PureM.isSigner _) run
  have run := (bind_require_ok run).2
  obtain ⟨⟨⟩, checked, check, _⟩ := (bind_ok_iff ..).mp run
  change (do
    AccountView.requireWritable b.dexPtr
    checkOwned b.dexPtr b.tx.progIdPtr Dex.size
    checkUninitErr b.dexPtr) b.tx.sPre = .ok () checked at check
  obtain ⟨_, check⟩ := bind_pureM_unit_ok (PureM.requireWritable _ _) check
  obtain ⟨⟨⟩, _, owned, _⟩ := (bind_ok_iff ..).mp check
  obtain ⟨_, a, hget, owner, size, _⟩ := b.tx.lift_checkOwned (b.allNonDup 0) (by decide) owned
  exact ⟨b.dexKey, a, hget, owner, size⟩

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

theorem op17_freeLeg_total (p i : UInt64) (s : SvmState) :
    ∃ s', Core.Kernels.freeLegIfEmpty p i s = .ok () s' := by
  by_cases hA : (s.readU8 (Core.Kernels.legPtrAt p i + Leg.activeOff) != 0) = true
  all_goals by_cases hE : (s.readU8 (Core.Kernels.legPtrAt p i + Leg.sideOff) == SIDE_FLAT &&
      s.readU64 (Core.Kernels.legPtrAt p i + Leg.rawBasisOff) == 0 &&
      s.readU64 (Core.Kernels.legPtrAt p i + Leg.posPnlOff) == 0 &&
      s.readU64 (Core.Kernels.legPtrAt p i + Leg.lockedMmOff) == 0) = true
  all_goals
    obtain ⟨_, t, run, -⟩ : ExecOk (Core.Kernels.freeLegIfEmpty p i) s (fun _ _ => True) := by
      svm_fwd using [zero_words_total]
    exact ⟨t, run⟩

theorem op17_sub_ok {ptr off delta err : UInt64} {s : SvmState}
    (h : delta.toNat ≤ (s.readU64 (ptr + off)).toNat) :
    ∃ r s', subU64At ptr off delta err s = .ok r s' :=
  ⟨_, _, (subU64At_ok_iff ptr off delta err _ s _).mpr
    ⟨h, rfl, UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr h), rfl⟩⟩

theorem op17_add_ok {ptr off delta err : UInt64} {s : SvmState}
    (h : (s.readU64 (ptr + off)).toNat + delta.toNat < 2 ^ 64) :
    ∃ r s', addU64AtErr ptr off delta err s = .ok r s' :=
  ⟨_, _, (addU64AtErr_ok_iff ptr off delta err _ s _).mpr
    ⟨h, rfl, (UInt64.toNat_add _ _).trans (Nat.mod_eq_of_lt h), rfl⟩⟩

open Core.Kernels.Specs in
theorem op17_pay_if {d m p lp : Ptr} (f : Frame d m p lp) {s0 s : SvmState}
    {D : Dex} {M : Market} {H : PortfolioHeader} {L : Leg}
    (c : Ctx s0 s d m p lp D M H L) (pay : UInt64)
    (hRP : pay.toNat ≤ M.realizedPool.toNat) (hRes : pay.toNat ≤ D.totalResidual.toNat)
    (hCap : H.capital.toNat + pay.toNat < 2 ^ 64)
    (hTC : D.totalCapital.toNat + pay.toNat < 2 ^ 64) :
    ∃ (s4 : SvmState) (D' : Dex) (M' : Market) (H' : PortfolioHeader),
      Ctx s0 s4 d m p lp D' M' H' L ∧
      D' = { D with totalResidual := D.totalResidual - pay, totalCapital := D.totalCapital + pay } ∧
      M' = { M with realizedPool := M.realizedPool - pay } ∧
      H' = { H with capital := H.capital + pay } ∧
      ∀ {β : Type} (k : SolanaM β) {r : β} {s' : SvmState},
        k s4 = .ok r s' → (if pay > 0 then (do
          let _ ← Market.sub_realizedPool m pay
          let _ ← Dex.sub_totalResidual d pay
          let _ ← PortfolioHeader.add_capital p pay
          let _ ← Dex.add_totalCapital d pay
          k) else k) s = .ok r s' := by
  by_cases hp : pay > 0
  · obtain ⟨r1, s1, h1⟩ := op17_sub_ok (err := Err.arithmeticOverflow) (ptr := m) (off := Market.realizedPoolOff)
      (c.rm ▸ hRP : pay.toNat ≤ (Market.read s m).realizedPool.toNat)
    obtain ⟨rd1, -, -, -, w1⟩ := Market.read_after_sub_realizedPool _ _ _ _ _ _ f.vm h1
    rw [c.rm] at rd1
    have c1 := c.wM f (by decide) (by decide) rd1 w1
    obtain ⟨r2, s2, h2⟩ := op17_sub_ok (err := Err.arithmeticOverflow) (ptr := d) (off := Dex.totalResidualOff)
      (c1.rd ▸ hRes : pay.toNat ≤ (Dex.read s1 d).totalResidual.toNat)
    obtain ⟨rd2, -, -, -, w2⟩ := Dex.read_after_sub_totalResidual _ _ _ _ _ _ f.vd h2
    rw [c1.rd] at rd2
    have c2 := c1.wD f (by decide) (by decide) rd2 w2
    obtain ⟨r3, s3, h3⟩ := op17_add_ok (err := Err.arithmeticOverflow) (ptr := p) (off := PortfolioHeader.capitalOff)
      (c2.rh ▸ hCap : (PortfolioHeader.read s2 p).capital.toNat + pay.toNat < 2 ^ 64)
    obtain ⟨rd3, -, -, -, w3⟩ := PortfolioHeader.read_after_add_capital _ _ _ _ _ f.vp h3
    rw [c2.rh] at rd3
    have c3 := c2.wH f (by decide) (by decide) rd3 w3
    obtain ⟨r4, s4, h4⟩ := op17_add_ok (err := Err.arithmeticOverflow) (ptr := d) (off := Dex.totalCapitalOff)
      (c3.rd ▸ hTC : (Dex.read s3 d).totalCapital.toNat + pay.toNat < 2 ^ 64)
    obtain ⟨rd4, -, -, -, w4⟩ := Dex.read_after_add_totalCapital _ _ _ _ _ f.vd h4
    rw [c3.rd] at rd4
    exact ⟨s4, _, _, _, c3.wD f (by decide) (by decide) rd4 w4, rfl, rfl, rfl, @fun _ k _ _ hk => by
      rw [ite_eq_left hp]
      exact bind_step h1 (bind_step h2 (bind_step h3 (bind_step h4 hk)))⟩
  · have hz : pay = 0 := u64_eq_zero_of_not_pos hp
    subst hz
    refine ⟨s, D, M, H, c, ?_, ?_, ?_, @fun _ k _ _ hk => by
      rw [ite_eq_right hp]
      exact hk⟩
    all_goals simp

open Core.Kernels.Specs in
def Op17Wall (d m p lp : Ptr) (x : Ptr) : Prop :=
  inSpan d Dex.size x ∨ inSpan m Market.size x ∨ inSpan p PortfolioHeader.size x ∨
    inSpan lp Leg.size x

open Core.Kernels.Specs in
theorem op17_wall_of_ctx {d m p lp : Ptr} (f : Frame d m p lp) {s0 s : SvmState}
    {D : Dex} {M : Market} {H : PortfolioHeader} {L : Leg}
    (c : Ctx s0 s d m p lp D M H L) : MemStackOr s0 s (Op17Wall d m p lp) :=
  c.w.weaken fun _ h => h.imp (inFieldSpans_inSpan f.vd (by decide)) <| Or.imp (inFieldSpans_inSpan f.vm (by decide)) <|
    Or.imp (inFieldSpans_inSpan f.vp (by decide)) (inFieldSpans_inSpan f.vl (by decide))

open Core.Kernels.Specs in
theorem op17_other_leg {d m p : Ptr} {i j : UInt64} {s t : SvmState}
    (pf : PFrame d m p) (hi : i.toNat < 8) (hj : j.toNat < 8) (hne : j ≠ i)
    (wall : MemStackOr s t (Op17Wall d m p (Core.Kernels.legPtrAt p i))) :
    Leg.read t (Core.Kernels.legPtrAt p j) = Leg.read s (Core.Kernels.legPtrAt p j) :=
  Leg.read_eq_of_memStackOr (pf.leg hj).vl wall fun _ hx hW =>
    hW.elim (not_inSpan_of_spansDisjoint (pf.leg hj).dl hx) fun h => h.elim (not_inSpan_of_spansDisjoint
      (pf.leg hj).ml hx) fun h => h.elim (not_inSpan_of_spansDisjoint (pf.leg hj).pl hx)
        (not_inSpan_of_spansDisjoint (Core.Kernels.Specs.legs_disj pf hi hj (Ne.symm hne)) hx)

open Core.Kernels.Specs in
theorem op17_before_sweep {d m p : Ptr} {i : UInt64} (pf : PFrame d m p) (hi : i.toNat < 8)
    {s : SvmState} (pay posPnl : UInt64) (hpos : 0 < posPnl.toNat)
    (hRP : pay.toNat ≤ (Market.read s m).realizedPool.toNat)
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
        if posPnl > 0 then
          let _ ← Market.sub_totalPosPnl m posPnl
        Leg.set_posPnl (Core.Kernels.legPtrAt p i) 0
        Core.Kernels.freeLegIfEmpty p i
        finish) s = .ok () t) ∧
      Dex.read post d = { Dex.read s d with
        totalResidual := (Dex.read s d).totalResidual - pay
        totalCapital := (Dex.read s d).totalCapital + pay } ∧
      Market.read post m = { Market.read s m with
        realizedPool := (Market.read s m).realizedPool - pay
        totalPosPnl := (Market.read s m).totalPosPnl - posPnl } ∧
      PortfolioHeader.read post p = { PortfolioHeader.read s p with
        capital := (PortfolioHeader.read s p).capital + pay } ∧
      Leg.read post (Core.Kernels.legPtrAt p i) =
        (if (Leg.read s (Core.Kernels.legPtrAt p i)).lockedMm = 0 then Core.Kernels.Specs.zeroLeg
          else { Leg.read s (Core.Kernels.legPtrAt p i) with posPnl := 0 }) ∧
      (∀ j : UInt64, j.toNat < 8 → j ≠ i →
        Leg.read post (Core.Kernels.legPtrAt p j) = Leg.read s (Core.Kernels.legPtrAt p j)) ∧
      MemStackOr s post (Op17Wall d m p (Core.Kernels.legPtrAt p i)) := by
  have f := pf.leg hi
  obtain ⟨s4, D', M', H', c4, hD', hM', hH', hk⟩ := op17_pay_if f Ctx.init pay hRP hRes hCap hTC
  obtain ⟨r5, s5, h5⟩ := op17_sub_ok (err := Err.arithmeticOverflow) (ptr := m) (off := Market.totalPosPnlOff)
    (s := s4) (show posPnl.toNat ≤ (Market.read s4 m).totalPosPnl.toNat by rwa [c4.rm, hM'])
  obtain ⟨rd5, -, -, -, w5⟩ := Market.read_after_sub_totalPosPnl _ _ _ _ _ _ f.vm h5
  rw [c4.rm] at rd5
  have c5 := c4.wM f (by decide) (by decide) rd5 w5
  have h6 : Leg.set_posPnl (Core.Kernels.legPtrAt p i) 0 s5 = .ok ()
      (s5.writeU64 (Core.Kernels.legPtrAt p i + Leg.posPnlOff) 0) := rfl
  obtain ⟨hr6, w6⟩ := Leg.read_after_set_posPnl _ _ _ _ f.vl h6
  rw [c5.rl] at hr6
  have c6 := c5.wL f (by decide) (by decide) hr6 w6
  obtain ⟨s7, h7⟩ := op17_freeLeg_total p i (s5.writeU64 (Core.Kernels.legPtrAt p i + Leg.posPnlOff) 0)
  obtain ⟨w7, z7, nz7, o7, hh7, dd7, mm7⟩ := Core.Kernels.Specs.freeLegIfEmpty_spec pf i hi _ s7 h7
  have wall6 := op17_wall_of_ctx f c6
  refine ⟨s7, fun _ _ run => hk _ ?_, ?_, ?_, ?_, ?_, ?_,
    wall6.trans_same (MemStackOr.weaken (fun _ ⟨g, hg, hx⟩ => ?_) w7)⟩
  · rw [ite_eq_left (Core.Kernels.Specs.u64_pos_iff.mpr hpos)]
    exact bind_step h5 (bind_step h6 (bind_step h7 run))
  · rw [dd7, c6.rd, hD']
  · rw [mm7, c6.rm, hM']
  · rw [hh7, c6.rh, hH']
  · by_cases hl : (Leg.read s (Core.Kernels.legPtrAt p i)).lockedMm = 0
    · rw [ite_eq_left hl]
      refine z7 ⟨?_, ?_, ?_, ?_, ?_⟩ <;> rw [c6.rl] <;> first | assumption | done
    · rw [ite_eq_right hl, nz7 fun h => hl ((congrArg Leg.lockedMm c6.rl).symm.trans h.2.2.2.2), c6.rl]
  · intro j hj hne
    rw [o7 j hj hne]
    exact op17_other_leg pf hi hj hne wall6
  · cases List.mem_singleton.mp hg
    exact Or.inr (Or.inr (Or.inr (by simpa only [inFieldSpan, u64_add_0] using hx)))

def op17Metas (dexKey mktKey pflKey : Pubkey) : List TxAccMeta :=
  [⟨dexKey, true⟩, ⟨mktKey, true⟩, ⟨pflKey, true⟩]

def op17Ix : ByteArray := ⟨#[IxOp.claimResolved]⟩

theorem op17_leg_in_total {fp : Ptr} {idx x : UInt64} (hf : portfolioLayout.frame fp)
    (hi : idx.toNat < 8)
    (hx : inSpan (Core.Kernels.legPtrAt fp idx) Leg.size x) :
    inSpan fp portfolioLayout.totalSize x := by
  have hBH : (portfolioLayout.arrBase fp).toNat = fp.toNat + portfolioLayout.hdr.size.toNat := by
    have := hf.noWrap
    unfold TypedStructArray.arrBase
    exact u64_add_toNat_noWrap (by omega)
  have hTot := portfolioLayout.totalSize_toNat
  have hMul : (portfolioLayout.count * portfolioLayout.stride).toNat =
      portfolioLayout.count.toNat * portfolioLayout.stride.toNat :=
    (portfolioLayout.tailFrame hf).totalBytes_toNat
  have hxA := (portfolioLayout.tailFrame hf).inSpan_slotAddr_sub hi (by
    change inSpan (portfolioLayout.slotPtr fp idx) portfolioLayout.stride x at hx
    rwa [portfolioLayout.slotPtr_eq_slotAddr] at hx)
  unfold inSpan at hxA ⊢
  rw [hBH, hMul] at hxA
  rw [hTot]
  exact ⟨by omega, by omega⟩

theorem op17_wall_slots {c : Chain} {metas : List TxAccMeta} {ix : ByteArray} {pid : Pubkey}
    (b : TxSlotBundle c metas [] ix pid 3) (ndD : b.nonDup 0 = true) (ndM : b.nonDup 1 = true)
    (ndF : b.nonDup 2 = true) (ds : Dex.size.toNat ≤ (b.acct 0).data.size)
    (ms : Market.size.toNat ≤ (b.acct 1).data.size)
    (fs : portfolioLayout.totalSize.toNat ≤ (b.acct 2).data.size) {idx : UInt64} (idxLt : idx.toNat < 8)
    (fspan : SpanValid (b.dataPtr 2) portfolioLayout.totalSize) {x : UInt64}
    (hx : Op17Wall (b.dataPtr 0) (b.dataPtr 1) (b.dataPtr 2)
      (Core.Kernels.legPtrAt (b.dataPtr 2) idx) x) : b.inDirtyDataSlots [0, 1, 2] x := by
  change dirtyData b [0, 1, 2] x
  have portfolioMem {w : UInt64} (fit : w.toNat ≤ portfolioLayout.totalSize.toNat)
      (inField : inSpan (b.dataPtr 2) w x) : dirtyData b [0, 1, 2] x :=
    in_dirtyData_base (i := 2) (by decide) ndF
      (Nat.le_trans fit (Nat.le_trans fs (Nat.le_add_right ..))) inField
  rcases hx with h | h | h | h
  · exact in_dirtyData_base (i := 0) (by decide) ndD (Nat.le_trans ds (Nat.le_add_right ..)) h
  · exact in_dirtyData_base (i := 1) (by decide) ndM (Nat.le_trans ms (Nat.le_add_right ..)) h
  · exact portfolioMem (by decide) h
  · exact portfolioMem (Nat.le_refl _) (op17_leg_in_total (portfolioLayout.frame_of_spanValid fspan) idxLt h)

/-- A resolved-market claim for a flat leg with positive PnL pays
`posPnl * resolvedNum / resolvedDen` into portfolio capital. -/
theorem op17_claimResolved_constructive
    (c : Chain) (pid dexKey mktKey pflKey : Pubkey) (d m f : ChainAcct)
    (bounds : AgaveTxBounds c (op17Metas dexKey mktKey pflKey) [] op17Ix)
    (distinct : [dexKey, mktKey, pflKey].Nodup)
    (hd : c.accts dexKey = some d) (hm : c.accts mktKey = some m)
    (hf : c.accts pflKey = some f)
    (owner : d.owner = pid ∧ m.owner = pid ∧ f.owner = pid)
    (size : d.data.size = Dex.size.toNat ∧ m.data.size = Market.size.toNat ∧
      f.data.size = portfolioLayout.totalSize.toNat)
    (magic : (Dex.readBytes d.data).magic = MAGIC_DEX ∧
      (Market.readBytes m.data).magic = MAGIC_MARKET ∧
      (PortfolioHeader.readBytes f.data).magic = MAGIC_PORTFOLIO)
    (linked : (Market.readBytes m.data).dex = dexKey ∧ (PortfolioHeader.readBytes f.data).dex = dexKey)
    (resolved : (Market.readBytes m.data).status = STATUS_RESOLVED)
    (idx : UInt64) (idxLt : idx.toNat < 8)
    (first : ∀ j < idx.toNat, let l := portfolioLayout.readSlotBytes f.data j
      l.active = 0 ∨ l.marketId ≠ (Market.readBytes m.data).marketId)
    (target : let l := portfolioLayout.readSlotBytes f.data idx.toNat
      l.active ≠ 0 ∧ l.marketId = (Market.readBytes m.data).marketId ∧ l.market = mktKey ∧
        l.side = SIDE_FLAT ∧ l.rawBasis = 0 ∧ 0 < l.posPnl.toNat)
    (den : (Market.readBytes m.data).resolvedDen ≠ 0)
    (payFits : (portfolioLayout.readSlotBytes f.data idx.toNat).posPnl.toNat *
        (Market.readBytes m.data).resolvedNum.toNat /
        (Market.readBytes m.data).resolvedDen.toNat < 2 ^ 64)
    (payPool : (portfolioLayout.readSlotBytes f.data idx.toNat).posPnl.toNat *
        (Market.readBytes m.data).resolvedNum.toNat /
        (Market.readBytes m.data).resolvedDen.toNat ≤ (Market.readBytes m.data).realizedPool.toNat)
    (payResidual : (portfolioLayout.readSlotBytes f.data idx.toNat).posPnl.toNat *
        (Market.readBytes m.data).resolvedNum.toNat /
        (Market.readBytes m.data).resolvedDen.toNat ≤ (Dex.readBytes d.data).totalResidual.toNat)
    (capFits : (PortfolioHeader.readBytes f.data).capital.toNat +
      (portfolioLayout.readSlotBytes f.data idx.toNat).posPnl.toNat *
        (Market.readBytes m.data).resolvedNum.toNat /
        (Market.readBytes m.data).resolvedDen.toNat < 2 ^ 64)
    (totalCapFits : (Dex.readBytes d.data).totalCapital.toNat +
      (portfolioLayout.readSlotBytes f.data idx.toNat).posPnl.toNat *
        (Market.readBytes m.data).resolvedNum.toNat /
        (Market.readBytes m.data).resolvedDen.toNat < 2 ^ 64)
    (pnlRemains : (portfolioLayout.readSlotBytes f.data idx.toNat).posPnl.toNat <
      (Market.readBytes m.data).totalPosPnl.toNat) :
    ∃ t,
      Core.dispatch ACC_MEM_LO (serializeTx c (op17Metas dexKey mktKey pflKey) [] op17Ix pid) =
        .ok () t ∧
      let post := commitTx c (op17Metas dexKey mktKey pflKey) [] t
      let pay : UInt64 := UInt64.ofNat ((portfolioLayout.readSlotBytes f.data idx.toNat).posPnl.toNat *
        (Market.readBytes m.data).resolvedNum.toNat / (Market.readBytes m.data).resolvedDen.toNat)
      (∃ d' m' f', post.accts dexKey = some d' ∧ post.accts mktKey = some m' ∧
        post.accts pflKey = some f' ∧
        d'.owner = pid ∧ m'.owner = pid ∧ f'.owner = pid ∧
        d'.data.size = d.data.size ∧ m'.data.size = m.data.size ∧ f'.data.size = f.data.size ∧
        Dex.readBytes d'.data = { Dex.readBytes d.data with
          totalResidual := (Dex.readBytes d.data).totalResidual - pay
          totalCapital := (Dex.readBytes d.data).totalCapital + pay } ∧
        Market.readBytes m'.data = { Market.readBytes m.data with
          realizedPool := (Market.readBytes m.data).realizedPool - pay
          totalPosPnl := (Market.readBytes m.data).totalPosPnl -
            (portfolioLayout.readSlotBytes f.data idx.toNat).posPnl } ∧
        PortfolioHeader.readBytes f'.data = { PortfolioHeader.readBytes f.data with
          capital := (PortfolioHeader.readBytes f.data).capital + pay } ∧
        portfolioLayout.readSlotBytes f'.data idx.toNat =
          (if (portfolioLayout.readSlotBytes f.data idx.toNat).lockedMm = 0
            then Core.Kernels.Specs.zeroLeg
            else { portfolioLayout.readSlotBytes f.data idx.toNat with posPnl := 0 }) ∧
        (∀ j, j < 8 → j ≠ idx.toNat →
          portfolioLayout.readSlotBytes f'.data j = portfolioLayout.readSlotBytes f.data j)) ∧
      ∀ key, key ≠ dexKey → key ≠ mktKey → key ≠ pflKey → post.accts key = c.accts key := by
  let metas := op17Metas dexKey mktKey pflKey
  let b : TxSlotBundle c metas [] op17Ix pid 3 :=
    mkStrictBundle bounds (by simp [metas, op17Metas]) (fun j =>
      txAccSpecs_all_nonDup_of_nodup c metas [] (by simpa only [metas, op17Metas, List.map_cons,
        List.map_nil] using distinct) j.val j.isLt)
  let dp := b.dataPtr (0 : Fin 3).val
  let mp := b.dataPtr (1 : Fin 3).val
  let fp := b.dataPtr (2 : Fin 3).val
  let L := portfolioLayout.readSlotBytes f.data idx.toNat
  let M := Market.readBytes m.data
  let H := PortfolioHeader.readBytes f.data
  have ndD : b.nonDup 0 = true := rfl
  have ndM : b.nonDup 1 = true := rfl
  have ndF : b.nonDup 2 = true := rfl
  have getD : c.accts (b.key 0) = some d := hd
  have getM : c.accts (b.key 1) = some m := hm
  have getF : c.accts (b.key 2) = some f := hf
  have wD : metaIsWritable metas (b.key 0) = true := ChainLiveness.metaIsWritable_of_getElem _ _ rfl
  have wM : metaIsWritable metas (b.key 1) = true := ChainLiveness.metaIsWritable_of_getElem _ _ rfl
  have wF : metaIsWritable metas (b.key 2) = true := ChainLiveness.metaIsWritable_of_getElem _ _ rfl
  have ownD := owned_magic b (i := 0) ndD getD owner.1 size.1 (by decide) magic.1 (err := PErr.invalidMagic)
  have ownM := owned_magic b (i := 1) ndM getM owner.2.1 size.2.1 (by decide) magic.2.1 (err := PErr.invalidMagic)
  have ownF := owned_magic b (i := 2) ndF getF owner.2.2 size.2.2 (by decide) magic.2.2 (err := PErr.invalidMagic)
  obtain ⟨_, _, _, _, _, _, dspan⟩ := b.lift_checkOwnedMagic ndD (by decide) ownD
  obtain ⟨_, _, _, _, _, _, mspan⟩ := b.lift_checkOwnedMagic ndM (by decide) ownM
  obtain ⟨_, _, _, _, _, _, fspan⟩ := b.lift_checkOwnedMagic ndF (by decide) ownF
  have ds : Dex.size.toNat ≤ (b.acct 0).data.size := by simp only [slot_acct b getD, size.1, Nat.le_refl]
  have ms : Market.size.toNat ≤ (b.acct 1).data.size := by simp only [slot_acct b getM, size.2.1, Nat.le_refl]
  have fs : portfolioLayout.totalSize.toNat ≤ (b.acct 2).data.size := by
    simp only [slot_acct b getF, size.2.2, Nat.le_refl]
  have preD := Dex.readBytes_eq_read_pre b ndD ds
  rw [slot_acct b getD] at preD
  have preM := Market.readBytes_eq_read_pre b ndM ms
  rw [slot_acct b getM] at preM
  obtain ⟨preF, preLeg, _⟩ := portfolioLayout.readBytes_pre b ndF fs
  rw [slot_acct b getF] at preF preLeg
  change H = PortfolioHeader.read b.sPre fp at preF
  have leg (j : UInt64) (hj : j.toNat < 8) :
      portfolioLayout.readSlot b.sPre fp j = portfolioLayout.readSlotBytes f.data j.toNat := by
    simpa only [UInt64.ofNat_toNat] using (preLeg j.toNat hj).symm
  have legI : Leg.read b.sPre (Core.Kernels.legPtrAt fp idx) = L := leg idx idxLt
  have dexKeyRead := b.lift_read_keyPtr (i := 0) ndD
  have pf : Core.Kernels.Specs.PFrame dp mp fp :=
    ⟨dspan, mspan, fspan, b.lift_disj_data (i := 0) (j := 1) (by decide) ndD ndM ds ms,
      b.lift_disj_data (i := 0) (j := 2) (by decide) ndD ndF ds fs,
      b.lift_disj_data (i := 1) (j := 2) (by decide) ndM ndF ms fs⟩
  have room : MathSpecs.StackRoom b.sPre 8 :=
    show 8 ≤ STACK_MEM_HI.toNat ∧ STACK_MEM_HI.toNat ≤ STACK_MEM_HI.toNat from by decide
  obtain ⟨q, s1, runQ, hq, _, _, hstk, _⟩ :=
    MathSpecs.mulDiv64_succeeds_full L.posPnl M.resolvedNum M.resolvedDen b.sPre den payFits room
  have hqv : q.toNat = L.posPnl.toNat * M.resolvedNum.toNat / M.resolvedDen.toNat := hq
  have hqpay : q = UInt64.ofNat (L.posPnl.toNat * M.resolvedNum.toNat / M.resolvedDen.toNat) :=
    hqv ▸ UInt64.ofNat_toNat.symm
  have frame1 : MemStackOr b.sPre s1 (fun _ => False) := Core.Kernels.Specs.memStackOr_false_of_stack hstk
  have c1 := Core.Kernels.Specs.Ctx.stackOnly Core.Kernels.Specs.Ctx.init (pf.leg idxLt) frame1
  have rD : Dex.read s1 dp = Dex.readBytes d.data := c1.rd.trans preD.symm
  have rM : Market.read s1 mp = M := c1.rm.trans preM.symm
  have rH : PortfolioHeader.read s1 fp = H := c1.rh.trans preF.symm
  have rL : Leg.read s1 (Core.Kernels.legPtrAt fp idx) = L := c1.rl.trans legI
  obtain ⟨t, finish, tD, tM, tH, tL, tO, tW⟩ := op17_before_sweep pf idxLt (s := s1) q L.posPnl
    target.2.2.2.2.2 (by rwa [rM, hqv]) (by rwa [rD, hqv]) (by rwa [rH, hqv]) (by rwa [rD, hqv])
    (by simpa only [rM] using Nat.le_of_lt pnlRemains) (rL ▸ target.1) (rL ▸ target.2.2.2.1) (rL ▸ target.2.2.2.2.1)
  have pnlNonzero : (Market.read t mp).totalPosPnl ≠ 0 := by
    rw [tM, rM]
    have pr : L.posPnl.toNat < M.totalPosPnl.toNat := pnlRemains
    have le : L.posPnl ≤ M.totalPosPnl := UInt64.le_iff_toNat_le.mpr (Nat.le_of_lt pr)
    intro h
    have hz := congrArg UInt64.toNat h
    simp only [UInt64.toNat_sub_of_le _ _ le, UInt64.toNat_zero] at hz
    omega
  have sweep : Core.Kernels.sweepResolvedDust dp mp t = .ok () t := by
    unfold Core.Kernels.sweepResolvedDust
    refine bind_step ((Market.get_totalPosPnl_ok_iff ..).mpr ⟨rfl, rfl⟩) ?_
    rw [ite_eq_right (fun h => pnlNonzero (beq_iff_eq.mp h))]
    rfl
  have hcond : ¬ ((M.resolvedDen == 0 || L.posPnl == 0) = true) := fun h => ((Bool.or_eq_true _ _).mp h).elim
    (fun h => den (beq_iff_eq.mp h)) fun h =>
      Nat.lt_irrefl 0 (congrArg UInt64.toNat (beq_iff_eq.mp h) ▸ target.2.2.2.2.2 : 0 < (0 : UInt64).toNat)
  have hrun : Core.TradeAndLiqOps.handleClaimResolved ACC_MEM_LO b.sPre = .ok () t := by
    unfold Core.TradeAndLiqOps.handleClaimResolved
    refine bind_step (dexMarketPortfolio_unpack b ndD ndM ndF) ?_
    dsimp only
    refine bind_step (bind_step (writable b (i := 0) ndD wD) (bind_step (writable b (i := 1) ndM wM)
      (bind_step (writable b (i := 2) ndF wF) (bind_step ownD (bind_step ownM ownF))))) ?_
    refine bind_step ((Market.require_dex_ok_iff ..).mpr ⟨(congrArg Market.dex preM).symm.trans
      (linked.1.trans dexKeyRead.symm), rfl⟩) ?_
    refine bind_step ((PortfolioHeader.require_dex_ok_iff ..).mpr ⟨(congrArg PortfolioHeader.dex preF).symm.trans
      (linked.2.trans dexKeyRead.symm), rfl⟩) ?_
    refine bind_step ((Market.get_status_ok_iff ..).mpr ⟨congrArg Market.status preM, rfl⟩)
      (bind_step (guard (beq_iff_eq.mpr resolved)) ?_)
    refine bind_step ((Market.get_marketId_ok_iff ..).mpr ⟨congrArg Market.marketId preM, rfl⟩)
      (bind_step (find_leg_from_slots idxLt leg first ⟨target.1, target.2.1⟩)
        (bind_step (guard (decide_eq_true (UInt64.lt_iff_toNat_lt.mpr idxLt))) ?_))
    refine bind_step ((Leg.require_market_ok_iff ..).mpr ⟨(congrArg Leg.market legI).trans
      (target.2.2.1.trans (b.lift_read_keyPtr (i := 1) ndM).symm), rfl⟩) ?_
    refine bind_step ((Leg.get_side_ok_iff ..).mpr ⟨congrArg Leg.side legI.symm, rfl⟩)
      (bind_step ((Leg.get_rawBasis_ok_iff ..).mpr ⟨congrArg Leg.rawBasis legI.symm, rfl⟩) (bind_step (guard
        ((Bool.and_eq_true _ _).mpr ⟨beq_iff_eq.mpr target.2.2.2.1, beq_iff_eq.mpr target.2.2.2.2.1⟩)) ?_))
    refine bind_step ((Leg.get_posPnl_ok_iff ..).mpr ⟨congrArg Leg.posPnl legI.symm, rfl⟩) ?_
    refine bind_step ((Market.get_resolvedNum_ok_iff ..).mpr ⟨congrArg Market.resolvedNum preM, rfl⟩) ?_
    refine bind_step ((Market.get_resolvedDen_ok_iff ..).mpr ⟨congrArg Market.resolvedDen preM, rfl⟩) ?_
    rw [ite_eq_right hcond]
    exact bind_step runQ (finish _ sweep)
  have dirtyFrame : MemStackOr b.sPre t (b.inDirtyDataSlots [0, 1, 2]) := WireAuto.MemStackOr.stack_then frame1
    (tW.weaken fun _ => op17_wall_slots b ndD ndM ndF ds ms fs idxLt fspan)
  obtain ⟨d', hd', dOwn, dSz, _, dRead⟩ :=
    Dex.readBytes_commitTx b rfl dirtyFrame ndD getD (Nat.le_of_eq size.1.symm) wD
  obtain ⟨m', hm', mOwn, mSz, _, mRead⟩ :=
    Market.readBytes_commitTx b rfl dirtyFrame ndM getM (Nat.le_of_eq size.2.1.symm) wM
  obtain ⟨f', hf', fOwn, fSz, _, fHdr, fSlots, _⟩ :=
    portfolioLayout.readBytes_commitTx b rfl dirtyFrame ndF getF (Nat.le_of_eq size.2.2.symm) wF
  refine ⟨t, (route_serialized bounds (by decide)).trans hrun, ⟨d', m', f', hd', hm', hf', dOwn.trans owner.1,
    mOwn.trans owner.2.1, fOwn.trans owner.2.2, dSz, mSz, fSz, ?_, ?_, ?_, ?_, ?_⟩, fun key h1 h2 h3 =>
      commitTx_not_writable_eq _ _ _ _ (by simp [op17Metas, metaIsWritable, h1.symm, h2.symm, h3.symm])⟩
  · rw [dRead, tD, rD, hqpay]
  · rw [mRead, tM, rM, hqpay]
  · rw [show PortfolioHeader.readBytes f'.data = PortfolioHeader.read t fp from fHdr, tH, rH, hqpay]
  · rw [fSlots idx.toNat idxLt, UInt64.ofNat_toNat]
    change Leg.read t (Core.Kernels.legPtrAt fp idx) = _
    rw [tL, rL]
  · intro j hj hne
    have hjn : (UInt64.ofNat j).toNat = j := by rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
    rw [fSlots j hj]
    change Leg.read t (Core.Kernels.legPtrAt fp (UInt64.ofNat j)) = _
    rw [tO _ (by omega) fun e => hne (hjn.symm.trans (congrArg UInt64.toNat e)),
      Leg.read_eq_of_memStackOr (pf.leg (by omega : (UInt64.ofNat j).toNat < 8)).vl frame1 (fun _ _ h => h)]
    simpa only [hjn] using! leg (UInt64.ofNat j) (by omega)

end Percolator.Verify.TypedWindDownAndLiveness
