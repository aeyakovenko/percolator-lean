import Percolator.Core.Dispatch
import Percolator.Verify.TypedSimpleSpecs
import Percolator.Verify.TypedReduceOnlyForward
import Percolator.Verify.TypedChainComposition
import LeanSVM.Verify.TxForward

/-!
Typed close-account guard specification and constructive existence (op 19).

`handleCloseAccount_guard_spec` strengthens `handleCloseAccount_spec` on the
portfolio branch with every guard the handler enforces before reclaiming rent:
`capital = 0`, `totalLockedMm = 0`, `totalMm = 0`, `totalIm = 0`, every leg
inactive and flat (so the active-leg count is zero), the portfolio zeroed with
closed magic on the final state, and the exact rent lamport transfer to the
destination, together with the exact `WritesWithin` footprint of the tail
program (portfolio data span plus the two lamport spans), writability,
program ownership, and size facts.
`handleCloseAccount_exists` and `op19_closeAccount_dispatch_exists` prove the
converse direction constructively for an emptied flat portfolio with a
distinct writable recipient, while `handleCloseAccount_owner_exists` and
`op19_closeAccount_owner_dispatch_exists` prove the owner-as-recipient case
(raw destination duplicate marker `1` resolving to the authority).
`closeAccount_concrete_witness` and `closeAccount_owner_concrete_witness`
instantiate both directions on concrete kernel-checked memory.
-/

namespace Percolator.Verify.TypedCloseAccountExists

open LeanSVM LeanSVM.Verify LeanSVM.Math LeanSVM.Verify.SymExec LeanSVM.Verify.SvmPeel
open LeanSVM.Verify.TxForward Percolator Percolator.Core.SimpleOps Percolator.Core.Kernels
open Percolator.Verify.TypedSimpleSpecs Percolator.Verify.TypedReduceOnlyForward
open Percolator.Verify.TypedReduceOnlyForwardStep
open PeelFrameAuto WireAuto.CpiBufAuto LeanSVM.Verify.FrameAuto

/-- Number of leg slots whose `active` byte is nonzero. -/
def activeLegCount (s : SvmState) (p : Ptr) : Nat :=
  (List.range 8).countP fun j => (Leg.read s (legPtrAt p (UInt64.ofNat j))).active != 0

/-- Every leg slot is inactive and flat. -/
def legFlatAll (s : SvmState) (p : Ptr) : Prop :=
  ∀ j : UInt64, j.toNat < 8 →
    (Leg.read s (legPtrAt p j)).active = 0 ∧ (Leg.read s (legPtrAt p j)).side = SIDE_FLAT

theorem activeLegCount_eq_zero {s : SvmState} {p : Ptr} (h : legFlatAll s p) :
    activeLegCount s p = 0 := by
  unfold activeLegCount
  rw [List.countP_eq_zero]
  intro j hj
  rw [List.mem_range] at hj
  have hj8 : (UInt64.ofNat j).toNat < 8 := by
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega : j < 2 ^ 64)]
    exact hj
  have ha := (h (UInt64.ofNat j) hj8).1
  simp [ha]

theorem legFlatAll_of_mem_zero {s : SvmState} {p : Ptr} (hp : p.toNat + PflOff.size.toNat < 2 ^ 64)
    (hzero : ∀ x : UInt64, inSpan p PflOff.size x → p.toNat + 4 ≤ x.toNat → s.mem x = 0)
    (hfit : ∀ j : UInt64, j.toNat < 8 →
      inSpan p PflOff.size (legPtrAt p j) ∧ inSpan p PflOff.size (legPtrAt p j + 1) ∧
        p.toNat + 4 ≤ (legPtrAt p j).toNat) :
    legFlatAll s p := by
  intro j hj
  obtain ⟨h0, h1, h4⟩ := hfit j hj
  have hsz : PflOff.size.toNat = 976 := rfl
  have hleg : (legPtrAt p j).toNat = p.toNat + 144 + j.toNat * 104 := by
    change (p + 144 + j * 104).toNat = _
    simp only [UInt64.toNat_add, UInt64.toNat_mul, UInt64.reduceToNat]
    omega
  constructor
  · have e : (Leg.read s (legPtrAt p j)).active = s.readU8 (legPtrAt p j) := by
      simp [Leg.read]
    rw [e]
    exact hzero (legPtrAt p j) h0 h4
  · have e : (Leg.read s (legPtrAt p j)).side = s.readU8 (legPtrAt p j + 1) := by
      simp [Leg.read]
    rw [e]
    have h41 : p.toNat + 4 ≤ (legPtrAt p j + 1).toNat := by
      have h1n : (1 : UInt64).toNat = 1 := rfl
      have hb : (legPtrAt p j).toNat + (1 : UInt64).toNat < 2 ^ 64 := by
        rw [hleg, h1n]
        omega
      rw [u64_add_toNat_noWrap hb, h1n, hleg]
      omega
    exact hzero (legPtrAt p j + 1) h1 h41

private theorem via {α β : Type} {act : SolanaM α} {f : α → SolanaM β} {s t : SvmState} {r : β}
    {P : α → SvmState → Prop} (run : (act >>= f) s = .ok r t)
    (spec : ∀ {v u}, act s = .ok v u → P v u) :
    ∃ v u, P v u ∧ f v u = .ok r t :=
  let ⟨v, u, ok, next⟩ := (bind_ok_iff ..).mp run
  ⟨v, u, spec ok, next⟩

private theorem fieldFrame {s t : SvmState} {base size off width : UInt64}
    (hv : SpanValid base size) (fit : off.toNat + width.toNat ≤ size.toNat)
    (h : StructMemWrites base [⟨off, width⟩] s t) :
    MemStackOr s t (inSpan base size) :=
  MemStackOr.weaken (fun _ => Core.Kernels.Specs.inFieldSpans_inSpan hv
    (fun _ member => List.mem_singleton.mp member ▸ fit)) h

private theorem slotDirtyOf {c : Chain} {metas : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {p : Pubkey} {k : Nat} (b : TxSlotBundle c metas sg ix p k)
    {i : Fin k} (ni : b.nonDup i = true) {sz : UInt64}
    (hsz : sz.toNat ≤ (b.acct i).data.size) {x : UInt64}
    (hx : inSpan (b.dataPtr i.val) sz x) :
    b.inDirtyDataSlots [i.val] x :=
  ⟨i, List.mem_singleton_self _, ni, hx.1,
    Nat.lt_of_lt_of_le hx.2 (Nat.add_le_add_left (Nat.le_trans hsz (Nat.le_add_right _ _)) _)⟩

/-- Tail of op 19 with the zeroed-portfolio bytes exposed (`closeTail` plus
the fact that every byte past the magic word is zero after the close). -/
theorem closeTailGuard {c metas sg ix p k} (b : TxSlotBundle c metas sg ix p k) {i j : Fin k}
    (ni : b.nonDup i = true) (nj : b.nonDup j = true) (hne : i ≠ j)
    (wi : metaIsWritable metas (b.key i) = true)
    (wj : metaIsWritable metas (b.key j) = true) {size : UInt64}
    (sz : b.sPre.readU64 (b.slotPtr i.val + ABI.accDataLenOffset) = size)
    (hsize : size.toNat ≤ (b.acct i).data.size) (fit : (0 : UInt64).toNat + 4 ≤ size.toNat)
    (hdiv : (size >>> 3).toNat * 8 = size.toNat) {t : SvmState}
    {destKey : Pubkey} (hkj : b.key j = destKey) (run : closeProgram b i j size b.sPre = .ok () t) :
    (∃ src dst, (commitTx c metas sg t).accts (b.key i) = some src ∧
      (commitTx c metas sg t).accts destKey = some dst ∧ src.lamports = 0 ∧
      dst.lamports.toNat = (c.acctOrEmpty (b.key i)).lamports.toNat +
        (c.acctOrEmpty destKey).lamports.toNat) ∧
    MemStackOr b.sPre t (fun x => inSpan (b.dataPtr i.val) size x ∨
      inSpan (b.slotPtr j.val + ABI.accLamportsOffset) 8 x ∨
      inSpan (b.slotPtr i.val + ABI.accLamportsOffset) 8 x) ∧
    t.readU32 (b.dataPtr i.val) = MAGIC_CLOSED ∧
    ∀ x : UInt64, inSpan (b.dataPtr i.val) size x →
      (b.dataPtr i.val).toNat + 4 ≤ x.toNat → t.mem x = 0 := by
  have hv := b.slot_dataSpanValid_of_eq ni sz
  have hSpan {n : Fin k} (nd : b.nonDup n = true) : SpanValid (b.slotPtr n.val) 88 :=
    FrameAuto.slot_spanValid
      (FrameAuto.slot_base_span (by simp [FrameAuto.slotSize, ABI.maxPermittedDataIncrease])) nd
  have hiInfo := b.slot_info ni
  have hjInfo := b.slot_info nj
  have hlamI : (b.slotPtr i.val + ABI.accLamportsOffset).toNat =
      (b.slotPtr i.val).toNat + 72 := by
    have h := ((hSpan ni).field_noWrap
      (show ABI.accLamportsOffset.toNat + 8 ≤ (88 : UInt64).toNat by decide)).1
    have he : ABI.accLamportsOffset.toNat = 72 := rfl
    rw [he] at h
    exact h
  have hlamJ : (b.slotPtr j.val + ABI.accLamportsOffset).toNat =
      (b.slotPtr j.val).toNat + 72 := by
    have h := ((hSpan nj).field_noWrap
      (show ABI.accLamportsOffset.toNat + 8 ≤ (88 : UInt64).toNat by decide)).1
    have he : ABI.accLamportsOffset.toNat = 72 := rfl
    rw [he] at h
    exact h
  have hdataI : (b.dataPtr i.val).toNat = (b.slotPtr i.val).toNat + 88 :=
    dataPtr_toNat_of_lt (a := b.slotPtr i.val) (by omega)
  have hlenI : (UInt64.ofNat (b.acct i).data.size +
        ABI.maxPermittedDataIncrease).toNat =
      (b.acct i).data.size + 10240 := by
    have hM : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
    rw [u64_add_toNat_noWrap (by
      rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega), hM]
      omega), UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega), hM]
  have hdisjJ := (b.disj_hdr (i := j) (j := i) (fun h => hne h.symm) nj ni).2
  have hnotLamJ : ∀ x : UInt64, inSpan (b.dataPtr i.val) size x →
      ¬ inSpan (b.slotPtr j.val + ABI.accLamportsOffset) 8 x := by
    intro x hx hjx
    unfold spansDisjoint at hdisjJ
    have h88 : (88 : UInt64).toNat = 88 := rfl
    have h8 : (8 : UInt64).toNat = 8 := rfl
    rw [h88, hlenI] at hdisjJ
    unfold inSpan at hx hjx
    rw [hlamJ] at hjx
    rw [h8] at hjx
    rcases hdisjJ with h | h
    · omega
    · omega
  have hnotLamI : ∀ x : UInt64, inSpan (b.dataPtr i.val) size x →
      ¬ inSpan (b.slotPtr i.val + ABI.accLamportsOffset) 8 x := by
    intro x hx hix
    unfold inSpan at hx hix
    rw [hlamI] at hix
    have h8 : (8 : UInt64).toNat = 8 := rfl
    rw [h8] at hix
    omega
  obtain ⟨⟨⟩, s0, hzero, run⟩ := (bind_ok_iff ..).mp run
  obtain ⟨⟨⟩, s1, hmagic, run⟩ := (bind_ok_iff ..).mp run
  obtain ⟨magic, w1⟩ := storeU32_at_spec hv fit (hmagic : storeU32 (b.dataPtr i.val) 0
    MAGIC_CLOSED s0 = .ok () s1)
  have hDiv : (0 : UInt64).toNat + (size >>> 3).toNat * 8 ≤ size.toNat := by
    rw [UInt64.toNat_zero, Nat.zero_add, UInt64.toNat_shiftRight, Nat.shiftRight_eq_div_pow]
    exact Nat.div_mul_le_self _ 8
  have frameExact : MemStackOr b.sPre s1 (inSpan (b.dataPtr i.val) size) :=
    (zeroWords_memStackOr_span hv hDiv hzero).trans_same (fieldFrame hv fit w1)
  have frame := frameExact.weaken fun _ hx => slotDirtyOf b ni hsize hx
  have readLam {n : Fin k} (nd : b.nonDup n = true) :
      s1.readU64 (b.slotPtr n.val + ABI.accLamportsOffset) =
      (b.acct n).lamports := ((b.hdr_unchanged_of_inDirtyDataSlots frame nd).readU64 (hSpan nd)
    (by decide)).symm.trans (b.slot_info nd).2.2.2.2.2.1
  have lamSpan {n : Fin k} (nd : b.nonDup n = true) {v : UInt64} {a c : SvmState}
      (eq : c = a.writeU64 (b.slotPtr n.val + ABI.accLamportsOffset) v) :
      MemStackOr a c (inSpan (b.slotPtr n.val + ABI.accLamportsOffset) 8) :=
    fun x hx => eq ▸ mem_writeU64_outside_span a _ x v ((hSpan nd).field_noWrap (by decide)).2.1
      fun hi => hx (Or.inr hi)
  have hZ := (CPI.zeroWords_exact _ 0 _ _ s0 (by
    have h0 : (0 : UInt64).toNat = 0 := rfl
    rw [h0]
    have hv2 := hv.2
    omega) hzero).2.1
  have hs1eq : s1 = s0.writeU32 (b.dataPtr i.val + 0) MAGIC_CLOSED :=
    (storeU32_ok_iff ..).mp hmagic
  have hZero : ∀ x : UInt64, inSpan (b.dataPtr i.val) size x →
      (b.dataPtr i.val).toNat + 4 ≤ x.toNat → s1.mem x = 0 := by
    intro x hx hx4
    have hne : ¬ inSpanNat (b.dataPtr i.val + 0) 4 x := by
      intro hin
      rw [u64_add_0] at hin
      unfold inSpanNat at hin
      omega
    have heq : s1.mem x = s0.mem x := by
      rw [hs1eq]
      exact mem_writeU32_outside _ _ _ _ (by
        rw [u64_add_0]
        have hv2 := hv.2
        omega) hne
    rw [heq]
    apply hZ
    · have h0 : (0 : UInt64).toNat = 0 := rfl
      rw [h0]
      omega
    · have h0 : (0 : UInt64).toNat = 0 := rfl
      rw [h0, hdiv]
      exact hx.2
  svm_symexec run
  have lamFrame : MemStackOr s1 t (fun x =>
      inSpan (b.slotPtr j.val + ABI.accLamportsOffset) 8 x ∨
      inSpan (b.slotPtr i.val + ABI.accLamportsOffset) 8 x) :=
    (lamSpan nj hs1₁).trans_union (lamSpan ni hs1₂)
  have hmagicT : t.readU32 (b.dataPtr i.val) = MAGIC_CLOSED := by
    have hdisj : ∀ x : UInt64, inSpan (b.dataPtr i.val + 0) 4 x →
        ¬ (inSpan (b.slotPtr j.val + ABI.accLamportsOffset) 8 x ∨
          inSpan (b.slotPtr i.val + ABI.accLamportsOffset) 8 x) := by
      intro x hx hw
      rw [u64_add_0] at hx
      have hx' : inSpan (b.dataPtr i.val) size x := by
        unfold inSpan at hx ⊢
        have h4 : (4 : UInt64).toNat = 4 := rfl
        rw [h4] at hx
        omega
      exact hw.elim (hnotLamJ x hx') (hnotLamI x hx')
    have h := lamFrame.readU32_outside hv fit hdisj
    rw [u64_add_0] at h
    exact h.trans (by simpa only [u64_add_0] using magic)
  have hzeroT : ∀ x : UInt64, inSpan (b.dataPtr i.val) size x →
      (b.dataPtr i.val).toNat + 4 ≤ x.toNat → t.mem x = 0 := by
    intro x hx hx4
    have hUnchanged := lamFrame.accMemUnchanged hv
      (fun x hx hw => hw.elim (hnotLamJ x hx) (hnotLamI x hx))
    rw [← hUnchanged x hx]
    exact hZero x hx hx4
  refine ⟨?_, frameExact.trans lamFrame, hmagicT, hzeroT⟩
  subst hkj
  refine ⟨_, _, commitTx_writable_at_slot c metas sg t wi (Nat.lt_of_lt_of_le i.isLt b.hLen) rfl
      (b.hNonDup i ni),
    commitTx_writable_at_slot c metas sg t wj (Nat.lt_of_lt_of_le j.isLt b.hLen) rfl
      (b.hNonDup j nj), hs1₂ ▸ SvmState.readU64_writeU64_same _ _ _, by
        change (t.readU64 (b.slotPtr j.val + ABI.accLamportsOffset)).toNat = _
        rw [hs1₂, readU64_writeU64_disjoint_span s1₁ _ _ 0 ((hSpan ni).field_noWrap (by decide)).2.1
          ((hSpan nj).field_noWrap (by decide)).2.1 (by svm_disj), hs1₁,
          SvmState.readU64_writeU64_same, MathAuto.toNat_add_eq ‹_›, readLam ni, readLam nj,
          Nat.add_comm]
        rfl⟩

/-- Exact write footprint of the op 19 tail program `closeProgram`: only the
portfolio data span and the two lamport spans are ever written. -/
theorem closeProgram_writesWithin {c metas sg ix p k} (b : TxSlotBundle c metas sg ix p k)
    {i j : Fin k} (ni : b.nonDup i = true) (nj : b.nonDup j = true)
    {size : UInt64} (sz : b.sPre.readU64 (b.slotPtr i.val + ABI.accDataLenOffset) = size)
    (hsize : size.toNat ≤ (b.acct i).data.size) (fit : (0 : UInt64).toNat + 4 ≤ size.toNat) :
    WritesWithin (fun x => inSpan (b.dataPtr i.val) size x ∨
      inSpan (b.slotPtr j.val + ABI.accLamportsOffset) 8 x ∨
      inSpan (b.slotPtr i.val + ABI.accLamportsOffset) 8 x) (closeProgram b i j size) := by
  have hv := b.slot_dataSpanValid_of_eq ni sz
  have hSpan {n : Fin k} (nd : b.nonDup n = true) : SpanValid (b.slotPtr n.val) 88 :=
    FrameAuto.slot_spanValid
      (FrameAuto.slot_base_span (by simp [FrameAuto.slotSize, ABI.maxPermittedDataIncrease])) nd
  have hlamNW {n : Fin k} (nd : b.nonDup n = true) :
      (b.slotPtr n.val + ABI.accLamportsOffset).toNat + 8 ≤ 2 ^ 64 :=
    ((hSpan nd).field_noWrap (by decide)).2.1
  have hdivle : (size >>> 3).toNat * 8 ≤ size.toNat := by
    rw [UInt64.toNat_shiftRight, Nat.shiftRight_eq_div_pow]
    exact Nat.div_mul_le_self _ 8
  have hz : WritesWithin (fun x => inSpan (b.dataPtr i.val) size x ∨
        inSpan (b.slotPtr j.val + ABI.accLamportsOffset) 8 x ∨
        inSpan (b.slotPtr i.val + ABI.accLamportsOffset) 8 x)
      (zeroWordsRun (b.dataPtr i.val) (size >>> 3)) := by
    have h := WritesWithin.zeroWords (b.dataPtr i.val) 0 (size >>> 3) (by
      rw [u64_add_0]
      have hv2 := hv.2
      omega) (by
      have hv2 := hv.2
      have h0 : (0 : UInt64).toNat = 0 := rfl
      omega)
    refine h.weaken fun x hx => Or.inl ?_
    unfold inSpanNat at hx
    unfold inSpan
    rw [u64_add_0] at hx
    omega
  have hvHdr : SpanValid (b.dataPtr i.val) PortfolioHeader.size := by
    have hiInfo := b.slot_info ni
    have hdataI : (b.dataPtr i.val).toNat = (b.slotPtr i.val).toNat + 88 :=
      dataPtr_toNat_of_lt (a := b.slotPtr i.val) (by omega)
    have hszHdr : PortfolioHeader.size.toNat = 144 := rfl
    have hM : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
    refine ⟨hv.1, by omega⟩
  have hm : WritesWithin (fun x => inSpan (b.dataPtr i.val) size x ∨
        inSpan (b.slotPtr j.val + ABI.accLamportsOffset) 8 x ∨
        inSpan (b.slotPtr i.val + ABI.accLamportsOffset) 8 x)
      (PortfolioHeader.set_magic (b.dataPtr i.val) MAGIC_CLOSED) := by
    have hm0 := PortfolioHeader.set_magic_writesWithin_field (b.dataPtr i.val)
      MAGIC_CLOSED hvHdr
    refine hm0.weaken fun x hx => Or.inl ?_
    unfold inSpan at hx ⊢
    have haddr : (b.dataPtr i.val + PortfolioHeader.magicOff).toNat =
        (b.dataPtr i.val).toNat := by
      rw [show PortfolioHeader.magicOff = 0 from rfl, u64_add_0]
    rw [haddr] at hx
    have h4 : (4 : UInt64).toNat = 4 := rfl
    rw [h4] at hx
    omega
  have hreadI : WritesWithin (fun x => inSpan (b.dataPtr i.val) size x ∨
        inSpan (b.slotPtr j.val + ABI.accLamportsOffset) 8 x ∨
        inSpan (b.slotPtr i.val + ABI.accLamportsOffset) 8 x)
      (AccountView.lamports (b.slotPtr i.val)) :=
    WritesWithin.of_pureM_any _ (PureM.lamports _)
  have hreadJ : WritesWithin (fun x => inSpan (b.dataPtr i.val) size x ∨
        inSpan (b.slotPtr j.val + ABI.accLamportsOffset) 8 x ∨
        inSpan (b.slotPtr i.val + ABI.accLamportsOffset) 8 x)
      (AccountView.lamports (b.slotPtr j.val)) :=
    WritesWithin.of_pureM_any _ (PureM.lamports _)
  have hsetJ : ∀ v : UInt64, WritesWithin (fun x => inSpan (b.dataPtr i.val) size x ∨
        inSpan (b.slotPtr j.val + ABI.accLamportsOffset) 8 x ∨
        inSpan (b.slotPtr i.val + ABI.accLamportsOffset) 8 x)
      (AccountView.setLamports (b.slotPtr j.val) v) :=
    fun v => (WritesWithin.setLamports _ v (hlamNW nj)).weaken
      fun x hx => Or.inr (Or.inl hx)
  have hsetI : ∀ v : UInt64, WritesWithin (fun x => inSpan (b.dataPtr i.val) size x ∨
        inSpan (b.slotPtr j.val + ABI.accLamportsOffset) 8 x ∨
        inSpan (b.slotPtr i.val + ABI.accLamportsOffset) 8 x)
      (AccountView.setLamports (b.slotPtr i.val) v) :=
    fun v => (WritesWithin.setLamports _ v (hlamNW ni)).weaken
      fun x hx => Or.inr (Or.inr hx)
  unfold closeProgram
  refine WritesWithin.bind hz fun _ => ?_
  refine WritesWithin.bind hm fun _ => ?_
  refine WritesWithin.bind hreadI fun funds => ?_
  refine WritesWithin.bind hreadJ fun destFunds => ?_
  refine WritesWithin.bind (WritesWithin.of_pureM_any _ (PureM.checkedAdd64 _ _)) fun sum => ?_
  refine WritesWithin.bind (hsetJ sum) fun _ => ?_
  exact hsetI 0

private theorem closeAccount_effect_guards {c metas signers ix p t}
    (bounds : AgaveTxBounds c metas signers ix)
    (run : handleCloseAccount ACC_MEM_LO (serializeTx c metas signers ix p) = .ok () t) :
    ∃ b : Percolator.Core.SimpleOps.CloseAccountAccs.Bundle c metas signers ix p,
      b.authorityKey ∈ signers ∧ b.accKey ≠ b.destKey ∧
      (let old := c.acctOrEmpty b.accKey
       ((PortfolioHeader.readBytes old.data).magic = MAGIC_PORTFOLIO ∧
        (PortfolioHeader.readBytes old.data).owner = b.authorityKey ∧
        (PortfolioHeader.readBytes old.data).capital = 0 ∧
        (PortfolioHeader.readBytes old.data).totalLockedMm = 0 ∧
        (PortfolioHeader.readBytes old.data).totalMm = 0 ∧
        (PortfolioHeader.readBytes old.data).totalIm = 0 ∧
        activeLegCount b.tx.sPre (b.tx.dataPtr 0) = 0 ∧
        legFlatAll b.tx.sPre (b.tx.dataPtr 0)) ∨
       ((Market.readBytes old.data).magic = MAGIC_MARKET ∧
        (Market.readBytes old.data).status = STATUS_RESOLVED)) ∧
      metaIsWritable metas b.accKey = true ∧ metaIsWritable metas (b.tx.key b.destCanon) = true ∧
      (b.tx.acct 0).owner = p ∧ ∃ size, (size = PflOff.size ∨ size = Market.size) ∧
        b.tx.sPre.readU64 (b.tx.slotPtr 0 + ABI.accDataLenOffset) = size ∧
        size.toNat ≤ (b.tx.acct 0).data.size ∧
        closeProgram b.tx 0 b.destCanon size b.tx.sPre = .ok () t := by
  obtain ⟨⟨_, _, _, _, _⟩, _, unpack, run⟩ := (bind_ok_iff ..).mp run
  obtain ⟨rfl, b, rfl, rfl, rfl, rfl, rfl⟩ :=
    Percolator.Core.SimpleOps.CloseAccountAccs.unpack_sound bounds unpack
  dsimp only at run
  have ⟨ni, na, nj⟩ := (⟨b.acc_nonDup, b.authority_nonDup, b.dest_canon_nonDup⟩ : _ ∧ _ ∧ _)
  iterate 3 svm_peel_step run
  obtain ⟨⟨⟩, _, ⟨hNe, rfl⟩, run⟩ := via run (requireKeyNe_ok_iff _ _ _ _ _).mp
  obtain ⟨ownerKey, run⟩ := bind_requireKeyEq_ok run
  svm_peel_all run
  have distinct : b.accKey ≠ b.destKey := fun h => hNe ((b.tx.lift_read_keyPtr ni).trans
    (h.trans (b.dest_canon_key.symm.trans (b.tx.lift_read_keyPtr nj).symm)))
  have hle : (b.tx.sPre.readU64 (b.tx.slotPtr 0 + ABI.accDataLenOffset)).toNat ≤
      (b.tx.acct ⟨0, by decide⟩).data.size :=
    (b.tx.slot_info ni).2.2.2.2.2.2.1 ▸ Nat.mod_le _ _
  have info := ConstructiveChainAuto.slotFacts b.tx (k := 0) (by decide) ni
  refine ⟨b, (b.tx.slot_info na).2.2.2.2.2.2.2.1.mp ‹_›, distinct, ?_⟩
  split at run
  · rename_i isPfl
    svm_peel_step run
    have sz : b.tx.sPre.readU64 (b.tx.slotPtr 0 + ABI.accDataLenOffset) = PflOff.size := ‹_›
    obtain ⟨⟨⟩, _, ⟨owner, rfl⟩, run⟩ := via run
      (Percolator.PortfolioHeader.require_owner_ok_iff _ _ _ _ _).mp
    svm_peel_all run
    obtain ⟨⟨⟨hCap, hLock⟩, hMm⟩, hIm⟩ := hg
    obtain ⟨⟨⟩, _, fl, run⟩ := (bind_ok_iff ..).mp run
    have hflat := (Percolator.Core.Kernels.Specs.checkAllLegsFlatLoop_spec _ 0 _ _ fl).2
    rw [(Percolator.Core.Kernels.Specs.checkAllLegsFlatLoop_spec _ 0 _ _ fl).1] at run
    have rPfl := PortfolioHeader.readBytes_eq_read_pre b.tx ni (Nat.le_trans (by decide) (sz ▸ hle))
    have hFlatAll : legFlatAll b.tx.sPre (b.tx.dataPtr 0) :=
      fun j hj => hflat j (Nat.zero_le _) hj
    refine ⟨Or.inl ⟨(congrArg PortfolioHeader.magic rPfl).trans (beq_iff_eq.mp isPfl),
      (congrArg PortfolioHeader.owner rPfl).trans
        (owner.trans (b.tx.lift_read_keyPtr (i := ⟨1, by decide⟩) na)),
      (congrArg PortfolioHeader.capital rPfl).trans hCap,
      (congrArg PortfolioHeader.totalLockedMm rPfl).trans hLock,
      (congrArg PortfolioHeader.totalMm rPfl).trans hMm,
      (congrArg PortfolioHeader.totalIm rPfl).trans hIm,
      activeLegCount_eq_zero hFlatAll, hFlatAll⟩,
      info.writable.mp ‹_›, (b.tx.slot_info nj).2.2.2.2.2.2.2.2.1.mp ‹_›,
      info.owner.symm.trans (ownerKey.trans b.tx.lift_progId), _, .inl rfl, sz, sz ▸ hle,
      bind_pure_ok run⟩
  · split at run
    · rename_i isMkt
      obtain ⟨szEq, run⟩ := Verify.bind_require_ok run
      have sz : b.tx.sPre.readU64 (b.tx.slotPtr 0 + ABI.accDataLenOffset) = Market.size :=
        beq_iff_eq.mp szEq
      obtain ⟨stRes, run⟩ := Verify.bind_require_ok run
      svm_peel_all run
      obtain ⟨rfl, _⟩ := (pure_ok_iff ..).mp
        (‹_› : (Pure.pure (Market.size >>> 3) : SolanaM UInt64) b.tx.sPre = _)
      have rMkt := Market.readBytes_eq_read_pre b.tx ni (Nat.le_trans (by decide) (sz ▸ hle))
      exact ⟨Or.inr ⟨(congrArg Market.magic rMkt).trans (beq_iff_eq.mp isMkt),
        (congrArg Market.status rMkt).trans (beq_iff_eq.mp stRes)⟩,
        info.writable.mp ‹_›, (b.tx.slot_info nj).2.2.2.2.2.2.2.2.1.mp ‹_›,
        info.owner.symm.trans (ownerKey.trans b.tx.lift_progId), _, .inr rfl, sz, sz ▸ hle, run⟩
    · cases run

/-- Op 19 on a portfolio state enforces the flat zero guard, zeroes and closes
the portfolio, and credits the destination with the exact rent sum. -/
theorem handleCloseAccount_guard_spec {c metas signers ix p t}
    (bounds : AgaveTxBounds c metas signers ix)
    (run : handleCloseAccount ACC_MEM_LO (serializeTx c metas signers ix p) = .ok () t) :
    ∃ b : Percolator.Core.SimpleOps.CloseAccountAccs.Bundle c metas signers ix p,
      b.authorityKey ∈ signers ∧ b.accKey ≠ b.destKey ∧
      (∃ src dst, (commitTx c metas signers t).accts b.accKey = some src ∧
        (commitTx c metas signers t).accts b.destKey = some dst ∧ src.lamports = 0 ∧
        dst.lamports.toNat = (c.acctOrEmpty b.accKey).lamports.toNat +
          (c.acctOrEmpty b.destKey).lamports.toNat) ∧
      (let old := c.acctOrEmpty b.accKey
       ((PortfolioHeader.readBytes old.data).magic = MAGIC_PORTFOLIO ∧
        (PortfolioHeader.readBytes old.data).owner = b.authorityKey ∧
        (PortfolioHeader.readBytes old.data).capital = 0 ∧
        (PortfolioHeader.readBytes old.data).totalLockedMm = 0 ∧
        (PortfolioHeader.readBytes old.data).totalMm = 0 ∧
        (PortfolioHeader.readBytes old.data).totalIm = 0 ∧
        activeLegCount b.tx.sPre (b.tx.dataPtr 0) = 0 ∧
        legFlatAll b.tx.sPre (b.tx.dataPtr 0)) ∨
       ((Market.readBytes old.data).magic = MAGIC_MARKET ∧
        (Market.readBytes old.data).status = STATUS_RESOLVED)) ∧
      ∃ size, (size = PflOff.size ∨ size = Market.size) ∧
        b.tx.sPre.readU64 (b.tx.slotPtr 0 + ABI.accDataLenOffset) = size ∧
        size.toNat ≤ (b.tx.acct 0).data.size ∧
        metaIsWritable metas b.accKey = true ∧ metaIsWritable metas b.destKey = true ∧
        (b.tx.acct 0).owner = p ∧
        WritesWithin (fun x => inSpan (b.tx.dataPtr 0) size x ∨
          inSpan (b.tx.slotPtr b.destCanon.val + ABI.accLamportsOffset) 8 x ∨
          inSpan (b.tx.slotPtr 0 + ABI.accLamportsOffset) 8 x)
          (closeProgram b.tx 0 b.destCanon size) ∧
        MemStackOr b.tx.sPre t (fun x => inSpan (b.tx.dataPtr 0) size x ∨
          inSpan (b.tx.slotPtr b.destCanon.val + ABI.accLamportsOffset) 8 x ∨
          inSpan (b.tx.slotPtr 0 + ABI.accLamportsOffset) 8 x) ∧
        t.readU32 (b.tx.dataPtr 0) = MAGIC_CLOSED ∧
        ∀ x : UInt64, inSpan (b.tx.dataPtr 0) size x →
          (b.tx.dataPtr 0).toNat + 4 ≤ x.toNat → t.mem x = 0 := by
  obtain ⟨b, sig, ne, guards, wi, wj, own, sz, kind, len, fits, tail⟩ :=
    closeAccount_effect_guards bounds run
  have distinct : (0 : Fin 3) ≠ b.destCanon :=
    fun eq => ne ((congrArg b.tx.key eq).trans b.dest_canon_key)
  obtain ⟨lam, frameT, magicT, zeroT⟩ := closeTailGuard b.tx b.acc_nonDup
    b.dest_canon_nonDup distinct wi wj len fits
    (kind.elim (· ▸ by decide) (· ▸ by decide))
    (kind.elim (· ▸ by decide) (· ▸ by decide)) b.dest_canon_key tail
  have wjDest : metaIsWritable metas b.destKey = true := by
    have h := wj
    rw [b.dest_canon_key] at h
    exact h
  have hww : WritesWithin (fun x => inSpan (b.tx.dataPtr 0) sz x ∨
        inSpan (b.tx.slotPtr b.destCanon.val + ABI.accLamportsOffset) 8 x ∨
        inSpan (b.tx.slotPtr 0 + ABI.accLamportsOffset) 8 x)
      (closeProgram b.tx 0 b.destCanon sz) :=
    closeProgram_writesWithin b.tx b.acc_nonDup b.dest_canon_nonDup len fits
      (kind.elim (· ▸ by decide) (· ▸ by decide))
  exact ⟨b, sig, ne, lam, guards, sz, kind, len, fits, wi, wjDest, own, hww, frameT,
    magicT, zeroT⟩

private theorem zw_ok (base : UInt64) : ∀ (k : Nat) (off n : UInt64) (s : SvmState), n.toNat = k →
    ∃ t, CPI.zeroWords base off n s = .ok () t := by
  intro k
  induction k with
  | zero =>
    intro off n s hn
    have hz : n = 0 := UInt64.toNat_inj.mp (by
      rw [hn]
      rfl)
    subst hz
    exact ⟨s, by
      rw [CPI.zeroWords]
      rfl⟩
  | succ k ih =>
    intro off n s hn
    have hne : (n == 0) = false := by
      rw [beq_eq_false_iff_ne]
      intro h
      rw [h] at hn
      exact Nat.noConfusion hn
    have h1 : (1 : UInt64).toNat = 1 := rfl
    have hsub : (n - 1).toNat = k := by
      rw [u64_sub_toNat_noWrap (a := n) (b := 1) (by omega), h1, hn]
      omega
    obtain ⟨t, ht⟩ := ih (off + 8) (n - 1) (s.writeU64 (base + off) 0) hsub
    refine ⟨t, ?_⟩
    rw [CPI.zeroWords]
    simp only [hne, Bool.false_eq_true, ↓reduceDIte, storeU64, rawStoreU64, Bind.bind, SolanaM.bind]
    exact ht

private theorem zw_ex (base n : UInt64) (s : SvmState) (hv : base.toNat + n.toNat * 8 < 2 ^ 64) :
    ∃ t, CPI.zeroWords base 0 n s = .ok () t ∧ MemStackOr s t (fun x => inSpan base (n * 8) x) := by
  obtain ⟨t, ht⟩ := zw_ok base n.toNat 0 n s rfl
  refine ⟨t, ht, fun x hx => ?_⟩
  have o := (CPI.zeroWords_exact base 0 n s t (by simpa using hv) ht).2.2
  have h8 : (n * 8).toNat = n.toNat * 8 := by
    rw [UInt64.toNat_mul]
    have e : (8 : UInt64).toNat = 8 := rfl
    rw [e]
    exact Nat.mod_eq_of_lt (by omega)
  have hx' : ¬ (x.toNat < STACK_MEM_HI.toNat ∨ inSpan base (n * 8) x) := hx
  unfold inSpan at hx'
  rw [h8] at hx'
  exact o x (by
    have h0 : (0 : UInt64).toNat = 0 := rfl
    rw [h0]
    omega)

private theorem fr32 {w t : SvmState} {W : Ptr → Prop} (hF : MemStackOr w t W) {a : Ptr} (v : UInt32)
    (hnw : a.toNat + 4 ≤ 2 ^ 64) (hsub : ∀ x, inSpan a 4 x → W x) : MemStackOr w (t.writeU32 a v) W :=
  (hF.trans (memStackOr_writeU32 v hnw)).weaken fun x hx => hx.elim id (hsub x)

private theorem fr64 {w t : SvmState} {W : Ptr → Prop} (hF : MemStackOr w t W) {a : Ptr} (v : UInt64)
    (hnw : a.toNat + 8 ≤ 2 ^ 64) (hsub : ∀ x, inSpan a 8 x → W x) : MemStackOr w (t.writeU64 a v) W :=
  (hF.trans (memStackOr_writeU64 v hnw)).weaken fun x hx => hx.elim id (hsub x)

/-- Every read the op 19 portfolio branch performs, in header form. -/
structure CloseHdr (s : SvmState) (input : Ptr) (acc authority dest : AccountView) (progId : Ptr)
    (ix : LeanSVM.ByteSlice) :
    Prop where
  parse3ok : Input.parse3 input s = .ok (acc, authority, dest, ix, progId) s
  ndAcc : s.mem acc = ABI.nonDupMarker
  ndAuth : s.mem authority = ABI.nonDupMarker
  ndDest : s.mem dest = ABI.nonDupMarker
  signer : s.readU8 (authority + ABI.accIsSignerOffset) ≠ 0
  wAcc : s.readU8 (acc + ABI.accIsWritableOffset) ≠ 0
  wDest : s.readU8 (dest + ABI.accIsWritableOffset) ≠ 0
  keyNe : readPubkey s (acc + ABI.accKeyOffset) ≠ readPubkey s (dest + ABI.accKeyOffset)
  ownerEq : readPubkey s (acc + ABI.accOwnerOffset) = readPubkey s progId
  dlen : s.readU64 (acc + ABI.accDataLenOffset) = PflOff.size
  magic : s.readU32 (acc.dataPtr + PortfolioHeader.magicOff) = MAGIC_PORTFOLIO
  owner : readPubkey s (acc.dataPtr + PortfolioHeader.ownerOff) =
    readPubkey s (authority + ABI.accKeyOffset)
  cap : s.readU64 (acc.dataPtr + PortfolioHeader.capitalOff) = 0
  lock : s.readU64 (acc.dataPtr + PortfolioHeader.totalLockedMmOff) = 0
  mm : s.readU64 (acc.dataPtr + PortfolioHeader.totalMmOff) = 0
  im : s.readU64 (acc.dataPtr + PortfolioHeader.totalImOff) = 0
  flat : legFlatAll s acc.dataPtr
  noOverflow : (s.readU64 (dest + ABI.accLamportsOffset)).toNat +
    (s.readU64 (acc + ABI.accLamportsOffset)).toNat < 2 ^ 64

/-- Header facts for op 19 when the destination is the portfolio owner
reclaiming rent to their own wallet. The raw third cursor `destStub` then
carries duplicate marker `1` (pointing at canonical writable signer authority
slot 1), so `CloseAccountAccs.unpack` resolves `dest` to `authority`. -/
structure CloseOwnerHdr (s : SvmState) (input : Ptr) (acc authority destStub : AccountView)
    (progId : Ptr) (ix : LeanSVM.ByteSlice) :
    Prop where
  parse3ok : Input.parse3 input s = .ok (acc, authority, destStub, ix, progId) s
  ndAcc : s.mem acc = ABI.nonDupMarker
  ndAuth : s.mem authority = ABI.nonDupMarker
  dupDest : s.mem destStub = UInt8.ofNat 1
  signer : s.readU8 (authority + ABI.accIsSignerOffset) ≠ 0
  wAcc : s.readU8 (acc + ABI.accIsWritableOffset) ≠ 0
  wAuth : s.readU8 (authority + ABI.accIsWritableOffset) ≠ 0
  keyNe : readPubkey s (acc + ABI.accKeyOffset) ≠ readPubkey s (authority + ABI.accKeyOffset)
  ownerEq : readPubkey s (acc + ABI.accOwnerOffset) = readPubkey s progId
  dlen : s.readU64 (acc + ABI.accDataLenOffset) = PflOff.size
  magic : s.readU32 (acc.dataPtr + PortfolioHeader.magicOff) = MAGIC_PORTFOLIO
  owner : readPubkey s (acc.dataPtr + PortfolioHeader.ownerOff) =
    readPubkey s (authority + ABI.accKeyOffset)
  cap : s.readU64 (acc.dataPtr + PortfolioHeader.capitalOff) = 0
  lock : s.readU64 (acc.dataPtr + PortfolioHeader.totalLockedMmOff) = 0
  mm : s.readU64 (acc.dataPtr + PortfolioHeader.totalMmOff) = 0
  im : s.readU64 (acc.dataPtr + PortfolioHeader.totalImOff) = 0
  flat : legFlatAll s acc.dataPtr
  noOverflow : (s.readU64 (authority + ABI.accLamportsOffset)).toNat +
    (s.readU64 (acc + ABI.accLamportsOffset)).toNat < 2 ^ 64

/-- Span validity and disjointness the op 19 writes need. -/
structure CloseLay (acc dest : AccountView) : Prop where
  dataSpan : SpanValid acc.dataPtr PflOff.size
  accSpan : SpanValid acc 88
  destSpan : SpanValid dest 88
  disjAccLam : spansDisjoint (acc + ABI.accLamportsOffset) 8 acc.dataPtr PflOff.size
  disjDestLam : spansDisjoint (dest + ABI.accLamportsOffset) 8 acc.dataPtr PflOff.size
  disjLams : spansDisjoint (acc + ABI.accLamportsOffset) 8 (dest + ABI.accLamportsOffset) 8

/-- Postconditions of a successful op 19 close of an emptied flat portfolio. -/
def ClosePost (s u : SvmState) (acc dest : AccountView) : Prop :=
  MemStackOr s u (fun x => inSpan acc.dataPtr PflOff.size x ∨
    inSpan (dest + ABI.accLamportsOffset) 8 x ∨ inSpan (acc + ABI.accLamportsOffset) 8 x) ∧
  u.readU32 acc.dataPtr = MAGIC_CLOSED ∧
  (∀ x : UInt64, inSpan acc.dataPtr PflOff.size x → acc.dataPtr.toNat + 4 ≤ x.toNat →
    u.mem x = 0) ∧
  u.readU64 (dest + ABI.accLamportsOffset) =
    s.readU64 (dest + ABI.accLamportsOffset) + s.readU64 (acc + ABI.accLamportsOffset) ∧
  u.readU64 (acc + ABI.accLamportsOffset) = 0 ∧
  u.readU64 (acc.dataPtr + PortfolioHeader.capitalOff) = 0 ∧
  u.readU64 (acc.dataPtr + PortfolioHeader.totalLockedMmOff) = 0 ∧
  u.readU64 (acc.dataPtr + PortfolioHeader.totalMmOff) = 0 ∧
  u.readU64 (acc.dataPtr + PortfolioHeader.totalImOff) = 0 ∧
  legFlatAll u acc.dataPtr

theorem legFlatAll_of_span_zero {u : SvmState} {p : Ptr} (hv : SpanValid p PflOff.size)
    (hz : ∀ x : UInt64, inSpan p PflOff.size x → p.toNat + 4 ≤ x.toNat → u.mem x = 0) :
    legFlatAll u p := by
  have hsz : PflOff.size.toNat = 976 := rfl
  have hv2 := hv.2
  refine legFlatAll_of_mem_zero hv.2 hz fun j hj => ?_
  have hleg : (legPtrAt p j).toNat = p.toNat + 144 + j.toNat * 104 := by
    change (p + 144 + j * 104).toNat = _
    simp only [UInt64.toNat_add, UInt64.toNat_mul, UInt64.reduceToNat]
    omega
  have h1n : (1 : UInt64).toNat = 1 := rfl
  have h4 : p.toNat + 4 ≤ (legPtrAt p j).toNat := by
    rw [hleg]
    omega
  refine ⟨?_, ?_, h4⟩
  · unfold inSpan
    rw [hleg]
    constructor
    · omega
    · omega
  · have hb : (legPtrAt p j).toNat + (1 : UInt64).toNat < 2 ^ 64 := by
      rw [hleg, h1n]
      omega
    unfold inSpan
    rw [u64_add_toNat_noWrap hb, h1n, hleg]
    omega


theorem readU64_zero_of_off {u : SvmState} {p : Ptr} (hv : SpanValid p PflOff.size)
    (hz : ∀ x : UInt64, inSpan p PflOff.size x → p.toNat + 4 ≤ x.toNat → u.mem x = 0)
    {off : UInt64} (hfit : off.toNat + 8 ≤ PflOff.size.toNat) (h4 : 4 ≤ off.toNat) :
    u.readU64 (p + off) = 0 := by
  have hf := hv.field_noWrap hfit
  have e8n : (8 : UInt64).toNat = 8 := rfl
  have hv8 : SpanValid (p + off) 8 := hv.subspan hfit
  have h := readU64_zero_of_span hv8 (show (0 : UInt64).toNat + 8 ≤ (8 : UInt64).toNat by decide)
    (fun x hx => hz x (by
      unfold inSpan at hx ⊢
      rw [hf.1] at hx
      omega) (by
      unfold inSpan at hx
      rw [hf.1] at hx
      omega))
  simpa only [u64_add_0] using h

/-- The write tail of op 19 after every guard has passed. -/
def closeTailProg (acc dest : AccountView) : SolanaM Unit := do
  zeroWordsRun acc.dataPtr (PflOff.size >>> 3)
  PortfolioHeader.set_magic acc.dataPtr MAGIC_CLOSED
  let accLam ← acc.lamports
  let destLam ← dest.lamports
  dest.setLamports (← checkedAdd64 destLam accLam)
  acc.setLamports 0

theorem closeTail_exists (acc dest : AccountView) (s : SvmState) (lay : CloseLay acc dest)
    (hno : (s.readU64 (dest + ABI.accLamportsOffset)).toNat +
      (s.readU64 (acc + ABI.accLamportsOffset)).toNat < 2 ^ 64) :
    ∃ u, closeTailProg acc dest s = .ok () u ∧ ClosePost s u acc dest := by
  have hsz : PflOff.size.toNat = 976 := rfl
  have hwords : (PflOff.size >>> 3).toNat * 8 = PflOff.size.toNat := by decide
  have hdiv8 : (PflOff.size >>> 3) * 8 = PflOff.size := by decide
  have hdat := lay.dataSpan
  have hacc := lay.accSpan
  have hde := lay.destSpan
  have hdat2 := hdat.2
  have hacc2 := hacc.2
  have hde2 := hde.2
  have e4n : (4 : UInt64).toNat = 4 := rfl
  have e0n : (0 : UInt64).toNat = 0 := rfl
  have emn : PortfolioHeader.magicOff.toNat = 0 := rfl
  have hfitAcc : ABI.accLamportsOffset.toNat + 8 ≤ 88 := by decide
  have hfitDest : ABI.accLamportsOffset.toNat + 8 ≤ 88 := by decide
  have hnwAcc : (acc + ABI.accLamportsOffset).toNat + 8 ≤ 2 ^ 64 :=
    (hacc.field_noWrap hfitAcc).2.1
  have hnwDest : (dest + ABI.accLamportsOffset).toNat + 8 ≤ 2 ^ 64 :=
    (hde.field_noWrap hfitDest).2.1
  have hnwData4 : (acc.dataPtr + PortfolioHeader.magicOff).toNat + 4 ≤ 2 ^ 64 :=
    (hdat.field_noWrap (by decide)).2.1
  have hsubAcc : SpanValid (acc + ABI.accLamportsOffset) 8 := hacc.subspan hfitAcc
  have hsubDest : SpanValid (dest + ABI.accLamportsOffset) 8 := hde.subspan hfitDest
  have eAcc88 : (88 : UInt64).toNat = 88 := rfl
  have eLam : ABI.accLamportsOffset.toNat = 72 := rfl
  have eDataOff : ABI.accDataOffset.toNat = 88 := rfl
  have hnotAcc : ∀ x : UInt64, inSpan (acc + ABI.accLamportsOffset) 8 x →
      ¬ inSpan acc.dataPtr PflOff.size x := by
    intro x hx hw
    have e1 := (hacc.field_noWrap hfitAcc).1
    have ed := FrameAuto.dataPtr_noWrap (a := acc) (by
      have h2 := hacc.2
      omega)
    unfold inSpan at hx hw
    rcases lay.disjAccLam with h | h
    · omega
    · omega
  have hnotDest : ∀ x : UInt64, inSpan (dest + ABI.accLamportsOffset) 8 x →
      ¬ inSpan acc.dataPtr PflOff.size x := by
    intro x hx hw
    have e1 := (hde.field_noWrap hfitDest).1
    have ed := FrameAuto.dataPtr_noWrap (a := acc) (by
      have h2 := hacc.2
      omega)
    have eD1 := (hde.field_noWrap hfitDest).1
    unfold inSpan at hx hw
    rcases lay.disjDestLam with h | h
    · omega
    · omega
  have hsub4 : ∀ x : UInt64, inSpan (acc.dataPtr + PortfolioHeader.magicOff) 4 x →
      inSpan acc.dataPtr PflOff.size x := by
    intro x hx
    have e := (hdat.field_noWrap (show PortfolioHeader.magicOff.toNat + 4 ≤ PflOff.size.toNat
      by decide)).1
    unfold inSpan at hx ⊢
    omega
  have hnotAcc4 : ∀ x : UInt64, inSpan (acc.dataPtr + PortfolioHeader.magicOff) 4 x →
      ¬ inSpan (acc + ABI.accLamportsOffset) 8 x :=
    fun x hx hw => hnotAcc x hw (hsub4 x hx)
  have hnotDest4 : ∀ x : UInt64, inSpan (acc.dataPtr + PortfolioHeader.magicOff) 4 x →
      ¬ inSpan (dest + ABI.accLamportsOffset) 8 x :=
    fun x hx hw => hnotDest x hw (hsub4 x hx)
  obtain ⟨t1, h1, f1⟩ := zw_ex acc.dataPtr (PflOff.size >>> 3) s (by omega)
  rw [hdiv8] at f1
  have hz1 : ∀ x : UInt64, inSpan acc.dataPtr PflOff.size x → t1.mem x = 0 := by
    intro x hx
    have hZ := (CPI.zeroWords_exact acc.dataPtr 0 (PflOff.size >>> 3) s t1 (by omega) h1).2.1
    unfold inSpan at hx
    refine hZ x ?_ ?_
    · rw [show (0 : UInt64).toNat = 0 from rfl]
      omega
    · rw [show (0 : UInt64).toNat = 0 from rfl, hwords]
      omega
  unfold closeTailProg
  refine seq_u (Q := fun t => MemStackOr s t (fun x => inSpan acc.dataPtr PflOff.size x) ∧
      (∀ x : UInt64, inSpan acc.dataPtr PflOff.size x → t.mem x = 0))
    ⟨t1, h1, f1, hz1⟩ fun t1 f1 => ?_
  have c2 := fwd_storeU32 acc.dataPtr PortfolioHeader.magicOff MAGIC_CLOSED t1 hnwData4
  refine seq_u (Q := fun t => MemStackOr s t (fun x => inSpan acc.dataPtr PflOff.size x) ∧
      t.readU32 (acc.dataPtr + PortfolioHeader.magicOff) = MAGIC_CLOSED ∧
      (∀ x : UInt64, inSpan acc.dataPtr PflOff.size x → acc.dataPtr.toNat + 4 ≤ x.toNat →
        t.mem x = 0))
    ⟨_, c2.run, fr32 f1.1 MAGIC_CLOSED hnwData4 (fun x hx => hsub4 x hx),
      readU32_writeU32_same _ _ _, fun x hx hx4 => ?_⟩ fun t2 f2 => ?_
  have hne : ¬ inSpan (acc.dataPtr + PortfolioHeader.magicOff) 4 x := by
    intro hin
    have e := (hdat.field_noWrap (show PortfolioHeader.magicOff.toNat + 4 ≤ PflOff.size.toNat
      by decide)).1
    unfold inSpan at hin
    omega
  rw [mem_writeU32_outside t1 _ x MAGIC_CLOSED hnwData4 hne]
  exact f1.2 x hx
  have eAcc : t2.readU64 (acc + ABI.accLamportsOffset) =
      s.readU64 (acc + ABI.accLamportsOffset) :=
    f2.1.readU64_disjoint hsubAcc hnotAcc
  have eDest : t2.readU64 (dest + ABI.accLamportsOffset) =
      s.readU64 (dest + ABI.accLamportsOffset) :=
    f2.1.readU64_disjoint hsubDest hnotDest
  refine seq_ld rfl ?_
  rw [eAcc]
  refine seq_ld rfl ?_
  rw [eDest]
  refine seq_add hno ?_
  have c3 := fwd_rawStoreU64 (dest + ABI.accLamportsOffset)
    (s.readU64 (dest + ABI.accLamportsOffset) + s.readU64 (acc + ABI.accLamportsOffset))
    t2 hnwDest
  refine seq_u (Q := fun t => MemStackOr s t (fun x => inSpan acc.dataPtr PflOff.size x ∨
        inSpan (dest + ABI.accLamportsOffset) 8 x ∨
        inSpan (acc + ABI.accLamportsOffset) 8 x) ∧
      t.readU32 (acc.dataPtr + PortfolioHeader.magicOff) = MAGIC_CLOSED ∧
      (∀ x : UInt64, inSpan acc.dataPtr PflOff.size x → acc.dataPtr.toNat + 4 ≤ x.toNat →
        t.mem x = 0) ∧
      t.readU64 (dest + ABI.accLamportsOffset) =
        s.readU64 (dest + ABI.accLamportsOffset) + s.readU64 (acc + ABI.accLamportsOffset))
    ⟨_, c3.run, fr64 (f2.1.weaken (fun x hx => Or.inl hx)) _ hnwDest
      (fun x hx => Or.inr (Or.inl hx)),
      ((memStackOr_writeU64 _ hnwDest).readU32_outside hdat (by decide) hnotDest4).trans f2.2.1,
      fun x hx hx4 => ?_, SvmState.readU64_writeU64_same _ _ _⟩ fun t3 f3 => ?_
  rw [mem_writeU64_outside_span t2 _ x _ hnwDest (fun hw => hnotDest x hw hx)]
  exact f2.2.2 x hx hx4
  have c4 := fwd_rawStoreU64 (acc + ABI.accLamportsOffset) 0 t3 hnwAcc
  have hz4 : ∀ x : UInt64, inSpan acc.dataPtr PflOff.size x → acc.dataPtr.toNat + 4 ≤ x.toNat →
      (t3.writeU64 (acc + ABI.accLamportsOffset) 0).mem x = 0 := by
    intro x hx hx4
    rw [mem_writeU64_outside_span t3 _ x _ hnwAcc (fun hw => hnotAcc x hw hx)]
    exact f3.2.2.1 x hx hx4
  have hm4 : (t3.writeU64 (acc + ABI.accLamportsOffset) 0).readU32 acc.dataPtr =
      MAGIC_CLOSED := by
    have h := ((memStackOr_writeU64 0 hnwAcc).readU32_outside hdat (by decide) hnotAcc4).trans
      f3.2.1
    rwa [show PortfolioHeader.magicOff = 0 from rfl, u64_add_0] at h
  have hd4 : (t3.writeU64 (acc + ABI.accLamportsOffset) 0).readU64
        (dest + ABI.accLamportsOffset) =
      s.readU64 (dest + ABI.accLamportsOffset) + s.readU64 (acc + ABI.accLamportsOffset) :=
    (readU64_writeU64_disjoint_span t3 _ _ 0 hnwAcc hnwDest lay.disjLams).trans f3.2.2.2
  refine ⟨_, c4.run, fr64 f3.1 _ hnwAcc (fun x hx => Or.inr (Or.inr hx)), hm4, hz4, hd4,
    SvmState.readU64_writeU64_same _ _ _,
    readU64_zero_of_off hdat hz4 (by decide) (by decide),
    readU64_zero_of_off hdat hz4 (by decide) (by decide),
    readU64_zero_of_off hdat hz4 (by decide) (by decide),
    readU64_zero_of_off hdat hz4 (by decide) (by decide),
    legFlatAll_of_span_zero hdat hz4⟩

/-- Constructive execution of `handleCloseAccount` on an emptied flat portfolio. -/
theorem handleCloseAccount_exists (input progId : Ptr) (acc authority dest : AccountView)
    (ix : LeanSVM.ByteSlice) (s : SvmState)
    (hdr : CloseHdr s input acc authority dest progId ix) (lay : CloseLay acc dest) :
    ∃ u, handleCloseAccount input s = .ok () u ∧ ClosePost s u acc dest := by
  have hres : dest.resolveDup (UInt8.ofNat 1) authority PErr.aliasedAccounts s = .ok dest s :=
    (AccountView.resolveDup_ok_iff ..).mpr ⟨rfl, Or.inl ⟨hdr.ndDest, rfl⟩⟩
  have hndA : acc.requireNonDup PErr.aliasedAccounts s = .ok () s :=
    (AccountView.requireNonDup_ok_iff ..).mpr ⟨hdr.ndAcc, rfl⟩
  have hndAu : authority.requireNonDup PErr.aliasedAccounts s = .ok () s :=
    (AccountView.requireNonDup_ok_iff ..).mpr ⟨hdr.ndAuth, rfl⟩
  have hunpack : CloseAccountAccs.unpack input s = .ok (acc, authority, dest, ix, progId) s := by
    unfold CloseAccountAccs.unpack
    refine (bind_ok_iff ..).mpr ⟨(acc, authority, dest, ix, progId), s, hdr.parse3ok, ?_⟩
    show (do
      acc.requireNonDup PErr.aliasedAccounts
      authority.requireNonDup PErr.aliasedAccounts
      let a2 ← dest.resolveDup (UInt8.ofNat 1) authority PErr.aliasedAccounts
      pure (acc, authority, a2, ix, progId) : SolanaM _) s =
        .ok (acc, authority, dest, ix, progId) s
    refine (bind_ok_iff ..).mpr ⟨(), s, hndA, ?_⟩
    refine (bind_ok_iff ..).mpr ⟨(), s, hndAu, ?_⟩
    exact (bind_ok_iff ..).mpr ⟨dest, s, hres, rfl⟩
  unfold handleCloseAccount
  refine seq (Q := fun r t => r = (acc, authority, dest, ix, progId) ∧ t = s)
    ⟨_, s, hunpack, rfl, rfl⟩ fun r t hr => ?_
  rw [hr.1, hr.2]
  refine seq_u (Q := fun t => t = s)
    ⟨s, (requireSigner_ok_iff ..).mpr ⟨hdr.signer, rfl⟩, rfl⟩ fun t ht => ?_
  cases ht
  refine seq_u (Q := fun t => t = s)
    ⟨s, (requireWritable_ok_iff ..).mpr ⟨hdr.wAcc, rfl⟩, rfl⟩ fun t ht => ?_
  cases ht
  refine seq_u (Q := fun t => t = s)
    ⟨s, (requireWritable_ok_iff ..).mpr ⟨hdr.wDest, rfl⟩, rfl⟩ fun t ht => ?_
  cases ht
  refine seq_u (Q := fun t => t = s)
    ⟨s, (requireKeyNe_ok_iff ..).mpr ⟨hdr.keyNe, rfl⟩, rfl⟩ fun t ht => ?_
  cases ht
  refine seq_u (Q := fun t => t = s)
    ⟨s, (requireKeyEq_ok_iff ..).mpr ⟨hdr.ownerEq, rfl⟩, rfl⟩ fun t ht => ?_
  cases ht
  refine seq_ld rfl ?_
  refine seq_ld rfl ?_
  rw [hdr.dlen, hdr.magic]
  simp only [beq_self_eq_true, ↓reduceIte]
  refine seq_req rfl ?_
  refine seq_u (Q := fun t => t = s)
    ⟨s, (PortfolioHeader.require_owner_ok_iff ..).mpr ⟨hdr.owner, rfl⟩, rfl⟩ fun t ht => ?_
  cases ht
  refine seq_ld rfl ?_
  refine seq_ld rfl ?_
  refine seq_ld rfl ?_
  refine seq_ld rfl ?_
  refine seq_req (by simp [hdr.cap, hdr.lock, hdr.mm, hdr.im]) ?_
  refine seq_u (Q := fun t => t = s)
    ⟨s, Percolator.Core.Kernels.Specs.checkAllLegsFlatLoop_succeeds _ _ _
      (fun j _ hj => hdr.flat j hj), rfl⟩ fun t ht => ?_
  cases ht
  refine seq_ld rfl ?_
  exact closeTail_exists acc dest s lay hdr.noOverflow

/-- Constructive execution of `handleCloseAccount` when the owner reclaims rent
to their own wallet: the raw destination cursor is a duplicate stub with
marker `1`, so the unpacked (and credited) destination is the authority. -/
theorem handleCloseAccount_owner_exists (input progId : Ptr)
    (acc authority destStub : AccountView) (ix : LeanSVM.ByteSlice) (s : SvmState)
    (hdr : CloseOwnerHdr s input acc authority destStub progId ix)
    (lay : CloseLay acc authority) :
    ∃ u, handleCloseAccount input s = .ok () u ∧ ClosePost s u acc authority := by
  have hdupNe : s.mem destStub ≠ ABI.nonDupMarker := by
    rw [hdr.dupDest]
    decide
  have hres : destStub.resolveDup (UInt8.ofNat 1) authority PErr.aliasedAccounts s =
      .ok authority s :=
    (AccountView.resolveDup_ok_iff ..).mpr ⟨rfl, Or.inr ⟨hdupNe, hdr.dupDest, rfl⟩⟩
  have hndA : acc.requireNonDup PErr.aliasedAccounts s = .ok () s :=
    (AccountView.requireNonDup_ok_iff ..).mpr ⟨hdr.ndAcc, rfl⟩
  have hndAu : authority.requireNonDup PErr.aliasedAccounts s = .ok () s :=
    (AccountView.requireNonDup_ok_iff ..).mpr ⟨hdr.ndAuth, rfl⟩
  have hunpack : CloseAccountAccs.unpack input s =
      .ok (acc, authority, authority, ix, progId) s := by
    unfold CloseAccountAccs.unpack
    refine (bind_ok_iff ..).mpr ⟨(acc, authority, destStub, ix, progId), s, hdr.parse3ok, ?_⟩
    show (do
      acc.requireNonDup PErr.aliasedAccounts
      authority.requireNonDup PErr.aliasedAccounts
      let a2 ← destStub.resolveDup (UInt8.ofNat 1) authority PErr.aliasedAccounts
      pure (acc, authority, a2, ix, progId) : SolanaM _) s =
        .ok (acc, authority, authority, ix, progId) s
    refine (bind_ok_iff ..).mpr ⟨(), s, hndA, ?_⟩
    refine (bind_ok_iff ..).mpr ⟨(), s, hndAu, ?_⟩
    exact (bind_ok_iff ..).mpr ⟨authority, s, hres, rfl⟩
  unfold handleCloseAccount
  refine seq (Q := fun r t => r = (acc, authority, authority, ix, progId) ∧ t = s)
    ⟨_, s, hunpack, rfl, rfl⟩ fun r t hr => ?_
  rw [hr.1, hr.2]
  refine seq_u (Q := fun t => t = s)
    ⟨s, (requireSigner_ok_iff ..).mpr ⟨hdr.signer, rfl⟩, rfl⟩ fun t ht => ?_
  cases ht
  refine seq_u (Q := fun t => t = s)
    ⟨s, (requireWritable_ok_iff ..).mpr ⟨hdr.wAcc, rfl⟩, rfl⟩ fun t ht => ?_
  cases ht
  refine seq_u (Q := fun t => t = s)
    ⟨s, (requireWritable_ok_iff ..).mpr ⟨hdr.wAuth, rfl⟩, rfl⟩ fun t ht => ?_
  cases ht
  refine seq_u (Q := fun t => t = s)
    ⟨s, (requireKeyNe_ok_iff ..).mpr ⟨hdr.keyNe, rfl⟩, rfl⟩ fun t ht => ?_
  cases ht
  refine seq_u (Q := fun t => t = s)
    ⟨s, (requireKeyEq_ok_iff ..).mpr ⟨hdr.ownerEq, rfl⟩, rfl⟩ fun t ht => ?_
  cases ht
  refine seq_ld rfl ?_
  refine seq_ld rfl ?_
  rw [hdr.dlen, hdr.magic]
  simp only [beq_self_eq_true, ↓reduceIte]
  refine seq_req rfl ?_
  refine seq_u (Q := fun t => t = s)
    ⟨s, (PortfolioHeader.require_owner_ok_iff ..).mpr ⟨hdr.owner, rfl⟩, rfl⟩ fun t ht => ?_
  cases ht
  refine seq_ld rfl ?_
  refine seq_ld rfl ?_
  refine seq_ld rfl ?_
  refine seq_ld rfl ?_
  refine seq_req (by simp [hdr.cap, hdr.lock, hdr.mm, hdr.im]) ?_
  refine seq_u (Q := fun t => t = s)
    ⟨s, Percolator.Core.Kernels.Specs.checkAllLegsFlatLoop_succeeds _ _ _
      (fun j _ hj => hdr.flat j hj), rfl⟩ fun t ht => ?_
  cases ht
  refine seq_ld rfl ?_
  exact closeTail_exists acc authority s lay hdr.noOverflow

/-- Op 19 dispatch succeeds on an emptied flat portfolio, crediting the destination. -/
theorem op19_closeAccount_dispatch_exists (input progId : Ptr) (acc authority dest : AccountView)
    (ix : LeanSVM.ByteSlice) (n : UInt64) (s : SvmState)
    (hdr : CloseHdr s input acc authority dest progId ix) (lay : CloseLay acc dest)
    (hparseIx : Input.parseIxOnly input s = .ok (n, acc, ix, progId) s)
    (hlen : 1 ≤ ix.len.toNat) (hop : s.readU8 ix.ptr = 19) :
    ∃ u, Core.dispatch input s = .ok () u ∧ ClosePost s u acc dest := by
  obtain ⟨u, hu, hp⟩ := handleCloseAccount_exists input progId acc authority dest ix s hdr lay
  refine ⟨u, ?_, hp⟩
  rw [Percolator.Verify.TypedChainComposition.dispatch_eq_route hparseIx hlen, hop]
  exact hu

/-- Op 19 dispatch succeeds on an emptied flat portfolio when the owner is the
recipient (duplicate marker `1` on the raw destination cursor), crediting the
owner authority directly. -/
theorem op19_closeAccount_owner_dispatch_exists (input progId : Ptr)
    (acc authority destStub : AccountView) (ix : LeanSVM.ByteSlice) (n : UInt64)
    (s : SvmState) (hdr : CloseOwnerHdr s input acc authority destStub progId ix)
    (lay : CloseLay acc authority)
    (hparseIx : Input.parseIxOnly input s = .ok (n, acc, ix, progId) s)
    (hlen : 1 ≤ ix.len.toNat) (hop : s.readU8 ix.ptr = 19) :
    ∃ u, Core.dispatch input s = .ok () u ∧ ClosePost s u acc authority := by
  obtain ⟨u, hu, hp⟩ := handleCloseAccount_owner_exists input progId acc authority
    destStub ix s hdr lay
  refine ⟨u, ?_, hp⟩
  rw [Percolator.Verify.TypedChainComposition.dispatch_eq_route hparseIx hlen, hop]
  exact hu


/-! ## Concrete non-vacuity witness -/

private def witPk (n : UInt64) : Pubkey := ⟨n, 0, 0, 0⟩

private def witBase : Ptr := ACC_MEM_LO

private def witAcc : AccountView := witBase + 8

private def witAuth : AccountView := witAcc + 11312

private def witDest : AccountView := witAuth + 10336

private def witAfter : Ptr := witDest + 10336

private def witIx : LeanSVM.ByteSlice := { ptr := witAfter + 8, len := 1 }

private def witProg : Ptr := witAfter + 8 + 1

private def witHdrByte (sgn wr : UInt8) (lam dlen : UInt64) (key owner : Pubkey)
    (off : Nat) : UInt8 :=
  if off = 0 then ABI.nonDupMarker
  else if off = 1 then sgn
  else if off = 2 then wr
  else if off < 8 then 0
  else if off < 40 then pubkeyByte key (off - 8)
  else if off < 72 then pubkeyByte owner (off - 40)
  else if off < 80 then u64Byte lam (off - 72)
  else if off < 88 then u64Byte dlen (off - 80)
  else 0

private def witDataByte (rel : Nat) : UInt8 :=
  if rel < 4 then u64Byte (UInt64.ofNat MAGIC_PORTFOLIO.toNat) rel
  else if rel < 56 then 0
  else if rel < 88 then pubkeyByte (witPk 777) (rel - 56)
  else 0

private def witAccByte (off : Nat) : UInt8 :=
  if off < 88 then witHdrByte 0 1 1000 976 (witPk 11) (witPk 99) off
  else witDataByte (off - 88)

private def witMem (x : UInt64) : UInt8 :=
  let o := x.toNat - witBase.toNat
  if o < 8 then u64Byte 3 o
  else if o < 11320 then witAccByte (o - 8)
  else if o < 21656 then witHdrByte 1 0 0 0 (witPk 777) (witPk 0) (o - 11320)
  else if o < 31992 then witHdrByte 0 1 5 0 (witPk 22) (witPk 0) (o - 21656)
  else if o < 32000 then u64Byte 1 (o - 31992)
  else if o = 32000 then 19
  else if o < 32033 then pubkeyByte (witPk 99) (o - 32001)
  else 0

private def witState : SvmState := { mem := witMem }

private theorem witNextAcc : AccountView.nextCursor witAcc witState =
    .ok witAuth witState := by
  unfold AccountView.nextCursor
  refine (bind_ok_iff ..).mpr ⟨ABI.nonDupMarker, witState, ?_, ?_⟩
  · unfold rawLoadU8
    rw [show witState.readU8 witAcc = ABI.nonDupMarker from by decide +kernel]
  · simp only [beq_self_eq_true, ↓reduceIte]
    refine (bind_ok_iff ..).mpr ⟨976, witState, ?_, ?_⟩
    · unfold rawLoadU64
      rw [show witState.readU64 (witAcc + ABI.accDataLenOffset) = 976 from by
        decide +kernel]
    · rw [show (976 : UInt64) + ABI.accStrideRoundAdd &&& ABI.align8Mask = 11312 by
        decide]
      rfl

private theorem witNextAuth : AccountView.nextCursor witAuth witState =
    .ok witDest witState := by
  unfold AccountView.nextCursor
  refine (bind_ok_iff ..).mpr ⟨ABI.nonDupMarker, witState, ?_, ?_⟩
  · unfold rawLoadU8
    rw [show witState.readU8 witAuth = ABI.nonDupMarker from by decide +kernel]
  · simp only [beq_self_eq_true, ↓reduceIte]
    refine (bind_ok_iff ..).mpr ⟨0, witState, ?_, ?_⟩
    · unfold rawLoadU64
      rw [show witState.readU64 (witAuth + ABI.accDataLenOffset) = 0 from by
        decide +kernel]
    · rw [show (0 : UInt64) + ABI.accStrideRoundAdd &&& ABI.align8Mask = 10336 by
        decide]
      rfl

private theorem witNextDest : AccountView.nextCursor witDest witState =
    .ok witAfter witState := by
  unfold AccountView.nextCursor
  refine (bind_ok_iff ..).mpr ⟨ABI.nonDupMarker, witState, ?_, ?_⟩
  · unfold rawLoadU8
    rw [show witState.readU8 witDest = ABI.nonDupMarker from by decide +kernel]
  · simp only [beq_self_eq_true, ↓reduceIte]
    refine (bind_ok_iff ..).mpr ⟨0, witState, ?_, ?_⟩
    · unfold rawLoadU64
      rw [show witState.readU64 (witDest + ABI.accDataLenOffset) = 0 from by
        decide +kernel]
    · rw [show (0 : UInt64) + ABI.accStrideRoundAdd &&& ABI.align8Mask = 10336 by
        decide]
      rfl

private theorem witSkip0 : Input.skipAccounts witAfter 0 witState =
    .ok witAfter witState := by
  unfold Input.skipAccounts
  simp only [↓reduceDIte]
  rfl

private theorem witParse3 : Input.parse3 witBase witState =
    .ok (witAcc, witAuth, witDest, witIx, witProg) witState := by
  unfold Input.parse3
  refine (bind_ok_iff ..).mpr ⟨3, witState, ?_, ?_⟩
  · unfold Input.numAccounts rawLoadU64
    rw [show witState.readU64 witBase = 3 from by decide +kernel]
  refine (bind_ok_iff ..).mpr ⟨(), witState, require_succeeds _ _ _ (by decide), ?_⟩
  refine (bind_ok_iff ..).mpr ⟨witAuth, witState, witNextAcc, ?_⟩
  refine (bind_ok_iff ..).mpr ⟨witDest, witState, witNextAuth, ?_⟩
  refine (bind_ok_iff ..).mpr ⟨witAfter, witState, witNextDest, ?_⟩
  refine (bind_ok_iff ..).mpr ⟨witAfter, witState, witSkip0, ?_⟩
  refine (bind_ok_iff ..).mpr ⟨1, witState, ?_, rfl⟩
  unfold rawLoadU64
  rw [show witState.readU64 witAfter = 1 from by decide +kernel]

private theorem witSkip3 : Input.skipAccounts witAcc 3 witState =
    .ok witAfter witState := by
  unfold Input.skipAccounts
  rw [dite_eq_right (by decide : ¬ ((3 : UInt64) = 0))]
  refine (bind_ok_iff ..).mpr ⟨witAuth, witState, witNextAcc, ?_⟩
  unfold Input.skipAccounts
  rw [dite_eq_right (by decide : ¬ (((3 : UInt64) - 1) = 0))]
  refine (bind_ok_iff ..).mpr ⟨witDest, witState, witNextAuth, ?_⟩
  unfold Input.skipAccounts
  rw [dite_eq_right (by decide : ¬ (((3 : UInt64) - 1 - 1) = 0))]
  refine (bind_ok_iff ..).mpr ⟨witAfter, witState, witNextDest, ?_⟩
  exact witSkip0

private theorem witParseIx : Input.parseIxOnly witBase witState =
    .ok (3, witAcc, witIx, witProg) witState := by
  unfold Input.parseIxOnly
  refine (bind_ok_iff ..).mpr ⟨3, witState, ?_, ?_⟩
  · unfold Input.numAccounts rawLoadU64
    rw [show witState.readU64 witBase = 3 from by decide +kernel]
  refine (bind_ok_iff ..).mpr ⟨witAfter, witState, witSkip3, ?_⟩
  refine (bind_ok_iff ..).mpr ⟨1, witState, ?_, rfl⟩
  unfold rawLoadU64
  rw [show witState.readU64 witAfter = 1 from by decide +kernel]

private theorem witFlat : legFlatAll witState witAcc.dataPtr := by
  intro j hj
  have hjeq : j = UInt64.ofNat j.toNat := by
    apply UInt64.toNat_inj.mp
    rw [UInt64.toNat_ofNat']
    exact (Nat.mod_eq_of_lt (by omega : j.toNat < 2 ^ 64)).symm
  rw [hjeq]
  have hcases : j.toNat = 0 ∨ j.toNat = 1 ∨ j.toNat = 2 ∨ j.toNat = 3 ∨
      j.toNat = 4 ∨ j.toNat = 5 ∨ j.toNat = 6 ∨ j.toNat = 7 := by omega
  rcases hcases with h | h | h | h | h | h | h | h
  all_goals rw [h]
  all_goals refine ⟨by decide +kernel, by decide +kernel⟩

private theorem witDisjAccLam :
    spansDisjoint (witAcc + ABI.accLamportsOffset) 8 witAcc.dataPtr PflOff.size := by
  unfold spansDisjoint
  have e1 : (witAcc + ABI.accLamportsOffset).toNat = 17179869184 + 80 := rfl
  have e2 : witAcc.dataPtr.toNat = 17179869184 + 96 := rfl
  have e3 : (8 : UInt64).toNat = 8 := rfl
  have e4 : PflOff.size.toNat = 976 := rfl
  rw [e1, e2, e3, e4]
  omega

private theorem witDisjDestLam :
    spansDisjoint (witDest + ABI.accLamportsOffset) 8 witAcc.dataPtr PflOff.size := by
  unfold spansDisjoint
  have e1 : (witDest + ABI.accLamportsOffset).toNat = 17179869184 + 21728 := rfl
  have e2 : witAcc.dataPtr.toNat = 17179869184 + 96 := rfl
  have e3 : (8 : UInt64).toNat = 8 := rfl
  have e4 : PflOff.size.toNat = 976 := rfl
  rw [e1, e2, e3, e4]
  omega

private theorem witDisjLams :
    spansDisjoint (witAcc + ABI.accLamportsOffset) 8
      (witDest + ABI.accLamportsOffset) 8 := by
  unfold spansDisjoint
  have e1 : (witAcc + ABI.accLamportsOffset).toNat = 17179869184 + 80 := rfl
  have e2 : (witDest + ABI.accLamportsOffset).toNat = 17179869184 + 21728 := rfl
  have e3 : (8 : UInt64).toNat = 8 := rfl
  rw [e1, e2, e3]
  omega

private theorem witLay : CloseLay witAcc witDest where
  dataSpan := ⟨by decide +kernel, by decide +kernel⟩
  accSpan := ⟨by decide +kernel, by decide +kernel⟩
  destSpan := ⟨by decide +kernel, by decide +kernel⟩
  disjAccLam := witDisjAccLam
  disjDestLam := witDisjDestLam
  disjLams := witDisjLams

private theorem witHdr : CloseHdr witState witBase witAcc witAuth witDest witProg witIx where
  parse3ok := witParse3
  ndAcc := by decide +kernel
  ndAuth := by decide +kernel
  ndDest := by decide +kernel
  signer := by decide +kernel
  wAcc := by decide +kernel
  wDest := by decide +kernel
  keyNe := by decide +kernel
  ownerEq := by decide +kernel
  dlen := by decide +kernel
  magic := by decide +kernel
  owner := by decide +kernel
  cap := by decide +kernel
  lock := by decide +kernel
  mm := by decide +kernel
  im := by decide +kernel
  flat := witFlat
  noOverflow := by decide +kernel

/-- Concrete non-vacuity witness for op 19 on an emptied flat portfolio. -/
theorem closeAccount_concrete_witness : ∃ u, Core.dispatch witBase witState =
    .ok () u ∧ ClosePost witState u witAcc witDest ∧
    u.readU64 (witDest + ABI.accLamportsOffset) = 1005 ∧
    u.readU64 (witAcc + ABI.accLamportsOffset) = 0 ∧
    u.readU32 witAcc.dataPtr = MAGIC_CLOSED := by
  obtain ⟨u, hu, hp⟩ := op19_closeAccount_dispatch_exists witBase witProg witAcc
    witAuth witDest witIx 3 witState witHdr witLay witParseIx (by decide)
    (by decide +kernel)
  refine ⟨u, hu, hp, ?_, hp.2.2.2.2.1, hp.2.1⟩
  rw [hp.2.2.2.1]
  decide +kernel

private def witOwnerAfter : Ptr := witDest + 8

private def witOwnerIx : LeanSVM.ByteSlice := { ptr := witOwnerAfter + 8, len := 1 }

private def witOwnerProg : Ptr := witOwnerAfter + 8 + 1

private def witOwnerMem (x : UInt64) : UInt8 :=
  let o := x.toNat - witBase.toNat
  if o < 8 then u64Byte 3 o
  else if o < 11320 then witAccByte (o - 8)
  else if o < 21656 then witHdrByte 1 1 5 0 (witPk 777) (witPk 0) (o - 11320)
  else if o = 21656 then UInt8.ofNat 1
  else if o < 21664 then 0
  else if o < 21672 then u64Byte 1 (o - 21664)
  else if o = 21672 then 19
  else if o < 21705 then pubkeyByte (witPk 99) (o - 21673)
  else 0

private def witOwnerState : SvmState := { mem := witOwnerMem }

private theorem witOwnerNextAcc : AccountView.nextCursor witAcc witOwnerState =
    .ok witAuth witOwnerState := by
  unfold AccountView.nextCursor
  refine (bind_ok_iff ..).mpr ⟨ABI.nonDupMarker, witOwnerState, ?_, ?_⟩
  · unfold rawLoadU8
    rw [show witOwnerState.readU8 witAcc = ABI.nonDupMarker from by decide +kernel]
  · simp only [beq_self_eq_true, ↓reduceIte]
    refine (bind_ok_iff ..).mpr ⟨976, witOwnerState, ?_, ?_⟩
    · unfold rawLoadU64
      rw [show witOwnerState.readU64 (witAcc + ABI.accDataLenOffset) = 976 from by
        decide +kernel]
    · rw [show (976 : UInt64) + ABI.accStrideRoundAdd &&& ABI.align8Mask = 11312 by
        decide]
      rfl

private theorem witOwnerNextAuth : AccountView.nextCursor witAuth witOwnerState =
    .ok witDest witOwnerState := by
  unfold AccountView.nextCursor
  refine (bind_ok_iff ..).mpr ⟨ABI.nonDupMarker, witOwnerState, ?_, ?_⟩
  · unfold rawLoadU8
    rw [show witOwnerState.readU8 witAuth = ABI.nonDupMarker from by decide +kernel]
  · simp only [beq_self_eq_true, ↓reduceIte]
    refine (bind_ok_iff ..).mpr ⟨0, witOwnerState, ?_, ?_⟩
    · unfold rawLoadU64
      rw [show witOwnerState.readU64 (witAuth + ABI.accDataLenOffset) = 0 from by
        decide +kernel]
    · rw [show (0 : UInt64) + ABI.accStrideRoundAdd &&& ABI.align8Mask = 10336 by
        decide]
      rfl

private theorem witOwnerNextDest : AccountView.nextCursor witDest witOwnerState =
    .ok witOwnerAfter witOwnerState := by
  rw [AccountView.nextCursor_exact]
  have hne : witOwnerState.mem witDest ≠ ABI.nonDupMarker := by decide +kernel
  rw [ite_eq_right hne]
  rfl

private theorem witOwnerSkip0 : Input.skipAccounts witOwnerAfter 0 witOwnerState =
    .ok witOwnerAfter witOwnerState := by
  unfold Input.skipAccounts
  simp only [↓reduceDIte]
  rfl

private theorem witOwnerParse3 : Input.parse3 witBase witOwnerState =
    .ok (witAcc, witAuth, witDest, witOwnerIx, witOwnerProg) witOwnerState := by
  unfold Input.parse3
  refine (bind_ok_iff ..).mpr ⟨3, witOwnerState, ?_, ?_⟩
  · unfold Input.numAccounts rawLoadU64
    rw [show witOwnerState.readU64 witBase = 3 from by decide +kernel]
  refine (bind_ok_iff ..).mpr ⟨(), witOwnerState, require_succeeds _ _ _ (by decide), ?_⟩
  refine (bind_ok_iff ..).mpr ⟨witAuth, witOwnerState, witOwnerNextAcc, ?_⟩
  refine (bind_ok_iff ..).mpr ⟨witDest, witOwnerState, witOwnerNextAuth, ?_⟩
  refine (bind_ok_iff ..).mpr ⟨witOwnerAfter, witOwnerState, witOwnerNextDest, ?_⟩
  refine (bind_ok_iff ..).mpr ⟨witOwnerAfter, witOwnerState, witOwnerSkip0, ?_⟩
  refine (bind_ok_iff ..).mpr ⟨1, witOwnerState, ?_, rfl⟩
  unfold rawLoadU64
  rw [show witOwnerState.readU64 witOwnerAfter = 1 from by decide +kernel]

private theorem witOwnerSkip3 : Input.skipAccounts witAcc 3 witOwnerState =
    .ok witOwnerAfter witOwnerState := by
  unfold Input.skipAccounts
  rw [dite_eq_right (by decide : ¬ ((3 : UInt64) = 0))]
  refine (bind_ok_iff ..).mpr ⟨witAuth, witOwnerState, witOwnerNextAcc, ?_⟩
  unfold Input.skipAccounts
  rw [dite_eq_right (by decide : ¬ (((3 : UInt64) - 1) = 0))]
  refine (bind_ok_iff ..).mpr ⟨witDest, witOwnerState, witOwnerNextAuth, ?_⟩
  unfold Input.skipAccounts
  rw [dite_eq_right (by decide : ¬ (((3 : UInt64) - 1 - 1) = 0))]
  refine (bind_ok_iff ..).mpr ⟨witOwnerAfter, witOwnerState, witOwnerNextDest, ?_⟩
  exact witOwnerSkip0

private theorem witOwnerParseIx : Input.parseIxOnly witBase witOwnerState =
    .ok (3, witAcc, witOwnerIx, witOwnerProg) witOwnerState := by
  unfold Input.parseIxOnly
  refine (bind_ok_iff ..).mpr ⟨3, witOwnerState, ?_, ?_⟩
  · unfold Input.numAccounts rawLoadU64
    rw [show witOwnerState.readU64 witBase = 3 from by decide +kernel]
  refine (bind_ok_iff ..).mpr ⟨witOwnerAfter, witOwnerState, witOwnerSkip3, ?_⟩
  refine (bind_ok_iff ..).mpr ⟨1, witOwnerState, ?_, rfl⟩
  unfold rawLoadU64
  rw [show witOwnerState.readU64 witOwnerAfter = 1 from by decide +kernel]

private theorem witOwnerFlat : legFlatAll witOwnerState witAcc.dataPtr := by
  intro j hj
  have hjeq : j = UInt64.ofNat j.toNat := by
    apply UInt64.toNat_inj.mp
    rw [UInt64.toNat_ofNat']
    exact (Nat.mod_eq_of_lt (by omega : j.toNat < 2 ^ 64)).symm
  rw [hjeq]
  have hcases : j.toNat = 0 ∨ j.toNat = 1 ∨ j.toNat = 2 ∨ j.toNat = 3 ∨
      j.toNat = 4 ∨ j.toNat = 5 ∨ j.toNat = 6 ∨ j.toNat = 7 := by omega
  rcases hcases with h | h | h | h | h | h | h | h
  all_goals rw [h]
  all_goals refine ⟨by decide +kernel, by decide +kernel⟩

private theorem witOwnerDisjAccLam :
    spansDisjoint (witAcc + ABI.accLamportsOffset) 8 witAcc.dataPtr PflOff.size := by
  unfold spansDisjoint
  have e1 : (witAcc + ABI.accLamportsOffset).toNat = 17179869184 + 80 := rfl
  have e2 : witAcc.dataPtr.toNat = 17179869184 + 96 := rfl
  have e3 : (8 : UInt64).toNat = 8 := rfl
  have e4 : PflOff.size.toNat = 976 := rfl
  rw [e1, e2, e3, e4]
  omega

private theorem witOwnerDisjAuthLam :
    spansDisjoint (witAuth + ABI.accLamportsOffset) 8 witAcc.dataPtr PflOff.size := by
  unfold spansDisjoint
  have e1 : (witAuth + ABI.accLamportsOffset).toNat = 17179869184 + 11392 := rfl
  have e2 : witAcc.dataPtr.toNat = 17179869184 + 96 := rfl
  have e3 : (8 : UInt64).toNat = 8 := rfl
  have e4 : PflOff.size.toNat = 976 := rfl
  rw [e1, e2, e3, e4]
  omega

private theorem witOwnerDisjLams :
    spansDisjoint (witAcc + ABI.accLamportsOffset) 8
      (witAuth + ABI.accLamportsOffset) 8 := by
  unfold spansDisjoint
  have e1 : (witAcc + ABI.accLamportsOffset).toNat = 17179869184 + 80 := rfl
  have e2 : (witAuth + ABI.accLamportsOffset).toNat = 17179869184 + 11392 := rfl
  have e3 : (8 : UInt64).toNat = 8 := rfl
  rw [e1, e2, e3]
  omega

private theorem witOwnerLay : CloseLay witAcc witAuth where
  dataSpan := ⟨by decide +kernel, by decide +kernel⟩
  accSpan := ⟨by decide +kernel, by decide +kernel⟩
  destSpan := ⟨by decide +kernel, by decide +kernel⟩
  disjAccLam := witOwnerDisjAccLam
  disjDestLam := witOwnerDisjAuthLam
  disjLams := witOwnerDisjLams

private theorem witOwnerHdr : CloseOwnerHdr witOwnerState witBase witAcc witAuth witDest
    witOwnerProg witOwnerIx where
  parse3ok := witOwnerParse3
  ndAcc := by decide +kernel
  ndAuth := by decide +kernel
  dupDest := by decide +kernel
  signer := by decide +kernel
  wAcc := by decide +kernel
  wAuth := by decide +kernel
  keyNe := by decide +kernel
  ownerEq := by decide +kernel
  dlen := by decide +kernel
  magic := by decide +kernel
  owner := by decide +kernel
  cap := by decide +kernel
  lock := by decide +kernel
  mm := by decide +kernel
  im := by decide +kernel
  flat := witOwnerFlat
  noOverflow := by decide +kernel

/-- Concrete non-vacuity witness for op 19 with the owner as recipient: the
raw destination cursor is a duplicate stub with marker `1`, and owner `777`
receives the portfolio `1000` lamports plus their own `5` directly. -/
theorem closeAccount_owner_concrete_witness : ∃ u, Core.dispatch witBase witOwnerState =
    .ok () u ∧ ClosePost witOwnerState u witAcc witAuth ∧
    u.readU64 (witAuth + ABI.accLamportsOffset) = 1005 ∧
    u.readU64 (witAcc + ABI.accLamportsOffset) = 0 ∧
    u.readU32 witAcc.dataPtr = MAGIC_CLOSED ∧
    witOwnerState.mem witDest = UInt8.ofNat 1 ∧
    readPubkey witOwnerState (witAuth + ABI.accKeyOffset) = witPk 777 := by
  obtain ⟨u, hu, hp⟩ := op19_closeAccount_owner_dispatch_exists witBase witOwnerProg witAcc
    witAuth witDest witOwnerIx 3 witOwnerState witOwnerHdr witOwnerLay witOwnerParseIx
    (by decide) (by decide +kernel)
  refine ⟨u, hu, hp, ?_, hp.2.2.2.2.1, hp.2.1, by decide +kernel, by decide +kernel⟩
  rw [hp.2.2.2.1]
  decide +kernel

end Percolator.Verify.TypedCloseAccountExists

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedCloseAccountExists."
