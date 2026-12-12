import Percolator.Verify.TypedInsWithdrawExists
import Percolator.Verify.TypedReduceOnlyForwardStep
import LeanSVM.Verify.TxForward

namespace Percolator.Verify.TypedInsRequestCloseExists

open LeanSVM hiding addU64At subU64At requireNonDup requireSigner
  requireWritable requireKeyEq requireKeyNe getClockSlot
open LeanSVM.Input LeanSVM.Math LeanSVM.Verify LeanSVM.Verify.TxForward
  LeanSVM.Verify.MathSpecs LeanSVM.Verify.DoStep
open Percolator Percolator.InsuranceModule
open Percolator.Verify.TypedInsWithdrawExists
open Percolator.Verify.TypedReduceOnlyForwardStep (seq seq_pure)
open LeanSVM.Verify.WireAuto.CpiBufAuto (inAccMem)

/-- Hypotheses for `handleCloseReceipt_exists`: the parsed two-account input, every
    guard of `handleCloseReceipt` as a decidable fact at `s`, no lamport overflow, and
    the account-memory layout with pairwise disjoint lamport/data spans. -/
structure CloseHyps (s : SvmState) (input : Ptr) (receipt owner : AccountView)
    (ix : LeanSVM.ByteSlice) (progId : Ptr) : Prop where
  parsed : Input.parseStrict2 input PErr.aliasedAccounts s =
    .ok (receipt, owner, ix, progId) s
  wRec : (s.readU8 (receipt + ABI.accIsWritableOffset) != 0) = true
  wOwn : (s.readU8 (owner + ABI.accIsWritableOffset) != 0) = true
  signer : (s.readU8 (owner + ABI.accIsSignerOffset) != 0) = true
  ownRec : decide (readPubkey s receipt.ownerPtr = readPubkey s progId) = true
  lenRec : (s.readU64 (receipt + ABI.accDataLenOffset) == InsRecOff.size) = true
  magic : (s.readU32 (receipt.dataPtr + InsRecOff.magic) == MAGIC_INS_RECPT) = true
  ownKey : decide (readPubkey s (receipt.dataPtr + InsRecOff.owner) =
    readPubkey s owner.keyPtr) = true
  shares0 : (s.readU64 (receipt.dataPtr + InsRecOff.shares) == 0) = true
  pend0 : (s.readU64 (receipt.dataPtr + InsRecOff.pendingWithdrawShares) == 0) = true
  fitLam : (s.readU64 (owner + ABI.accLamportsOffset)).toNat +
    (s.readU64 (receipt + ABI.accLamportsOffset)).toNat < 2 ^ 64
  layRec : inAccMem receipt.dataPtr 136
  fitZero : receipt.dataPtr.toNat + (0 : UInt64).toNat +
    (InsRecOff.size >>> 3).toNat * 8 < 2 ^ 64
  fitMag : (receipt.dataPtr + InsRecOff.magic).toNat + 4 ≤ 2 ^ 64
  fitOwnLam : (owner + ABI.accLamportsOffset).toNat + 8 ≤ 2 ^ 64
  fitRecLam : (receipt + ABI.accLamportsOffset).toNat + 8 ≤ 2 ^ 64
  layOwnH : inAccMem owner 88
  layRecH : inAccMem receipt 88
  disjOwn : (owner + ABI.accLamportsOffset).toNat + 8 ≤ receipt.dataPtr.toNat ∨
    receipt.dataPtr.toNat + 136 ≤ (owner + ABI.accLamportsOffset).toNat
  disjRecLam : (receipt + ABI.accLamportsOffset).toNat + 8 ≤ receipt.dataPtr.toNat ∨
    receipt.dataPtr.toNat + 136 ≤ (receipt + ABI.accLamportsOffset).toNat
  disjLams : (owner + ABI.accLamportsOffset).toNat + 8 ≤
      (receipt + ABI.accLamportsOffset).toNat ∨
    (receipt + ABI.accLamportsOffset).toNat + 8 ≤ (owner + ABI.accLamportsOffset).toNat

/-- Footprint of `handleCloseReceipt`: receipt data and the two lamport words. -/
def CloseWall (receipt owner : AccountView) (x : Ptr) : Prop :=
  inSpan receipt.dataPtr InsRecOff.size x ∨
  inSpan (owner + ABI.accLamportsOffset) 8 x ∨
  inSpan (receipt + ABI.accLamportsOffset) 8 x

/-- Post-state of `handleCloseReceipt`: receipt zeroed and stamped closed, its rent
    lamports credited exactly to the owner. -/
def ClosePost (s s1 : SvmState) (receipt owner : AccountView) : Prop :=
  MemStackOr s s1 (CloseWall receipt owner) ∧
  s1.readU32 (receipt.dataPtr + InsRecOff.magic) = MAGIC_CLOSED ∧
  s1.readU64 (receipt.dataPtr + InsRecOff.shares) = 0 ∧
  s1.readU64 (receipt.dataPtr + InsRecOff.pendingWithdrawShares) = 0 ∧
  (∀ x, inSpan (receipt.dataPtr + 4) 132 x → s1.mem x = 0) ∧
  s1.readU64 (receipt + ABI.accLamportsOffset) = 0 ∧
  s1.readU64 (owner + ABI.accLamportsOffset) =
    s.readU64 (owner + ABI.accLamportsOffset) +
      s.readU64 (receipt + ABI.accLamportsOffset)

/-- Constructive existence of `handleCloseReceipt` for an emptied receipt
    (`shares = 0`, `pendingShares = 0`) signed by its owner. -/
theorem handleCloseReceipt_exists {s : SvmState} {input : Ptr}
    {receipt owner : AccountView} {ix : LeanSVM.ByteSlice} {progId : Ptr}
    (H : CloseHyps s input receipt owner ix progId) :
    ∃ s1, handleCloseReceipt input s = .ok () s1 ∧ ClosePost s s1 receipt owner := by
  obtain ⟨hp, hwR, hwO, hsO, hoR, hlen, hmag, hown, hsh, hpend, hfit, hlR, hfz, hfM, hfOL,
    hfRL, hlO, hlH, hdO, hdR, hdL⟩ := H
  have eo : ABI.accLamportsOffset.toNat = 72 := rfl
  have e8 : (8 : UInt64).toNat = 8 := rfl
  have e4 : (4 : UInt64).toNat = 4 := rfl
  have esh : InsRecOff.shares.toNat = 8 := rfl
  have epend : InsRecOff.pendingWithdrawShares.toNat = 88 := rfl
  have emag : InsRecOff.magic.toNat = 0 := rfl
  have hrOff : ∀ off : UInt64, off.toNat ≤ 136 →
      (receipt.dataPtr + off).toNat = receipt.dataPtr.toNat + off.toNat :=
    fun off ho => u64_add_toNat_noWrap (by
      have h2 := hlR.2
      omega)
  have hown72 : (owner + ABI.accLamportsOffset).toNat =
      owner.toNat + ABI.accLamportsOffset.toNat :=
    u64_add_toNat_noWrap (by
      have h2 := hlO.2
      omega)
  have hrec72 : (receipt + ABI.accLamportsOffset).toNat =
      receipt.toNat + ABI.accLamportsOffset.toNat :=
    u64_add_toNat_noWrap (by
      have h2 := hlH.2
      omega)
  have h136 : (InsRecOff.size >>> 3).toNat * 8 = 136 := rfl
  have hsz : InsRecOff.size.toNat = 136 := rfl
  unfold handleCloseReceipt
  show ∃ u, _ ∧ _
  iterate 18 svm_fwd_step using [fwd_of_eq hp,
    fwd_zeroWords receipt.dataPtr 0 (InsRecOff.size >>> 3) s hfz]
  rename_i _zU w _zCert _zPost _zSp zByte zWord zMem
  have hzWall : MemStackOr s w (CloseWall receipt owner) := by
    refine zMem.weaken fun x hx => ?_
    unfold inSpanNat at hx
    rw [u64_add_0, h136] at hx
    unfold CloseWall
    exact Or.inl ⟨hx.1, by
      rw [hsz]
      exact hx.2⟩
  refine seq (Q := fun _ t => t = w.writeU32 (receipt.dataPtr + InsRecOff.magic) MAGIC_CLOSED)
    ⟨(), w.writeU32 (receipt.dataPtr + InsRecOff.magic) MAGIC_CLOSED,
      (fwd_storeU32 receipt.dataPtr InsRecOff.magic MAGIC_CLOSED w hfM).run, rfl⟩ ?_
  intro _ t1 ht1
  subst ht1
  let t1 := w.writeU32 (receipt.dataPtr + InsRecOff.magic) MAGIC_CLOSED
  have hf1' : MemStackOr s t1
      (fun x => inSpan (receipt.dataPtr + InsRecOff.magic) 4 x ∨
        inSpanNat (receipt.dataPtr + 0) ((InsRecOff.size >>> 3).toNat * 8) x) :=
    (zMem.trans_union (WireAuto.CpiBufAuto.memStackOr_writeU32 MAGIC_CLOSED hfM)).weaken
      fun x hx => hx.elim Or.inr Or.inl
  have hf1Wall : MemStackOr s t1 (CloseWall receipt owner) :=
    (hzWall.trans_union (WireAuto.CpiBufAuto.memStackOr_writeU32 MAGIC_CLOSED hfM)).weaken
      fun x hx => by
        rcases hx with hx | hx
        · exact hx
        · unfold inSpan at hx
          rw [hrOff InsRecOff.magic (by decide)] at hx
          exact Or.inl ⟨by omega, by
            rw [hsz]
            omega⟩
  have hownM : inAccMem (owner + ABI.accLamportsOffset) 8 :=
    WireAuto.CpiBufAuto.inAccMem_sub hlO (off := ABI.accLamportsOffset) (w := 8) (by decide)
  have hrecM : inAccMem (receipt + ABI.accLamportsOffset) 8 :=
    WireAuto.CpiBufAuto.inAccMem_sub hlH (off := ABI.accLamportsOffset) (w := 8) (by decide)
  have havOwn : WireAuto.CpiBufAuto.Avoids (owner + ABI.accLamportsOffset) 8
      (fun x => inSpan (receipt.dataPtr + InsRecOff.magic) 4 x ∨
        inSpanNat (receipt.dataPtr + 0) ((InsRecOff.size >>> 3).toNat * 8) x) := by
    intro x hx hw
    unfold inSpan at hx
    rw [hown72] at hx
    rcases hw with hw | hw
    · unfold inSpan at hw
      rw [hrOff InsRecOff.magic (by decide)] at hw
      rcases hdO with h | h
      · omega
      · omega
    · unfold inSpanNat at hw
      rw [u64_add_0, h136] at hw
      rcases hdO with h | h
      · omega
      · omega
  have havRec : WireAuto.CpiBufAuto.Avoids (receipt + ABI.accLamportsOffset) 8
      (fun x => inSpan (receipt.dataPtr + InsRecOff.magic) 4 x ∨
        inSpanNat (receipt.dataPtr + 0) ((InsRecOff.size >>> 3).toNat * 8) x) := by
    intro x hx hw
    unfold inSpan at hx
    rw [hrec72] at hx
    rcases hw with hw | hw
    · unfold inSpan at hw
      rw [hrOff InsRecOff.magic (by decide)] at hw
      rcases hdR with h | h
      · omega
      · omega
    · unfold inSpanNat at hw
      rw [u64_add_0, h136] at hw
      rcases hdR with h | h
      · omega
      · omega
  let own1 := t1.readU64 (owner + ABI.accLamportsOffset)
  let rec1 := t1.readU64 (receipt + ABI.accLamportsOffset)
  have hOwn1 : own1 = s.readU64 (owner + ABI.accLamportsOffset) :=
    WireAuto.CpiBufAuto.readU64_outside_writes hf1' hownM havOwn
  have hRec1 : rec1 = s.readU64 (receipt + ABI.accLamportsOffset) :=
    WireAuto.CpiBufAuto.readU64_outside_writes hf1' hrecM havRec
  have hfit1 : own1.toNat + rec1.toNat < 2 ^ 64 := by
    rw [hOwn1, hRec1]
    exact hfit
  let t2 := t1.writeU64 (owner + ABI.accLamportsOffset) (own1 + rec1)
  let t3 := t2.writeU64 (receipt + ABI.accLamportsOffset) 0
  obtain ⟨u3, hlog, hmem3, _hsp3⟩ := log_run EVT_INS_CLOSE rec1 0 0 0 t3
  have e1 : receipt.lamports t1 = .ok rec1 t1 := rfl
  have e2 : owner.lamports t1 = .ok own1 t1 := rfl
  have e3 : checkedAdd64 own1 rec1 t1 = .ok (own1 + rec1) t1 :=
    (fwd_checkedAdd64 own1 rec1 t1 hfit1).run
  have e4 : owner.setLamports (own1 + rec1) t1 = .ok () t2 := rfl
  have e5 : receipt.setLamports 0 t2 = .ok () t3 := rfl
  have hf2 : MemStackOr t1 t2 (inSpan (owner + ABI.accLamportsOffset) 8) :=
    WireAuto.CpiBufAuto.memStackOr_writeU64 (own1 + rec1) hfOL
  have hf3 : MemStackOr t2 t3 (inSpan (receipt + ABI.accLamportsOffset) 8) :=
    WireAuto.CpiBufAuto.memStackOr_writeU64 0 hfRL
  have hfWall : MemStackOr s t3 (CloseWall receipt owner) :=
    ((hf1Wall.trans_union hf2).trans_union hf3).weaken fun x hx => by
      rcases hx with (hx | hx) | hx
      · exact hx
      · exact Or.inr (Or.inl hx)
      · exact Or.inr (Or.inr hx)
  have hfFin : MemStackOr s u3 (CloseWall receipt owner) := by
    intro x hx
    rw [hmem3]
    exact hfWall x hx
  refine ⟨u3, bind_step e1 (bind_step e2 (bind_step e3 (bind_step e4 (bind_step e5 hlog)))), ?_⟩
  have hf13 : MemStackOr t1 t3
      (fun x => inSpan (owner + ABI.accLamportsOffset) 8 x ∨
        inSpan (receipt + ABI.accLamportsOffset) 8 x) :=
    hf2.trans_union hf3
  have hmagM : inAccMem (receipt.dataPtr + InsRecOff.magic) 4 :=
    WireAuto.CpiBufAuto.inAccMem_sub hlR (off := InsRecOff.magic) (w := 4) (by decide)
  have havMag : WireAuto.CpiBufAuto.Avoids (receipt.dataPtr + InsRecOff.magic) 4
      (fun x => inSpan (owner + ABI.accLamportsOffset) 8 x ∨
        inSpan (receipt + ABI.accLamportsOffset) 8 x) := by
    intro x hx hw
    unfold inSpan at hx
    rw [hrOff InsRecOff.magic (by decide)] at hx
    rcases hw with hw | hw
    · unfold inSpan at hw
      rw [hown72] at hw
      rcases hdO with h | h
      · omega
      · omega
    · unfold inSpan at hw
      rw [hrec72] at hw
      rcases hdR with h | h
      · omega
      · omega
  have hMagT : t1.readU32 (receipt.dataPtr + InsRecOff.magic) = MAGIC_CLOSED :=
    readU32_writeU32_same w (receipt.dataPtr + InsRecOff.magic) MAGIC_CLOSED
  have havWord : ∀ off : UInt64, off.toNat ≤ 128 →
      WireAuto.CpiBufAuto.Avoids (receipt.dataPtr + off) 8
        (fun x => inSpan (owner + ABI.accLamportsOffset) 8 x ∨
          inSpan (receipt + ABI.accLamportsOffset) 8 x) := by
    intro off ho x hx hw
    unfold inSpan at hx
    rw [hrOff off (by omega)] at hx
    rcases hw with hw | hw
    · unfold inSpan at hw
      rw [hown72] at hw
      rcases hdO with h | h
      · omega
      · omega
    · unfold inSpan at hw
      rw [hrec72] at hw
      rcases hdR with h | h
      · omega
      · omega
  have hWord0 : ∀ off : UInt64, 4 ≤ off.toNat → off.toNat ≤ 128 →
      t3.readU64 (receipt.dataPtr + off) = w.readU64 (receipt.dataPtr + off) := by
    intro off ho4 ho
    have hm : inAccMem (receipt.dataPtr + off) 8 :=
      WireAuto.CpiBufAuto.inAccMem_sub hlR (off := off) (w := 8) (by omega)
    have h1 := WireAuto.CpiBufAuto.readU64_outside_writes hf13 hm (havWord off ho)
    have hfW : MemStackOr w t1 (inSpan (receipt.dataPtr + InsRecOff.magic) 4) :=
      WireAuto.CpiBufAuto.memStackOr_writeU32 MAGIC_CLOSED hfM
    have hav4 : WireAuto.CpiBufAuto.Avoids (receipt.dataPtr + off) 8
        (fun x => inSpan (receipt.dataPtr + InsRecOff.magic) 4 x) := by
      intro x hx hw
      unfold inSpan at hx hw
      rw [hrOff off (by omega)] at hx
      rw [hrOff InsRecOff.magic (by decide)] at hw
      omega
    have h2 := WireAuto.CpiBufAuto.readU64_outside_writes hfW hm hav4
    rw [h1, h2]
  have hSharesW : w.readU64 (receipt.dataPtr + InsRecOff.shares) = 0 :=
    zWord _ (by
      rw [u64_add_0, hrOff InsRecOff.shares (by omega)]
      omega)
      (by
        rw [u64_add_0, h136, hrOff InsRecOff.shares (by omega)]
        omega)
  have hPendW : w.readU64 (receipt.dataPtr + InsRecOff.pendingWithdrawShares) = 0 :=
    zWord _ (by
      rw [u64_add_0, hrOff InsRecOff.pendingWithdrawShares (by omega)]
      omega)
      (by
        rw [u64_add_0, h136, hrOff InsRecOff.pendingWithdrawShares (by omega)]
        omega)
  have hRd32 : ∀ pp : Ptr, u3.readU32 pp = t3.readU32 pp :=
    fun pp => congrArg (fun m => memReadU32 m pp) hmem3
  have hRd64 : ∀ pp : Ptr, u3.readU64 pp = t3.readU64 pp :=
    fun pp => congrArg (fun m => memReadU64 m pp) hmem3
  refine ⟨hfFin, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hRd32]
    show t3.readU32 (receipt.dataPtr + InsRecOff.magic) = MAGIC_CLOSED
    rw [WireAuto.CpiBufAuto.readU32_outside_writes hf13 hmagM havMag]
    exact hMagT
  · rw [hRd64]
    show t3.readU64 (receipt.dataPtr + InsRecOff.shares) = 0
    rw [hWord0 InsRecOff.shares (by omega) (by omega)]
    exact hSharesW
  · rw [hRd64]
    show t3.readU64 (receipt.dataPtr + InsRecOff.pendingWithdrawShares) = 0
    rw [hWord0 InsRecOff.pendingWithdrawShares (by omega) (by omega)]
    exact hPendW
  · intro x hx
    have hxR : receipt.dataPtr.toNat + 4 ≤ x.toNat ∧
        x.toNat < receipt.dataPtr.toNat + 136 := by
      unfold inSpan at hx
      rw [hrOff 4 (by decide)] at hx
      have e132 : (132 : UInt64).toNat = 132 := rfl
      omega
    have h3x : t3.mem x = t2.mem x := by
      apply mem_writeU64_outside_span t2 (receipt + ABI.accLamportsOffset) x 0 hfRL
      intro hxi
      unfold inSpan at hxi
      rw [hrec72] at hxi
      rcases hdR with h | h
      · omega
      · omega
    have h2x : t2.mem x = t1.mem x := by
      apply mem_writeU64_outside_span t1 (owner + ABI.accLamportsOffset) x
        (own1 + rec1) hfOL
      intro hxi
      unfold inSpan at hxi
      rw [hown72] at hxi
      rcases hdO with h | h
      · omega
      · omega
    have h1x : t1.mem x = w.mem x := by
      apply mem_writeU32_outside w (receipt.dataPtr + InsRecOff.magic) x MAGIC_CLOSED hfM
      intro hxi
      unfold inSpan at hxi
      rw [hrOff InsRecOff.magic (by decide)] at hxi
      omega
    have hwx : w.mem x = 0 := by
      apply zByte
      unfold inSpanNat
      rw [u64_add_0, h136]
      omega
    rw [hmem3, h3x, h2x, h1x]
    exact hwx
  · rw [hRd64]
    show t3.readU64 (receipt + ABI.accLamportsOffset) = 0
    exact SvmState.readU64_writeU64_same t2 (receipt + ABI.accLamportsOffset) 0
  · rw [hRd64]
    show t3.readU64 (owner + ABI.accLamportsOffset) =
      s.readU64 (owner + ABI.accLamportsOffset) +
        s.readU64 (receipt + ABI.accLamportsOffset)
    have havOwn3 : WireAuto.CpiBufAuto.Avoids (owner + ABI.accLamportsOffset) 8
        (fun x => inSpan (receipt + ABI.accLamportsOffset) 8 x) := by
      intro x hx hw
      unfold inSpan at hx hw
      rw [hown72] at hx
      rw [hrec72] at hw
      rcases hdL with h | h
      · omega
      · omega
    rw [WireAuto.CpiBufAuto.readU64_outside_writes hf3 hownM havOwn3]
    show t2.readU64 (owner + ABI.accLamportsOffset) = _
    rw [SvmState.readU64_writeU64_same t1 (owner + ABI.accLamportsOffset) (own1 + rec1),
      hOwn1, hRec1]

/-- The runtime's full live-market test, including protection against market-key reuse. -/
def reqLive (s : SvmState) (pool mkt : AccountView) : Bool :=
  decide (readPubkey s mkt.ownerPtr = readPubkey s (pool.dataPtr + InsPoolOff.percolatorProg)) &&
    (s.readU64 (mkt + ABI.accDataLenOffset) >= MktOff.size) &&
    (s.readU32 (mkt.dataPtr + MktOff.magic) == MAGIC_MARKET) &&
    (s.readU64 (mkt.dataPtr + MktOff.marketId) ==
      s.readU64 (pool.dataPtr + InsPoolOff.marketId))

/-- Live insurance NAV includes fronted insurance, while buffer NAV uses the buffer word.
    Any failed live-market test prices the queued exit at zero. -/
def reqNav (s : SvmState) (kind : UInt8) (pool mkt : AccountView) : UInt64 :=
  if reqLive s pool mkt then
    if kind == 0 then
      s.readU64 (mkt.dataPtr + MktOff.insurance) + s.readU64 (mkt.dataPtr + MktOff.insFronted)
    else s.readU64 (mkt.dataPtr + MktOff.buffer)
  else 0

/-- The exact proportional cap, before any later withdrawal-time losses. -/
def reqCap (s : SvmState) (kind : UInt8) (pool mkt : AccountView)
    (ix : LeanSVM.ByteSlice) : UInt64 :=
  UInt64.ofNat ((s.readU64 (ix.ptr + 1)).toNat * (reqNav s kind pool mkt).toNat /
    (s.readU64 (pool.dataPtr + InsPoolOff.totalShares)).toNat)

/-- Every failed live-market guard yields an exact zero proportional cap. -/
theorem reqCap_fallback {s : SvmState} {kind : UInt8} {pool mkt : AccountView}
    {ix : LeanSVM.ByteSlice} (h : reqLive s pool mkt = false) :
    reqCap s kind pool mkt ix = 0 := by
  simp [reqCap, reqNav, h]

/-- Correct ownership, size, magic, and market ID select insurance plus fronted NAV. -/
theorem reqNav_insurance {s : SvmState} {pool mkt : AccountView}
    (h : reqLive s pool mkt = true) :
    reqNav s 0 pool mkt =
      s.readU64 (mkt.dataPtr + MktOff.insurance) + s.readU64 (mkt.dataPtr + MktOff.insFronted) := by
  simp [reqNav, h]

/-- Buffer pools select the buffer word under the same live-market guards. -/
theorem reqNav_buffer {s : SvmState} {pool mkt : AccountView}
    (h : reqLive s pool mkt = true) :
    reqNav s 1 pool mkt = s.readU64 (mkt.dataPtr + MktOff.buffer) := by
  simp [reqNav, h]

/-- Hypotheses for `handleRequestWithdrawK_exists`: parsed input, handler guards,
    checked NAV/cap/unlock arithmetic, stack room, and the receipt/pool layout. -/
structure ReqHyps (s : SvmState) (kind : UInt8) (input : Ptr)
    (pool receipt owner mkt : AccountView) (ix : LeanSVM.ByteSlice) (progId : Ptr) : Prop where
  parsed : Input.parseStrict4 input PErr.aliasedAccounts s =
    .ok (pool, receipt, owner, mkt, ix, progId) s
  ixLen : (ix.len >= 9) = true
  wRec : (s.readU8 (receipt + ABI.accIsWritableOffset) != 0) = true
  signer : (s.readU8 (owner + ABI.accIsSignerOffset) != 0) = true
  ownPool : decide (readPubkey s pool.ownerPtr = readPubkey s progId) = true
  lenPool : (s.readU64 (pool + ABI.accDataLenOffset) >= InsPoolOff.size) = true
  magPool : (s.readU32 (pool.dataPtr + InsPoolOff.magic) == MAGIC_INS_POOL) = true
  ownRec : decide (readPubkey s receipt.ownerPtr = readPubkey s progId) = true
  lenRec : (s.readU64 (receipt + ABI.accDataLenOffset) == InsRecOff.size) = true
  magRec : (s.readU32 (receipt.dataPtr + InsRecOff.magic) == MAGIC_INS_RECPT) = true
  poolKey : decide (readPubkey s (receipt.dataPtr + InsRecOff.pool) =
    readPubkey s pool.keyPtr) = true
  ownKey : decide (readPubkey s (receipt.dataPtr + InsRecOff.owner) =
    readPubkey s owner.keyPtr) = true
  reqPos : (s.readU64 (ix.ptr + 1) > 0) = true
  delayPos : (s.readU64 (pool.dataPtr + InsPoolOff.withdrawDelaySlots) > 0) = true
  mktKey : decide (readPubkey s mkt.keyPtr =
    readPubkey s (pool.dataPtr + InsPoolOff.market)) = true
  totPos : (s.readU64 (pool.dataPtr + InsPoolOff.totalShares) > 0) = true
  reqLe : (s.readU64 (ix.ptr + 1) <=
    s.readU64 (receipt.dataPtr + InsRecOff.shares)) = true
  pend0 : (s.readU64 (receipt.dataPtr + InsRecOff.pendingWithdrawShares) == 0) = true
  fitNav : reqLive s pool mkt = true → kind = 0 →
    (s.readU64 (mkt.dataPtr + MktOff.insurance)).toNat +
      (s.readU64 (mkt.dataPtr + MktOff.insFronted)).toNat < 2 ^ 64
  fitCap : (s.readU64 (ix.ptr + 1)).toNat * (reqNav s kind pool mkt).toNat /
    (s.readU64 (pool.dataPtr + InsPoolOff.totalShares)).toNat < 2 ^ 64
  fitUnlock : s.slot.toNat +
    (s.readU64 (pool.dataPtr + InsPoolOff.withdrawDelaySlots)).toNat < 2 ^ 64
  room : StackRoom s 49
  align : s.stackSp.toNat % 8 = 0
  layRec : inAccMem receipt.dataPtr 136
  layTot : inAccMem (pool.dataPtr + InsPoolOff.totalShares) 8
  disjTot : (pool.dataPtr + InsPoolOff.totalShares).toNat + 8 ≤ receipt.dataPtr.toNat ∨
    receipt.dataPtr.toNat + 136 ≤ (pool.dataPtr + InsPoolOff.totalShares).toNat

/-- Post-state of `handleRequestWithdraw`: the queued exit fields are set, the pool
    total and the receipt share balance are unchanged. -/
def ReqPost (s s1 : SvmState) (kind : UInt8) (pool receipt mkt : AccountView)
    (ix : LeanSVM.ByteSlice) : Prop :=
  MemStackOr s s1 (inSpan receipt.dataPtr InsRecOff.size) ∧
  s1.readU64 (receipt.dataPtr + InsRecOff.pendingWithdrawShares) =
    s.readU64 (ix.ptr + 1) ∧
  s1.readU64 (receipt.dataPtr + InsRecOff.withdrawRequestSlot) = s.slot ∧
  s1.readU64 (receipt.dataPtr + InsRecOff.withdrawUnlockSlot) =
    s.slot + s.readU64 (pool.dataPtr + InsPoolOff.withdrawDelaySlots) ∧
  s1.readU64 (receipt.dataPtr + InsRecOff.exitCapPayout) = reqCap s kind pool mkt ix ∧
  s1.readU64 (pool.dataPtr + InsPoolOff.totalShares) =
    s.readU64 (pool.dataPtr + InsPoolOff.totalShares) ∧
  s1.readU64 (receipt.dataPtr + InsRecOff.shares) =
    s.readU64 (receipt.dataPtr + InsRecOff.shares)

theorem handleRequestWithdrawK_exists {s : SvmState} {kind : UInt8} {input : Ptr}
    {pool receipt owner mkt : AccountView} {ix : LeanSVM.ByteSlice} {progId : Ptr}
    (H : ReqHyps s kind input pool receipt owner mkt ix progId) :
    ∃ s1, handleRequestWithdrawK kind input s = .ok () s1 ∧
      ReqPost s s1 kind pool receipt mkt ix := by
  obtain ⟨hp, hix, hwR, hsO, hoP, hlP, hmP, hoR, hlR, hmR, hpK, hoK, hreq, hdel, hmK,
    htot, hle, hpend, hnavFit, hbound, hfit, hroom, halign, hlayR, hlayT, hdT⟩ := H
  unfold handleRequestWithdrawK
  show ∃ u, _ ∧ _
  repeat svm_fwd_step using [fwd_of_eq hp]
  have distribute {α β : Type} (c : Bool) (a b : SolanaM α) (f : α → SolanaM β) :
      (if c then a >>= f else b >>= f) = ((if c then a else b) >>= f) := by
    cases c
    · rfl
    · rfl
  rw [distribute]
  change ∃ u, ((if reqLive s pool mkt then requestNav kind mkt.dataPtr else pure 0) >>= _) s =
    .ok () u ∧ _
  have navRun : (if reqLive s pool mkt then requestNav kind mkt.dataPtr else pure 0) s =
      .ok (reqNav s kind pool mkt) s := by
    cases hn : reqLive s pool mkt
    · simp [hn, reqNav, pure, SolanaM.pure]
    · simp only [reqNav, hn, ↓reduceIte]
      unfold requestNav
      by_cases hk : kind = 0
      · subst kind
        simp only [BEq.rfl, ↓reduceIte]
        exact bind_step (fwd_loadU64 _ _ s).run
          (bind_step (fwd_loadU64 _ _ s).run
            (fwd_checkedAdd64 _ _ s (hnavFit hn rfl)).run)
      · simp only [show (kind == 0) = false from by simp [hk]]
        exact (fwd_loadU64 _ _ s).run
  rw [bind_same navRun]
  have hrOff : ∀ off : UInt64, off.toNat ≤ 136 →
      (receipt.dataPtr + off).toNat = receipt.dataPtr.toNat + off.toNat := by
    intro off ho
    apply u64_add_toNat_noWrap
    have h2 := hlayR.2
    have h136 : (136 : UInt64).toNat = 136 := rfl
    omega
  have hsz : InsRecOff.size.toNat = 136 := rfl
  have e8 : (8 : UInt64).toNat = 8 := rfl
  have hfitW : ∀ off : UInt64, off.toNat + 8 ≤ 136 →
      (receipt.dataPtr + off).toNat + 8 ≤ 2 ^ 64 := by
    intro off ho
    rw [hrOff off (by omega)]
    have h2 := hlayR.2
    omega
  have htotN : s.readU64 (pool.dataPtr + InsPoolOff.totalShares) ≠ 0 := by
    intro hz
    rw [hz] at htot
    simp at htot
  obtain ⟨r, t, cert, valMul, hspMul⟩ :=
    fwd_mulDiv64 (s.readU64 (ix.ptr + 1)) (reqNav s kind pool mkt)
      (s.readU64 (pool.dataPtr + InsPoolOff.totalShares)) s htotN hbound
      (hroom.mono (by omega))
  have runMul := cert.run
  have memMul := cert.mem
  have hslotMul : t.slot = s.slot := cert.slotEq
  have hrCap : r = reqCap s kind pool mkt ix := by
    apply UInt64.toNat_inj.mp
    rw [valMul]
    exact (UInt64.toNat_ofNat_of_lt hbound).symm
  have hsub8 : (s.stackSp - 8).toNat = s.stackSp.toNat - 8 :=
    u64_sub_toNat_noWrap (a := s.stackSp) (b := 8) (by
      rw [e8]
      have h41 := hroom.1
      omega)
  have halT : t.stackSp.toNat % 8 = 0 := by
    rcases hspMul with h | h
    · rw [h]
      exact halign
    · rw [h, hsub8]
      omega
  have h41T : 41 ≤ t.stackSp.toNat := by
    rcases hspMul with h | h
    · rw [h]
      have h41 := hroom.1
      omega
    · rw [h, hsub8]
      have h41 := hroom.1
      omega
  have hroomT : StackRoom t 41 := by
    have hspTop := hroom.2
    have hspGe := cert.spGe
    exact ⟨h41T, by omega⟩
  refine seq (Q := fun r t' => r = reqCap s kind pool mkt ix ∧ MemStackOr s t' (fun _ => False) ∧
    t'.slot = s.slot ∧ StackRoom t' 41 ∧ t'.stackSp.toNat % 8 = 0)
    ⟨r, t, runMul, hrCap, memMul, hslotMul, hroomT, halT⟩ ?_
  intro r t' q
  obtain ⟨rfl, mem1, hslot1, hroom1, hal1⟩ := q
  obtain ⟨cur0, t20, runClock, cfgC, memC, stkC, hcur0, hspC⟩ :=
    Run.clock hroom1 hal1
  have hcurS0 : cur0 = s.slot := hcur0.trans hslot1
  have memST20 : MemStackOr s t20 (fun _ => False) := mem1.trans_same memC
  refine seq (Q := fun cur t2 => cur = s.slot ∧ t2 = t20 ∧
    MemStackOr s t2 (fun _ => False))
    ⟨cur0, t20, runClock, hcurS0, rfl, memST20⟩ ?_
  intro cur t2 qc
  obtain ⟨hcurS, rfl, memST2⟩ := qc
  have hfitAdd : cur.toNat +
      (s.readU64 (pool.dataPtr + InsPoolOff.withdrawDelaySlots)).toNat < 2 ^ 64 := by
    rw [hcurS]
    exact hfit
  refine seq (Q := fun r t'' => r = cur +
      s.readU64 (pool.dataPtr + InsPoolOff.withdrawDelaySlots) ∧ t2 = t'')
    ⟨cur + s.readU64 (pool.dataPtr + InsPoolOff.withdrawDelaySlots), t2,
      (fwd_checkedAdd64 cur
        (s.readU64 (pool.dataPtr + InsPoolOff.withdrawDelaySlots)) t2 hfitAdd).run,
      rfl, rfl⟩ ?_
  intro r t'' q2
  obtain ⟨rfl, rfl⟩ := q2
  let t3a := t2.writeU64 (receipt.dataPtr + InsRecOff.pendingWithdrawShares)
    (s.readU64 (ix.ptr + 1))
  let t3b := t3a.writeU64 (receipt.dataPtr + InsRecOff.withdrawRequestSlot) cur
  let t3c := t3b.writeU64 (receipt.dataPtr + InsRecOff.withdrawUnlockSlot)
    (cur + s.readU64 (pool.dataPtr + InsPoolOff.withdrawDelaySlots))
  let t3d := t3c.writeU64 (receipt.dataPtr + InsRecOff.exitCapPayout) (reqCap s kind pool mkt ix)
  obtain ⟨u3, hlog, hmem3, _hsp3⟩ := log_run EVT_INS_REQ_WITHDRAW
    (s.readU64 (ix.ptr + 1))
    (cur + s.readU64 (pool.dataPtr + InsPoolOff.withdrawDelaySlots)) (reqCap s kind pool mkt ix) cur t3d
  have eS1 : storeU64 receipt.dataPtr InsRecOff.pendingWithdrawShares
        (s.readU64 (ix.ptr + 1)) t2 = .ok () t3a := rfl
  have eS2 : storeU64 receipt.dataPtr InsRecOff.withdrawRequestSlot cur t3a =
      .ok () t3b := rfl
  have eS3 : storeU64 receipt.dataPtr InsRecOff.withdrawUnlockSlot
        (cur + s.readU64 (pool.dataPtr + InsPoolOff.withdrawDelaySlots)) t3b =
      .ok () t3c := rfl
  have eS4 : storeU64 receipt.dataPtr InsRecOff.exitCapPayout (reqCap s kind pool mkt ix) t3c =
      .ok () t3d := rfl
  have hwSpan : ∀ (st : SvmState) (off v : UInt64), off.toNat + 8 ≤ 136 →
      MemStackOr st (st.writeU64 (receipt.dataPtr + off) v)
        (inSpan receipt.dataPtr InsRecOff.size) := by
    intro st off v ho
    refine (WireAuto.CpiBufAuto.memStackOr_writeU64 v (hfitW off ho)).weaken
      fun x hx => ?_
    unfold inSpan at hx ⊢
    rw [hrOff off (by omega)] at hx
    rw [hsz]
    omega
  have hmemT : MemStackOr s t3d (inSpan receipt.dataPtr InsRecOff.size) := by
    have hmem2 : MemStackOr s t3d
        (fun x => (((fun _ => False) x ∨
          inSpan receipt.dataPtr InsRecOff.size x) ∨
          inSpan receipt.dataPtr InsRecOff.size x) ∨
          (inSpan receipt.dataPtr InsRecOff.size x ∨
            inSpan receipt.dataPtr InsRecOff.size x)) :=
      (((memST2.weaken (fun x hx => hx.elim :
          ∀ x, (fun _ => False) x → (fun _ => False) x)).trans_union
        (hwSpan t2 InsRecOff.pendingWithdrawShares (s.readU64 (ix.ptr + 1))
          (by decide))).trans_union
        (hwSpan t3a InsRecOff.withdrawRequestSlot cur (by decide))).trans_union
        ((hwSpan t3b InsRecOff.withdrawUnlockSlot
          (cur + s.readU64 (pool.dataPtr + InsPoolOff.withdrawDelaySlots))
          (by decide)).trans_union
          (hwSpan t3c InsRecOff.exitCapPayout (reqCap s kind pool mkt ix) (by decide)))
    refine hmem2.weaken fun x hx => ?_
    rcases hx with ((hx | hx) | hx) | (hx | hx)
    · exact hx.elim
    · exact hx
    · exact hx
    · exact hx
    · exact hx
  have hfFin2 : MemStackOr s u3 (inSpan receipt.dataPtr InsRecOff.size) := by
    intro x hx
    rw [hmem3]
    exact hmemT x hx
  refine ⟨u3, bind_step eS1 (bind_step eS2 (bind_step eS3 (bind_step eS4 hlog))), ?_⟩
  have hdisj : ∀ {a b : UInt64} {st : SvmState} {v : UInt64},
      a.toNat + 8 ≤ 136 → b.toNat + 8 ≤ 136 →
      (a.toNat + 8 ≤ b.toNat ∨ b.toNat + 8 ≤ a.toNat) →
      (st.writeU64 (receipt.dataPtr + b) v).readU64 (receipt.dataPtr + a) =
        st.readU64 (receipt.dataPtr + a) := by
    intro a b st v ha hb hd
    apply rdW (hfitW a ha) (hfitW b hb)
    rw [hrOff a (by omega), hrOff b (by omega)]
    rcases hd with hd | hd
    · exact Or.inl (by omega)
    · exact Or.inr (by omega)
  have hRd64 : ∀ pp : Ptr, u3.readU64 pp = t3d.readU64 pp :=
    fun pp => congrArg (fun m => memReadU64 m pp) hmem3
  have havF : ∀ {p : Ptr} {w0 : UInt64},
      WireAuto.CpiBufAuto.Avoids p w0 (fun _ => False) := fun _ _ h => h
  have hTotT2 : t2.readU64 (pool.dataPtr + InsPoolOff.totalShares) =
      s.readU64 (pool.dataPtr + InsPoolOff.totalShares) :=
    WireAuto.CpiBufAuto.readU64_outside_writes memST2 hlayT havF
  have hTotW : ∀ (st : SvmState) (off v : UInt64), off.toNat + 8 ≤ 136 →
      (st.writeU64 (receipt.dataPtr + off) v).readU64
        (pool.dataPtr + InsPoolOff.totalShares) =
        st.readU64 (pool.dataPtr + InsPoolOff.totalShares) := by
    intro st off v ho
    have hfitT : (pool.dataPtr + InsPoolOff.totalShares).toNat + 8 ≤ 2 ^ 64 := by
      have h2 := hlayT.2
      omega
    apply rdW hfitT (hfitW off ho)
    rw [hrOff off (by omega)]
    rcases hdT with hd | hd
    · exact Or.inl (by omega)
    · exact Or.inr (by omega)
  have hSharesT2 : t2.readU64 (receipt.dataPtr + InsRecOff.shares) =
      s.readU64 (receipt.dataPtr + InsRecOff.shares) :=
    WireAuto.CpiBufAuto.readU64_outside_writes memST2
      (WireAuto.CpiBufAuto.inAccMem_sub hlayR (off := InsRecOff.shares) (w := 8)
        (by decide)) havF
  refine ⟨hfFin2, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hRd64]
    show (t3c.writeU64 (receipt.dataPtr + InsRecOff.exitCapPayout) (reqCap s kind pool mkt ix)).readU64
        (receipt.dataPtr + InsRecOff.pendingWithdrawShares) =
      s.readU64 (ix.ptr + 1)
    rw [hdisj (by decide) (by decide) (Or.inl (by decide))]
    show (t3b.writeU64 (receipt.dataPtr + InsRecOff.withdrawUnlockSlot)
        (cur + s.readU64 (pool.dataPtr + InsPoolOff.withdrawDelaySlots))).readU64
        (receipt.dataPtr + InsRecOff.pendingWithdrawShares) =
      s.readU64 (ix.ptr + 1)
    rw [hdisj (by decide) (by decide) (Or.inl (by decide))]
    show (t3a.writeU64 (receipt.dataPtr + InsRecOff.withdrawRequestSlot) cur).readU64
        (receipt.dataPtr + InsRecOff.pendingWithdrawShares) =
      s.readU64 (ix.ptr + 1)
    rw [hdisj (by decide) (by decide) (Or.inl (by decide))]
    exact SvmState.readU64_writeU64_same t2
      (receipt.dataPtr + InsRecOff.pendingWithdrawShares) (s.readU64 (ix.ptr + 1))
  · rw [hRd64]
    show (t3c.writeU64 (receipt.dataPtr + InsRecOff.exitCapPayout) (reqCap s kind pool mkt ix)).readU64
        (receipt.dataPtr + InsRecOff.withdrawRequestSlot) = s.slot
    rw [hdisj (by decide) (by decide) (Or.inl (by decide))]
    show (t3b.writeU64 (receipt.dataPtr + InsRecOff.withdrawUnlockSlot)
        (cur + s.readU64 (pool.dataPtr + InsPoolOff.withdrawDelaySlots))).readU64
        (receipt.dataPtr + InsRecOff.withdrawRequestSlot) = s.slot
    rw [hdisj (by decide) (by decide) (Or.inr (by decide))]
    show t3b.readU64 (receipt.dataPtr + InsRecOff.withdrawRequestSlot) = s.slot
    rw [SvmState.readU64_writeU64_same t3a
      (receipt.dataPtr + InsRecOff.withdrawRequestSlot) cur, hcurS]
  · rw [hRd64]
    show (t3c.writeU64 (receipt.dataPtr + InsRecOff.exitCapPayout) (reqCap s kind pool mkt ix)).readU64
        (receipt.dataPtr + InsRecOff.withdrawUnlockSlot) =
      s.slot + s.readU64 (pool.dataPtr + InsPoolOff.withdrawDelaySlots)
    rw [hdisj (by decide) (by decide) (Or.inl (by decide))]
    show t3c.readU64 (receipt.dataPtr + InsRecOff.withdrawUnlockSlot) =
      s.slot + s.readU64 (pool.dataPtr + InsPoolOff.withdrawDelaySlots)
    rw [SvmState.readU64_writeU64_same t3b
      (receipt.dataPtr + InsRecOff.withdrawUnlockSlot)
      (cur + s.readU64 (pool.dataPtr + InsPoolOff.withdrawDelaySlots)), hcurS]
  · rw [hRd64]
    exact SvmState.readU64_writeU64_same t3c
      (receipt.dataPtr + InsRecOff.exitCapPayout) (reqCap s kind pool mkt ix)
  · rw [hRd64]
    show (t3c.writeU64 (receipt.dataPtr + InsRecOff.exitCapPayout) (reqCap s kind pool mkt ix)).readU64
        (pool.dataPtr + InsPoolOff.totalShares) =
      s.readU64 (pool.dataPtr + InsPoolOff.totalShares)
    rw [hTotW t3c InsRecOff.exitCapPayout (reqCap s kind pool mkt ix) (by decide)]
    show (t3b.writeU64 (receipt.dataPtr + InsRecOff.withdrawUnlockSlot)
        (cur + s.readU64 (pool.dataPtr + InsPoolOff.withdrawDelaySlots))).readU64
        (pool.dataPtr + InsPoolOff.totalShares) =
      s.readU64 (pool.dataPtr + InsPoolOff.totalShares)
    rw [hTotW t3b InsRecOff.withdrawUnlockSlot _ (by decide)]
    show (t3a.writeU64 (receipt.dataPtr + InsRecOff.withdrawRequestSlot) cur).readU64
        (pool.dataPtr + InsPoolOff.totalShares) =
      s.readU64 (pool.dataPtr + InsPoolOff.totalShares)
    rw [hTotW t3a InsRecOff.withdrawRequestSlot cur (by decide)]
    show (t2.writeU64 (receipt.dataPtr + InsRecOff.pendingWithdrawShares)
        (s.readU64 (ix.ptr + 1))).readU64
        (pool.dataPtr + InsPoolOff.totalShares) =
      s.readU64 (pool.dataPtr + InsPoolOff.totalShares)
    rw [hTotW t2 InsRecOff.pendingWithdrawShares _ (by decide)]
    exact hTotT2
  · rw [hRd64]
    show (t3c.writeU64 (receipt.dataPtr + InsRecOff.exitCapPayout) (reqCap s kind pool mkt ix)).readU64
        (receipt.dataPtr + InsRecOff.shares) =
      s.readU64 (receipt.dataPtr + InsRecOff.shares)
    rw [hdisj (by decide) (by decide) (Or.inl (by decide))]
    show (t3b.writeU64 (receipt.dataPtr + InsRecOff.withdrawUnlockSlot)
        (cur + s.readU64 (pool.dataPtr + InsPoolOff.withdrawDelaySlots))).readU64
        (receipt.dataPtr + InsRecOff.shares) =
      s.readU64 (receipt.dataPtr + InsRecOff.shares)
    rw [hdisj (by decide) (by decide) (Or.inl (by decide))]
    show (t3a.writeU64 (receipt.dataPtr + InsRecOff.withdrawRequestSlot) cur).readU64
        (receipt.dataPtr + InsRecOff.shares) =
      s.readU64 (receipt.dataPtr + InsRecOff.shares)
    rw [hdisj (by decide) (by decide) (Or.inl (by decide))]
    show (t2.writeU64 (receipt.dataPtr + InsRecOff.pendingWithdrawShares)
        (s.readU64 (ix.ptr + 1))).readU64
        (receipt.dataPtr + InsRecOff.shares) =
      s.readU64 (receipt.dataPtr + InsRecOff.shares)
    rw [hdisj (by decide) (by decide) (Or.inl (by decide))]
    exact hSharesT2

/-- Constructive existence of the public `handleRequestWithdraw` wrapper (the
    `peekPoolKind` byte selects the kind, then the `K` handler runs). -/
theorem handleRequestWithdraw_exists {s : SvmState} {kind : UInt8} {input : Ptr}
    {pool receipt owner mkt : AccountView} {ix : LeanSVM.ByteSlice} {progId : Ptr}
    (hpeek : peekPoolKind input s = .ok kind s)
    (H : ReqHyps s kind input pool receipt owner mkt ix progId) :
    ∃ s1, handleRequestWithdraw input s = .ok () s1 ∧ ReqPost s s1 kind pool receipt mkt ix := by
  obtain ⟨s1, hK, hpost⟩ := handleRequestWithdrawK_exists H
  exact ⟨s1, bind_step hpeek hK, hpost⟩

/-- Constructive existence of `dispatch` on op `3` (`CloseReceipt`). -/
theorem ins_closeReceipt_dispatch_exists {s : SvmState} {input : Ptr}
    {receipt owner : AccountView} {ix : LeanSVM.ByteSlice} {progId : Ptr} {n : UInt64}
    (H : CloseHyps s input receipt owner ix progId)
    (hIx : Input.parseIxOnly input s = .ok (n, receipt, ix, progId) s)
    (hLen : decide (ix.len ≥ 1) = true)
    (hop : s.readU8 (ix.ptr + 0) = 3) :
    ∃ s1, InsuranceModule.dispatch input s = .ok () s1 ∧
      ClosePost s s1 receipt owner := by
  unfold dispatch
  refine seq (Q := fun r t => r = (n, receipt, ix, progId) ∧ s = t)
    ⟨(n, receipt, ix, progId), s, hIx, rfl, rfl⟩ ?_
  intro r t q
  obtain ⟨rfl, rfl⟩ := q
  refine seq (Q := fun _ t => s = t) ⟨(), s, Percolator.Verify.TypedInsWithdrawExists.guard hLen, rfl⟩ ?_
  intro _ t ht
  obtain rfl := ht
  refine seq (Q := fun op t => op = s.readU8 (ix.ptr + 0) ∧ t = s)
    ⟨s.readU8 (ix.ptr + 0), s, (fwd_loadU8 ix.ptr 0 s).run, rfl, rfl⟩ ?_
  intro op t q2
  obtain ⟨rfl, rfl⟩ := q2
  rw [hop]
  simp only [show ((3 : UInt8) == 0) = false from rfl,
    show ((3 : UInt8) == 1) = false from rfl,
    show ((3 : UInt8) == 2) = false from rfl,
    show ((3 : UInt8) == 3) = true from rfl, ↓reduceIte]
  exact handleCloseReceipt_exists H

/-- Constructive existence of `dispatch` on op `4` (`RequestWithdraw`). -/
theorem ins_requestWithdraw_dispatch_exists {s : SvmState} {kind : UInt8} {input : Ptr}
    {pool receipt owner mkt : AccountView} {ix : LeanSVM.ByteSlice} {progId : Ptr}
    {n : UInt64}
    (H : ReqHyps s kind input pool receipt owner mkt ix progId)
    (hpeek : peekPoolKind input s = .ok kind s)
    (hIx : Input.parseIxOnly input s = .ok (n, pool, ix, progId) s)
    (hLen : decide (ix.len ≥ 1) = true)
    (hop : s.readU8 (ix.ptr + 0) = 4) :
    ∃ s1, InsuranceModule.dispatch input s = .ok () s1 ∧
      ReqPost s s1 kind pool receipt mkt ix := by
  unfold dispatch
  refine seq (Q := fun r t => r = (n, pool, ix, progId) ∧ s = t)
    ⟨(n, pool, ix, progId), s, hIx, rfl, rfl⟩ ?_
  intro r t q
  obtain ⟨rfl, rfl⟩ := q
  refine seq (Q := fun _ t => s = t) ⟨(), s, Percolator.Verify.TypedInsWithdrawExists.guard hLen, rfl⟩ ?_
  intro _ t ht
  obtain rfl := ht
  refine seq (Q := fun op t => op = s.readU8 (ix.ptr + 0) ∧ t = s)
    ⟨s.readU8 (ix.ptr + 0), s, (fwd_loadU8 ix.ptr 0 s).run, rfl, rfl⟩ ?_
  intro op t q2
  obtain ⟨rfl, rfl⟩ := q2
  rw [hop]
  simp only [show ((4 : UInt8) == 0) = false from rfl,
    show ((4 : UInt8) == 1) = false from rfl,
    show ((4 : UInt8) == 2) = false from rfl,
    show ((4 : UInt8) == 3) = false from rfl,
    show ((4 : UInt8) == 4) = true from rfl, ↓reduceIte]
  exact handleRequestWithdraw_exists hpeek H


private def witAccByte (key own : Pubkey) (lam dlen : UInt64) (signer writ : UInt8)
    (dataFn : Nat → UInt8) (n : Nat) : UInt8 :=
  if n == 0 then 0xFF
  else if n == 1 then signer
  else if n == 2 then writ
  else if 8 ≤ n ∧ n < 40 then pubkeyByte key (n - 8)
  else if 40 ≤ n ∧ n < 72 then pubkeyByte own (n - 40)
  else if 72 ≤ n ∧ n < 80 then u64Byte lam (n - 72)
  else if 80 ≤ n ∧ n < 88 then u64Byte dlen (n - 80)
  else if n < 88 then 0
  else dataFn (n - 88)

private def witProgPk : Pubkey := ⟨3, 0, 0, 0⟩
private def witOwnPk : Pubkey := ⟨2, 0, 0, 0⟩
private def witBase : UInt64 := ACC_MEM_LO
private def witRecData (m : Nat) : UInt8 :=
  if m < 4 then u64Byte MAGIC_INS_RECPT.toUInt64 m
  else if 48 ≤ m ∧ m < 80 then pubkeyByte witOwnPk (m - 48)
  else 0
private def witCloseMem (x : UInt64) : UInt8 :=
  let n := (x - witBase).toNat
  if n < 8 then u64Byte 2 n
  else if n < 10480 then witAccByte ⟨1, 0, 0, 0⟩ witProgPk 5000 136 0 1 witRecData (n - 8)
  else if n < 20952 then witAccByte witOwnPk witProgPk 7000 136 1 1 (fun _ => 0) (n - 10480)
  else if n < 20960 then u64Byte 1 (n - 20952)
  else if n == 20960 then 3
  else if 20961 ≤ n ∧ n < 20993 then pubkeyByte witProgPk (n - 20961)
  else 0
private def witCloseS : SvmState := { mem := witCloseMem, slot := 1000, stackSp := STACK_MEM_HI }
private def witCloseReceipt : AccountView := witBase + 8
private def witCloseOwner : AccountView := witBase + 10480
private def witCloseIx : LeanSVM.ByteSlice := { ptr := witBase + 20960, len := 1 }
private def witCloseProg : Ptr := witBase + 20961

theorem witClose_read : witCloseS.readU64 witBase = 2 := by decide
theorem witClose_skip0 (c : Ptr) (s : SvmState) :
    Input.skipAccounts c 0 s = .ok c s := by
  unfold Input.skipAccounts
  simp

theorem witClose_skip_succ {c nxt : Ptr} {rem : UInt64} {s : SvmState}
    (hn : rem ≠ 0) (hnext : AccountView.nextCursor c s = .ok nxt s) :
    Input.skipAccounts c rem s = Input.skipAccounts nxt (rem - 1) s := by
  rw [Input.skipAccounts]
  simp only [hn]
  exact bind_same hnext

theorem witClose_next : AccountView.nextCursor (witBase + 8) witCloseS =
    .ok (witBase + 10480) witCloseS := by rfl

theorem witClose_next2 : AccountView.nextCursor (witBase + 10480) witCloseS =
    .ok (witBase + 20952) witCloseS := by rfl

theorem witClose_hNum : Input.numAccounts witBase witCloseS = .ok 2 witCloseS := by
  have h := (fwd_loadU64 witBase 0 witCloseS).run
  simp only [Input.numAccounts, loadU64, UInt64.add_zero] at h ⊢
  rw [show witCloseS.readU64 witBase = 2 from by decide] at h
  exact h

theorem witClose_hIxLen : (rawLoadU64 (witBase + 20952)) witCloseS =
    .ok 1 witCloseS := by
  have h : witCloseS.readU64 (witBase + 20952) = 1 := by decide
  exact (fwd_loadU64 (witBase + 20952) 0 witCloseS).run.trans (by simp [h])

theorem witClose_parse2 : Input.parse2 witBase witCloseS =
    .ok (witBase + 8, witBase + 10480, witCloseIx, witCloseProg) witCloseS := by
  unfold Input.parse2
  simp only [Input.firstAccount, bind_same witClose_hNum,
    bind_same (Percolator.Verify.TypedInsWithdrawExists.guard
      (show decide ((2 : UInt64) ≥ 2) = true from by decide)),
    bind_same witClose_next, bind_same witClose_next2,
    show ((2 : UInt64) - 2) = 0 from rfl,
    bind_same (witClose_skip0 (witBase + 20952) witCloseS),
    bind_same witClose_hIxLen]
  rfl

theorem witClose_parse : Input.parseStrict2 witBase PErr.aliasedAccounts witCloseS =
    .ok (witCloseReceipt, witCloseOwner, witCloseIx, witCloseProg) witCloseS := by
  unfold Input.parseStrict2
  rw [bind_same witClose_parse2]
  simp only [bind_same ((AccountView.requireNonDup_ok_iff (witBase + 8)
      PErr.aliasedAccounts witCloseS witCloseS).mpr ⟨by decide, rfl⟩),
    bind_same ((AccountView.requireNonDup_ok_iff (witBase + 10480)
      PErr.aliasedAccounts witCloseS witCloseS).mpr ⟨by decide, rfl⟩)]
  rfl

theorem witClose_hSkip : Input.skipAccounts (witBase + 8) 2 witCloseS =
    .ok (witBase + 20952) witCloseS := by
  rw [witClose_skip_succ (by decide) witClose_next,
    show ((2 : UInt64) - 1) = 1 from rfl,
    witClose_skip_succ (by decide) witClose_next2,
    show ((1 : UInt64) - 1) = 0 from rfl]
  exact witClose_skip0 _ _

theorem witClose_ix : Input.parseIxOnly witBase witCloseS =
    .ok (2, witCloseReceipt, witCloseIx, witCloseProg) witCloseS := by
  unfold Input.parseIxOnly
  simp only [Input.firstAccount, bind_same witClose_hNum, bind_same witClose_hSkip,
    bind_same witClose_hIxLen]
  rfl


theorem witClose_progPk : readPubkey witCloseS witCloseProg = witProgPk := by
  have h0 : witCloseS.readU64 witCloseProg = 3 := by decide
  have h1 : witCloseS.readU64 (witCloseProg + 8) = 0 := by decide
  have h2 : witCloseS.readU64 (witCloseProg + 16) = 0 := by decide
  have h3 : witCloseS.readU64 (witCloseProg + 24) = 0 := by decide
  unfold readPubkey witProgPk
  rw [h0, h1, h2, h3]

theorem witClose_recOwnerPk :
    readPubkey witCloseS witCloseReceipt.ownerPtr = witProgPk := by
  have h0 : witCloseS.readU64 witCloseReceipt.ownerPtr = 3 := by decide
  have h1 : witCloseS.readU64 (witCloseReceipt.ownerPtr + 8) = 0 := by decide
  have h2 : witCloseS.readU64 (witCloseReceipt.ownerPtr + 16) = 0 := by decide
  have h3 : witCloseS.readU64 (witCloseReceipt.ownerPtr + 24) = 0 := by decide
  unfold readPubkey witProgPk
  rw [h0, h1, h2, h3]

theorem witClose_ownKeyPk :
    readPubkey witCloseS witCloseOwner.keyPtr = witOwnPk := by
  have h0 : witCloseS.readU64 witCloseOwner.keyPtr = 2 := by decide
  have h1 : witCloseS.readU64 (witCloseOwner.keyPtr + 8) = 0 := by decide
  have h2 : witCloseS.readU64 (witCloseOwner.keyPtr + 16) = 0 := by decide
  have h3 : witCloseS.readU64 (witCloseOwner.keyPtr + 24) = 0 := by decide
  unfold readPubkey witOwnPk
  rw [h0, h1, h2, h3]

theorem witClose_recDataOwnerPk :
    readPubkey witCloseS (witCloseReceipt.dataPtr + InsRecOff.owner) =
      witOwnPk := by
  have h0 : witCloseS.readU64 (witCloseReceipt.dataPtr + InsRecOff.owner) = 2 := by
    decide
  have h1 : witCloseS.readU64 (witCloseReceipt.dataPtr + InsRecOff.owner + 8) = 0 := by
    decide
  have h2 : witCloseS.readU64 (witCloseReceipt.dataPtr + InsRecOff.owner + 16) = 0 := by
    decide
  have h3 : witCloseS.readU64 (witCloseReceipt.dataPtr + InsRecOff.owner + 24) = 0 := by
    decide
  unfold readPubkey witOwnPk
  rw [h0, h1, h2, h3]

/-- Non-vacuity witness for `CloseReceipt`: concrete serialized memory with an
    emptied receipt (5000 rent lamports) and its owner (7000 lamports). Dispatch
    reclaims the rent in full. -/
theorem ins_closeReceipt_witness :
    ∃ s1, InsuranceModule.dispatch witBase witCloseS = .ok () s1 ∧
      ClosePost witCloseS s1 witCloseReceipt witCloseOwner ∧
      s1.readU64 (witCloseOwner + ABI.accLamportsOffset) = 12000 ∧
      s1.readU64 (witCloseReceipt + ABI.accLamportsOffset) = 0 ∧
      s1.readU32 (witCloseReceipt.dataPtr + InsRecOff.magic) = MAGIC_CLOSED := by
  have H : CloseHyps witCloseS witBase witCloseReceipt witCloseOwner
      witCloseIx witCloseProg :=
    ⟨witClose_parse, by decide, by decide, by decide,
      decide_eq_true_eq.mpr (witClose_recOwnerPk.trans witClose_progPk.symm),
      by decide, by decide,
      decide_eq_true_eq.mpr (witClose_recDataOwnerPk.trans witClose_ownKeyPk.symm),
      by decide, by decide, by decide,
      ⟨by decide, by decide⟩, by decide, by decide, by decide, by decide,
      ⟨by decide, by decide⟩, ⟨by decide, by decide⟩,
      Or.inr (by decide), Or.inl (by decide), Or.inr (by decide)⟩
  obtain ⟨s1, hrun, hpost⟩ := ins_closeReceipt_dispatch_exists H witClose_ix
    (by decide) (by decide)
  refine ⟨s1, hrun, hpost, ?_, hpost.2.2.2.2.2.1, hpost.2.1⟩
  have hown := hpost.2.2.2.2.2.2
  rw [show witCloseS.readU64 (witCloseOwner + ABI.accLamportsOffset) = 7000 from by decide,
    show witCloseS.readU64 (witCloseReceipt + ABI.accLamportsOffset) = 5000 from by decide] at hown
  exact hown



private def witPoolPk : Pubkey := ⟨5, 0, 0, 0⟩
private def witMktPk : Pubkey := ⟨4, 0, 0, 0⟩
private def witMktOwnPk : Pubkey := ⟨9, 0, 0, 0⟩
private def witPoolData (m : Nat) : UInt8 :=
  if m < 4 then u64Byte MAGIC_INS_POOL.toUInt64 m
  else if 16 ≤ m ∧ m < 24 then u64Byte 1000 (m - 16)
  else if 24 ≤ m ∧ m < 56 then pubkeyByte witProgPk (m - 24)
  else if 88 ≤ m ∧ m < 120 then pubkeyByte witMktPk (m - 88)
  else if 152 ≤ m ∧ m < 160 then u64Byte 10 (m - 152)
  else 0
private def witReqRecData (m : Nat) : UInt8 :=
  if m < 4 then u64Byte MAGIC_INS_RECPT.toUInt64 m
  else if 8 ≤ m ∧ m < 16 then u64Byte 100 (m - 8)
  else if 16 ≤ m ∧ m < 48 then pubkeyByte witPoolPk (m - 16)
  else if 48 ≤ m ∧ m < 80 then pubkeyByte witOwnPk (m - 48)
  else 0
private def witReqMem (x : UInt64) : UInt8 :=
  let n := (x - witBase).toNat
  if n < 8 then u64Byte 4 n
  else if n < 10512 then witAccByte witPoolPk witProgPk 0 168 0 1 witPoolData (n - 8)
  else if n < 20984 then
    witAccByte ⟨1, 0, 0, 0⟩ witProgPk 0 136 0 1 witReqRecData (n - 10512)
  else if n < 31456 then witAccByte witOwnPk witProgPk 0 136 1 0 (fun _ => 0) (n - 20984)
  else if n < 41928 then witAccByte witMktPk witMktOwnPk 0 136 0 0 (fun _ => 0) (n - 31456)
  else if n < 41936 then u64Byte 9 (n - 41928)
  else if n == 41936 then 4
  else if 41937 ≤ n ∧ n < 41945 then u64Byte 40 (n - 41937)
  else if 41945 ≤ n ∧ n < 41977 then pubkeyByte witProgPk (n - 41945)
  else 0
private def witReqS : SvmState := { mem := witReqMem, slot := 1000, stackSp := STACK_MEM_HI }
private def witReqPool : AccountView := witBase + 8
private def witReqReceipt : AccountView := witBase + 10512
private def witReqOwner : AccountView := witBase + 20984
private def witReqMkt : AccountView := witBase + 31456
private def witReqIx : LeanSVM.ByteSlice := { ptr := witBase + 41936, len := 9 }
private def witReqProg : Ptr := witBase + 41945

theorem witReq_next1 : AccountView.nextCursor (witBase + 8) witReqS =
    .ok (witBase + 10512) witReqS := by rfl

theorem witReq_next2 : AccountView.nextCursor (witBase + 10512) witReqS =
    .ok (witBase + 20984) witReqS := by rfl

theorem witReq_next3 : AccountView.nextCursor (witBase + 20984) witReqS =
    .ok (witBase + 31456) witReqS := by rfl

theorem witReq_next4 : AccountView.nextCursor (witBase + 31456) witReqS =
    .ok (witBase + 41928) witReqS := by rfl

theorem witReq_hNum : Input.numAccounts witBase witReqS = .ok 4 witReqS := by
  have h := (fwd_loadU64 witBase 0 witReqS).run
  simp only [Input.numAccounts, loadU64, UInt64.add_zero] at h ⊢
  rw [show witReqS.readU64 witBase = 4 from by decide] at h
  exact h

theorem witReq_hIxLen : (rawLoadU64 (witBase + 41928)) witReqS =
    .ok 9 witReqS := by
  have h : witReqS.readU64 (witBase + 41928) = 9 := by decide
  exact (fwd_loadU64 (witBase + 41928) 0 witReqS).run.trans (by simp [h])

theorem witReq_parse4 : Input.parse4 witBase witReqS =
    .ok (witBase + 8, witBase + 10512, witBase + 20984, witBase + 31456,
      witReqIx, witReqProg) witReqS := by
  unfold Input.parse4
  simp only [Input.firstAccount, bind_same witReq_hNum,
    bind_same (Percolator.Verify.TypedInsWithdrawExists.guard
      (show decide ((4 : UInt64) ≥ 4) = true from by decide)),
    bind_same witReq_next1, bind_same witReq_next2, bind_same witReq_next3,
    bind_same witReq_next4,
    show ((4 : UInt64) - 4) = 0 from rfl,
    bind_same (witClose_skip0 (witBase + 41928) witReqS),
    bind_same witReq_hIxLen]
  rfl

theorem witReq_parse : Input.parseStrict4 witBase PErr.aliasedAccounts witReqS =
    .ok (witReqPool, witReqReceipt, witReqOwner, witReqMkt, witReqIx,
      witReqProg) witReqS := by
  unfold Input.parseStrict4
  rw [bind_same witReq_parse4]
  simp only [bind_same ((AccountView.requireNonDup_ok_iff (witBase + 8)
      PErr.aliasedAccounts witReqS witReqS).mpr ⟨by decide, rfl⟩),
    bind_same ((AccountView.requireNonDup_ok_iff (witBase + 10512)
      PErr.aliasedAccounts witReqS witReqS).mpr ⟨by decide, rfl⟩),
    bind_same ((AccountView.requireNonDup_ok_iff (witBase + 20984)
      PErr.aliasedAccounts witReqS witReqS).mpr ⟨by decide, rfl⟩),
    bind_same ((AccountView.requireNonDup_ok_iff (witBase + 31456)
      PErr.aliasedAccounts witReqS witReqS).mpr ⟨by decide, rfl⟩)]
  rfl

theorem witReq_hSkip : Input.skipAccounts (witBase + 8) 4 witReqS =
    .ok (witBase + 41928) witReqS := by
  rw [witClose_skip_succ (by decide) witReq_next1,
    show ((4 : UInt64) - 1) = 3 from rfl,
    witClose_skip_succ (by decide) witReq_next2,
    show ((3 : UInt64) - 1) = 2 from rfl,
    witClose_skip_succ (by decide) witReq_next3,
    show ((2 : UInt64) - 1) = 1 from rfl,
    witClose_skip_succ (by decide) witReq_next4,
    show ((1 : UInt64) - 1) = 0 from rfl]
  exact witClose_skip0 _ _

theorem witReq_ix : Input.parseIxOnly witBase witReqS =
    .ok (4, witReqPool, witReqIx, witReqProg) witReqS := by
  unfold Input.parseIxOnly
  simp only [Input.firstAccount, bind_same witReq_hNum, bind_same witReq_hSkip,
    bind_same witReq_hIxLen]
  rfl

theorem witReq_hlen : AccountView.dataLen witReqPool witReqS =
    .ok 168 witReqS := by
  have h : witReqS.readU64 (witReqPool + ABI.accDataLenOffset) = 168 := by decide
  unfold AccountView.dataLen
  exact (fwd_loadU64 (witReqPool + ABI.accDataLenOffset) 0 witReqS).run.trans
    (by simp [h])

theorem witReq_peek : peekPoolKind witBase witReqS = .ok 0 witReqS := by
  have hbyte : witReqS.readU8 (witReqPool.dataPtr + InsPoolOff.poolKind) = 0 := by
    decide
  unfold peekPoolKind
  simp only [bind_same witReq_ix, bind_same witReq_hlen,
    show ((4 : UInt64) ≥ 1 && (168 : UInt64) > InsPoolOff.poolKind) = true from rfl,
    ↓reduceIte]
  exact (fwd_loadU8 _ _ witReqS).run.trans (by simp [hbyte])

theorem witReq_progPk : readPubkey witReqS witReqProg = witProgPk := by
  have h0 : witReqS.readU64 witReqProg = 3 := by decide
  have h1 : witReqS.readU64 (witReqProg + 8) = 0 := by decide
  have h2 : witReqS.readU64 (witReqProg + 16) = 0 := by decide
  have h3 : witReqS.readU64 (witReqProg + 24) = 0 := by decide
  unfold readPubkey witProgPk
  rw [h0, h1, h2, h3]

theorem witReq_poolOwnerPk :
    readPubkey witReqS witReqPool.ownerPtr = witProgPk := by
  have h0 : witReqS.readU64 witReqPool.ownerPtr = 3 := by decide
  have h1 : witReqS.readU64 (witReqPool.ownerPtr + 8) = 0 := by decide
  have h2 : witReqS.readU64 (witReqPool.ownerPtr + 16) = 0 := by decide
  have h3 : witReqS.readU64 (witReqPool.ownerPtr + 24) = 0 := by decide
  unfold readPubkey witProgPk
  rw [h0, h1, h2, h3]

theorem witReq_recOwnerPk :
    readPubkey witReqS witReqReceipt.ownerPtr = witProgPk := by
  have h0 : witReqS.readU64 witReqReceipt.ownerPtr = 3 := by decide
  have h1 : witReqS.readU64 (witReqReceipt.ownerPtr + 8) = 0 := by decide
  have h2 : witReqS.readU64 (witReqReceipt.ownerPtr + 16) = 0 := by decide
  have h3 : witReqS.readU64 (witReqReceipt.ownerPtr + 24) = 0 := by decide
  unfold readPubkey witProgPk
  rw [h0, h1, h2, h3]

theorem witReq_poolKeyPk :
    readPubkey witReqS witReqPool.keyPtr = witPoolPk := by
  have h0 : witReqS.readU64 witReqPool.keyPtr = 5 := by decide
  have h1 : witReqS.readU64 (witReqPool.keyPtr + 8) = 0 := by decide
  have h2 : witReqS.readU64 (witReqPool.keyPtr + 16) = 0 := by decide
  have h3 : witReqS.readU64 (witReqPool.keyPtr + 24) = 0 := by decide
  unfold readPubkey witPoolPk
  rw [h0, h1, h2, h3]

theorem witReq_recPoolPk :
    readPubkey witReqS (witReqReceipt.dataPtr + InsRecOff.pool) = witPoolPk := by
  have h0 : witReqS.readU64 (witReqReceipt.dataPtr + InsRecOff.pool) = 5 := by
    decide
  have h1 : witReqS.readU64 (witReqReceipt.dataPtr + InsRecOff.pool + 8) = 0 := by
    decide
  have h2 : witReqS.readU64 (witReqReceipt.dataPtr + InsRecOff.pool + 16) = 0 := by
    decide
  have h3 : witReqS.readU64 (witReqReceipt.dataPtr + InsRecOff.pool + 24) = 0 := by
    decide
  unfold readPubkey witPoolPk
  rw [h0, h1, h2, h3]

theorem witReq_ownKeyPk :
    readPubkey witReqS witReqOwner.keyPtr = witOwnPk := by
  have h0 : witReqS.readU64 witReqOwner.keyPtr = 2 := by decide
  have h1 : witReqS.readU64 (witReqOwner.keyPtr + 8) = 0 := by decide
  have h2 : witReqS.readU64 (witReqOwner.keyPtr + 16) = 0 := by decide
  have h3 : witReqS.readU64 (witReqOwner.keyPtr + 24) = 0 := by decide
  unfold readPubkey witOwnPk
  rw [h0, h1, h2, h3]

theorem witReq_recDataOwnerPk :
    readPubkey witReqS (witReqReceipt.dataPtr + InsRecOff.owner) =
      witOwnPk := by
  have h0 : witReqS.readU64 (witReqReceipt.dataPtr + InsRecOff.owner) = 2 := by
    decide
  have h1 : witReqS.readU64 (witReqReceipt.dataPtr + InsRecOff.owner + 8) = 0 := by
    decide
  have h2 : witReqS.readU64 (witReqReceipt.dataPtr + InsRecOff.owner + 16) = 0 := by
    decide
  have h3 : witReqS.readU64 (witReqReceipt.dataPtr + InsRecOff.owner + 24) = 0 := by
    decide
  unfold readPubkey witOwnPk
  rw [h0, h1, h2, h3]

theorem witReq_mktKeyPk :
    readPubkey witReqS witReqMkt.keyPtr = witMktPk := by
  have h0 : witReqS.readU64 witReqMkt.keyPtr = 4 := by decide
  have h1 : witReqS.readU64 (witReqMkt.keyPtr + 8) = 0 := by decide
  have h2 : witReqS.readU64 (witReqMkt.keyPtr + 16) = 0 := by decide
  have h3 : witReqS.readU64 (witReqMkt.keyPtr + 24) = 0 := by decide
  unfold readPubkey witMktPk
  rw [h0, h1, h2, h3]

theorem witReq_poolMktPk :
    readPubkey witReqS (witReqPool.dataPtr + InsPoolOff.market) = witMktPk := by
  have h0 : witReqS.readU64 (witReqPool.dataPtr + InsPoolOff.market) = 4 := by
    decide
  have h1 : witReqS.readU64 (witReqPool.dataPtr + InsPoolOff.market + 8) = 0 := by
    decide
  have h2 : witReqS.readU64 (witReqPool.dataPtr + InsPoolOff.market + 16) = 0 := by
    decide
  have h3 : witReqS.readU64 (witReqPool.dataPtr + InsPoolOff.market + 24) = 0 := by
    decide
  unfold readPubkey witMktPk
  rw [h0, h1, h2, h3]

theorem witReq_mktOwnerPk :
    readPubkey witReqS witReqMkt.ownerPtr = witMktOwnPk := by
  have h0 : witReqS.readU64 witReqMkt.ownerPtr = 9 := by decide
  have h1 : witReqS.readU64 (witReqMkt.ownerPtr + 8) = 0 := by decide
  have h2 : witReqS.readU64 (witReqMkt.ownerPtr + 16) = 0 := by decide
  have h3 : witReqS.readU64 (witReqMkt.ownerPtr + 24) = 0 := by decide
  unfold readPubkey witMktOwnPk
  rw [h0, h1, h2, h3]

theorem witReq_poolProgPk :
    readPubkey witReqS (witReqPool.dataPtr + InsPoolOff.percolatorProg) =
      witProgPk := by
  have h0 : witReqS.readU64 (witReqPool.dataPtr + InsPoolOff.percolatorProg) = 3 := by
    decide
  have h1 : witReqS.readU64 (witReqPool.dataPtr + InsPoolOff.percolatorProg + 8) = 0 := by
    decide
  have h2 : witReqS.readU64 (witReqPool.dataPtr + InsPoolOff.percolatorProg + 16) = 0 := by
    decide
  have h3 : witReqS.readU64 (witReqPool.dataPtr + InsPoolOff.percolatorProg + 24) = 0 := by
    decide
  unfold readPubkey witProgPk
  rw [h0, h1, h2, h3]

/-- Non-vacuity witness for `RequestWithdraw`: concrete serialized memory with a
    100-share receipt, a request of 40 shares, delay 10 slots at slot 1000. -/
theorem ins_requestWithdraw_witness :
    ∃ s1, InsuranceModule.dispatch witBase witReqS = .ok () s1 ∧
      ReqPost witReqS s1 0 witReqPool witReqReceipt witReqMkt witReqIx ∧
      s1.readU64 (witReqReceipt.dataPtr + InsRecOff.pendingWithdrawShares) = 40 ∧
      s1.readU64 (witReqReceipt.dataPtr + InsRecOff.withdrawRequestSlot) = 1000 ∧
      s1.readU64 (witReqReceipt.dataPtr + InsRecOff.withdrawUnlockSlot) = 1010 ∧
      s1.readU64 (witReqReceipt.dataPtr + InsRecOff.exitCapPayout) = 0 := by
  have H : ReqHyps witReqS 0 witBase witReqPool witReqReceipt witReqOwner
      witReqMkt witReqIx witReqProg :=
    ⟨witReq_parse, by decide, by decide, by decide,
      decide_eq_true_eq.mpr (witReq_poolOwnerPk.trans witReq_progPk.symm),
      by decide, by decide,
      decide_eq_true_eq.mpr (witReq_recOwnerPk.trans witReq_progPk.symm),
      by decide, by decide,
      decide_eq_true_eq.mpr (witReq_recPoolPk.trans witReq_poolKeyPk.symm),
      decide_eq_true_eq.mpr (witReq_recDataOwnerPk.trans witReq_ownKeyPk.symm),
      by decide, by decide,
      decide_eq_true_eq.mpr (witReq_mktKeyPk.trans witReq_poolMktPk.symm),
      by decide, by decide, by decide,
      (by
        intro hn
        have hf : reqLive witReqS witReqPool witReqMkt = false := by
          unfold reqLive
          rw [witReq_mktOwnerPk, witReq_poolProgPk]
          decide
        rw [hf] at hn
        contradiction),
      by decide +kernel,
      by decide, ⟨by decide, by decide⟩, by decide, ⟨by decide, by decide⟩,
      ⟨by decide, by decide⟩, Or.inl (by decide)⟩
  obtain ⟨s1, hrun, hpost⟩ := ins_requestWithdraw_dispatch_exists H witReq_peek
    witReq_ix (by decide) (by decide)
  refine ⟨s1, hrun, hpost, ?_, hpost.2.2.1, ?_, (hpost.2.2.2.2.1.trans (by decide +kernel))⟩
  · have h := hpost.2.1
    rw [show witReqS.readU64 (witReqIx.ptr + 1) = 40 from by decide] at h
    exact h
  · have h := hpost.2.2.2.1
    rw [show witReqS.readU64 (witReqPool.dataPtr + InsPoolOff.withdrawDelaySlots) =
      10 from by decide] at h
    exact h


/-- Serialized live market with insurance 1000, fronted insurance 100, and 1100 pool shares.
    The market ID is nonzero and matched. -/
private def witLivePoolData (m : Nat) : UInt8 :=
  if 16 ≤ m ∧ m < 24 then u64Byte 1100 (m - 16)
  else if 160 ≤ m ∧ m < 168 then u64Byte 7 (m - 160)
  else witPoolData m

private def witLiveMktData (m : Nat) : UInt8 :=
  if m < 4 then u64Byte MAGIC_MARKET.toUInt64 m
  else if 8 ≤ m ∧ m < 16 then u64Byte 7 (m - 8)
  else if 184 ≤ m ∧ m < 192 then u64Byte 1000 (m - 184)
  else if 360 ≤ m ∧ m < 368 then u64Byte 100 (m - 360)
  else if 400 ≤ m ∧ m < 408 then u64Byte 1100 (m - 400)
  else 0

private def witLiveMem (x : UInt64) : UInt8 :=
  let n := (x - witBase).toNat
  if n < 8 then u64Byte 4 n
  else if n < 10512 then
    witAccByte witPoolPk witProgPk 0 168 0 1 witLivePoolData (n - 8)
  else if n < 20984 then
    witAccByte ⟨1, 0, 0, 0⟩ witProgPk 0 136 0 1 witReqRecData (n - 10512)
  else if n < 31456 then witAccByte witOwnPk witProgPk 0 136 1 0 (fun _ => 0) (n - 20984)
  else if n < 42256 then witAccByte witMktPk witProgPk 0 464 0 0 witLiveMktData (n - 31456)
  else if n < 42264 then u64Byte 9 (n - 42256)
  else if n == 42264 then 4
  else if 42265 ≤ n ∧ n < 42273 then u64Byte 40 (n - 42265)
  else if 42273 ≤ n ∧ n < 42305 then pubkeyByte witProgPk (n - 42273)
  else 0

private def witLiveS : SvmState :=
  { mem := witLiveMem, slot := 1000, stackSp := STACK_MEM_HI }
private def witLiveIx : LeanSVM.ByteSlice := { ptr := witBase + 42264, len := 9 }
private def witLiveProg : Ptr := witBase + 42273

theorem witLive_next1 : AccountView.nextCursor (witBase + 8) witLiveS =
    .ok (witBase + 10512) witLiveS := by rfl

theorem witLive_next2 : AccountView.nextCursor (witBase + 10512) witLiveS =
    .ok (witBase + 20984) witLiveS := by rfl

theorem witLive_next3 : AccountView.nextCursor (witBase + 20984) witLiveS =
    .ok (witBase + 31456) witLiveS := by rfl

theorem witLive_next4 : AccountView.nextCursor (witBase + 31456) witLiveS =
    .ok (witBase + 42256) witLiveS := by rfl

theorem witLive_hNum : Input.numAccounts witBase witLiveS = .ok 4 witLiveS := by
  have h := (fwd_loadU64 witBase 0 witLiveS).run
  simp only [Input.numAccounts, loadU64, UInt64.add_zero] at h ⊢
  rw [show witLiveS.readU64 witBase = 4 from by decide +kernel] at h
  exact h

theorem witLive_hIxLen : (rawLoadU64 (witBase + 42256)) witLiveS =
    .ok 9 witLiveS := by
  have h : witLiveS.readU64 (witBase + 42256) = 9 := by decide +kernel
  exact (fwd_loadU64 (witBase + 42256) 0 witLiveS).run.trans (by simp [h])

theorem witLive_parse4 : Input.parse4 witBase witLiveS =
    .ok (witBase + 8, witBase + 10512, witBase + 20984, witBase + 31456,
      witLiveIx, witLiveProg) witLiveS := by
  unfold Input.parse4
  simp only [Input.firstAccount, bind_same witLive_hNum,
    bind_same (Percolator.Verify.TypedInsWithdrawExists.guard
      (show decide ((4 : UInt64) ≥ 4) = true from by decide +kernel)),
    bind_same witLive_next1, bind_same witLive_next2, bind_same witLive_next3,
    bind_same witLive_next4,
    show ((4 : UInt64) - 4) = 0 from rfl,
    bind_same (witClose_skip0 (witBase + 42256) witLiveS),
    bind_same witLive_hIxLen]
  rfl

theorem witLive_parse : Input.parseStrict4 witBase PErr.aliasedAccounts witLiveS =
    .ok (witReqPool, witReqReceipt, witReqOwner, witReqMkt, witLiveIx,
      witLiveProg) witLiveS := by
  unfold Input.parseStrict4
  rw [bind_same witLive_parse4]
  simp only [bind_same ((AccountView.requireNonDup_ok_iff (witBase + 8)
      PErr.aliasedAccounts witLiveS witLiveS).mpr ⟨by decide +kernel, rfl⟩),
    bind_same ((AccountView.requireNonDup_ok_iff (witBase + 10512)
      PErr.aliasedAccounts witLiveS witLiveS).mpr ⟨by decide +kernel, rfl⟩),
    bind_same ((AccountView.requireNonDup_ok_iff (witBase + 20984)
      PErr.aliasedAccounts witLiveS witLiveS).mpr ⟨by decide +kernel, rfl⟩),
    bind_same ((AccountView.requireNonDup_ok_iff (witBase + 31456)
      PErr.aliasedAccounts witLiveS witLiveS).mpr ⟨by decide +kernel, rfl⟩)]
  rfl

theorem witLive_hSkip : Input.skipAccounts (witBase + 8) 4 witLiveS =
    .ok (witBase + 42256) witLiveS := by
  rw [witClose_skip_succ (by decide +kernel) witLive_next1,
    show ((4 : UInt64) - 1) = 3 from rfl,
    witClose_skip_succ (by decide +kernel) witLive_next2,
    show ((3 : UInt64) - 1) = 2 from rfl,
    witClose_skip_succ (by decide +kernel) witLive_next3,
    show ((2 : UInt64) - 1) = 1 from rfl,
    witClose_skip_succ (by decide +kernel) witLive_next4,
    show ((1 : UInt64) - 1) = 0 from rfl]
  exact witClose_skip0 _ _

theorem witLive_ix : Input.parseIxOnly witBase witLiveS =
    .ok (4, witReqPool, witLiveIx, witLiveProg) witLiveS := by
  unfold Input.parseIxOnly
  simp only [Input.firstAccount, bind_same witLive_hNum, bind_same witLive_hSkip,
    bind_same witLive_hIxLen]
  rfl

theorem witLive_hlen : AccountView.dataLen witReqPool witLiveS =
    .ok 168 witLiveS := by
  have h : witLiveS.readU64 (witReqPool + ABI.accDataLenOffset) = 168 := by decide +kernel
  unfold AccountView.dataLen
  exact (fwd_loadU64 (witReqPool + ABI.accDataLenOffset) 0 witLiveS).run.trans
    (by simp [h])

theorem witLive_peek : peekPoolKind witBase witLiveS = .ok 0 witLiveS := by
  have hbyte : witLiveS.readU8 (witReqPool.dataPtr + InsPoolOff.poolKind) = 0 := by
    rfl
  unfold peekPoolKind
  simp only [bind_same witLive_ix, bind_same witLive_hlen,
    show ((4 : UInt64) ≥ 1 && (168 : UInt64) > InsPoolOff.poolKind) = true from rfl,
    ↓reduceIte]
  exact (fwd_loadU8 _ _ witLiveS).run.trans (by simp [hbyte])

/-- Wordwise equality keeps concrete public-key checks small enough for kernel evaluation. -/
private theorem pkEqWords {s : SvmState} {a b : Ptr}
    (h0 : s.readU64 a = s.readU64 b)
    (h1 : s.readU64 (a + 8) = s.readU64 (b + 8))
    (h2 : s.readU64 (a + 16) = s.readU64 (b + 16))
    (h3 : s.readU64 (a + 24) = s.readU64 (b + 24)) :
    decide (readPubkey s a = readPubkey s b) = true := by
  apply decide_eq_true_eq.mpr
  unfold readPubkey
  rw [h0, h1, h2, h3]

private theorem witLive_live :
    reqLive witLiveS witReqPool witReqMkt = true := by
  have hp : decide (readPubkey witLiveS witReqMkt.ownerPtr =
      readPubkey witLiveS (witReqPool.dataPtr + InsPoolOff.percolatorProg)) = true := by
    apply pkEqWords
    all_goals decide +kernel
  unfold reqLive
  rw [hp]
  decide +kernel

private theorem witLive_nav :
    reqNav witLiveS 0 witReqPool witReqMkt = 1100 := by
  unfold reqNav
  rw [witLive_live]
  simp only [↓reduceIte]
  decide +kernel

private theorem witLive_hyps :
    ReqHyps witLiveS 0 witBase witReqPool witReqReceipt witReqOwner
      witReqMkt witLiveIx witLiveProg := by
  refine {
    parsed := witLive_parse
    ixLen := by decide +kernel
    wRec := by decide +kernel
    signer := by decide +kernel
    ownPool := pkEqWords (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    lenPool := by decide +kernel
    magPool := by decide +kernel
    ownRec := pkEqWords (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    lenRec := by decide +kernel
    magRec := by decide +kernel
    poolKey := pkEqWords (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    ownKey := pkEqWords (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    reqPos := by decide +kernel
    delayPos := by decide +kernel
    mktKey := pkEqWords (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    totPos := by decide +kernel
    reqLe := by decide +kernel
    pend0 := by decide +kernel
    fitNav := ?_
    fitCap := ?_
    fitUnlock := by decide +kernel
    room := ⟨by decide +kernel, by decide +kernel⟩
    align := by decide +kernel
    layRec := ⟨by decide +kernel, by decide +kernel⟩
    layTot := ⟨by decide +kernel, by decide +kernel⟩
    disjTot := Or.inl (by decide +kernel) }
  · intro _ _
    decide +kernel
  · rw [witLive_nav]
    decide +kernel

/-- A live insurance market: 40 requested shares times NAV (1000 + 100), divided by
    1100 total shares, produces a strictly positive cap of 40 through real dispatch. -/
theorem ins_requestWithdraw_live_witness :
    ∃ s1, InsuranceModule.dispatch witBase witLiveS = .ok () s1 ∧
      ReqPost witLiveS s1 0 witReqPool witReqReceipt witReqMkt witLiveIx ∧
      s1.readU64 (witReqReceipt.dataPtr + InsRecOff.exitCapPayout) = 40 ∧
      s1.readU64 (witReqReceipt.dataPtr + InsRecOff.exitCapPayout) > 0 := by
  obtain ⟨s1, hrun, hpost⟩ := ins_requestWithdraw_dispatch_exists witLive_hyps
    witLive_peek witLive_ix (by decide +kernel) (by decide +kernel)
  have hc : reqCap witLiveS 0 witReqPool witReqMkt witLiveIx = 40 := by
    unfold reqCap
    rw [witLive_nav]
    decide +kernel
  have he := hpost.2.2.2.2.1.trans hc
  refine ⟨s1, hrun, hpost, he, ?_⟩
  rw [he]
  decide +kernel

end Percolator.Verify.TypedInsRequestCloseExists

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedInsRequestCloseExists."
