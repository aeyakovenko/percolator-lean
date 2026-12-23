import Percolator.Vault.Proofs.RequestsWorks

set_option autoImplicit false

namespace Draft

open LeanSVM LeanSVM.Math LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.ConstructiveChainAuto
open Percolator.Vault.Audit.Requests
open Percolator.PercolatorVault.V3 (entry)
open Percolator.Core

/-! ## Derivation: the old Queue promises from the new ones (scratch) -/

open Percolator Percolator.PercolatorVault

abbrev OW := _root_.Percolator.Vault.Audit.Queue.word
abbrev OK := _root_.Percolator.Vault.Audit.Queue.keyAt
abbrev OV := _root_.Percolator.Vault.Audit.Queue.IsVault
abbrev OR := _root_.Percolator.Vault.Audit.Queue.IsReceipt
abbrev OP := _root_.Percolator.Vault.Audit.Queue.IsVaultPortfolio

def key (ms : List TxAccMeta) (i : Nat) : Pubkey := (ms.getD i ⟨default, false⟩).key

theorem key_eq (ms : List TxAccMeta) (i : Nat) (h : i < ms.length) : key ms i = (ms[i]).key := by
  simp [key, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]

theorem pick32 (b0 b1 b2 b3 : UInt8) :
    let w := b0.toUInt32 ||| (b1.toUInt32 <<< 8) ||| (b2.toUInt32 <<< 16) ||| (b3.toUInt32 <<< 24)
    w.toUInt8 = b0 ∧ (w >>> 8).toUInt8 = b1 ∧ (w >>> 16).toUInt8 = b2 ∧ (w >>> 24).toUInt8 = b3 := by
  intro w
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
  · apply UInt8.toBitVec_inj.mp
    refine BitVec.eq_of_getLsbD_eq fun i hi => ?_
    simp [w, BitVec.getLsbD_setWidth, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight, hi]
    try (simp (disch := omega) [BitVec.getLsbD_of_ge, decide_eq_true, decide_eq_false, BitVec.getLsbD_eq_getElem])

theorem pick64 (lo hi : UInt32) :
    let w := lo.toUInt64 ||| (hi.toUInt64 <<< 32)
    w.toUInt32 = lo ∧ (w >>> 32).toUInt32 = hi := by
  intro w
  refine ⟨?_, ?_⟩ <;>
  · apply UInt32.toBitVec_inj.mp
    refine BitVec.eq_of_getLsbD_eq fun i hi' => ?_
    simp [w, BitVec.getLsbD_setWidth, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight, hi']
    try (simp [*, show i < 64 by omega, show 32 + i < 64 by omega])

theorem pick16 (b0 b1 : UInt8) :
    let w := b0.toUInt16 ||| (b1.toUInt16 <<< 8)
    w.toUInt8 = b0 ∧ (w >>> 8).toUInt8 = b1 := by
  intro w
  refine ⟨?_, ?_⟩ <;>
  · apply UInt8.toBitVec_inj.mp
    refine BitVec.eq_of_getLsbD_eq fun i hi => ?_
    simp [w, BitVec.getLsbD_setWidth, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight, hi]
    try (simp (disch := omega) [BitVec.getLsbD_of_ge, decide_eq_true, decide_eq_false, BitVec.getLsbD_eq_getElem])

/-- The bytes `lo` to `hi` are the same. -/
def Same (a b : ByteArray) (lo hi : Nat) : Prop := ∀ j, lo ≤ j → j < hi → byteArrayRead a j = byteArrayRead b j

theorem Same.join {a b : ByteArray} {lo mid hi : Nat} (x : Same a b lo mid) (y : Same a b mid hi) : Same a b lo hi :=
  fun j l h => if m : j < mid then x j l m else y j (Nat.le_of_not_lt m) h

theorem same1 {a b : ByteArray} {p : Nat} (h : byteArrayRead a p = byteArrayRead b p) : Same a b p (p + 1) := by
  intro j l u
  obtain rfl : j = p := by omega
  exact h

theorem same2 {a b : ByteArray} {p : Nat} (h : byteArrayReadU16 a p = byteArrayReadU16 b p) : Same a b p (p + 2) := by
  intro j l u
  unfold byteArrayReadU16 at h
  have x := pick16 (byteArrayRead a p) (byteArrayRead a (p + 1))
  have y := pick16 (byteArrayRead b p) (byteArrayRead b (p + 1))
  dsimp only at x y
  rw [h] at x
  obtain ⟨k, rfl⟩ : ∃ k, j = p + k := ⟨j - p, by omega⟩
  have : k = 0 ∨ k = 1 := by omega
  rcases this with rfl | rfl
  · exact x.1.symm.trans y.1
  · exact x.2.symm.trans y.2

theorem same4 {a b : ByteArray} {p : Nat} (h : byteArrayReadU32 a p = byteArrayReadU32 b p) : Same a b p (p + 4) := by
  intro j l u
  unfold byteArrayReadU32 at h
  have x := pick32 (byteArrayRead a p) (byteArrayRead a (p + 1)) (byteArrayRead a (p + 2)) (byteArrayRead a (p + 3))
  have y := pick32 (byteArrayRead b p) (byteArrayRead b (p + 1)) (byteArrayRead b (p + 2)) (byteArrayRead b (p + 3))
  dsimp only at x y
  rw [h] at x
  obtain ⟨k, rfl⟩ : ∃ k, j = p + k := ⟨j - p, by omega⟩
  have : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
  rcases this with rfl | rfl | rfl | rfl
  · exact x.1.symm.trans y.1
  · exact x.2.1.symm.trans y.2.1
  · exact x.2.2.1.symm.trans y.2.2.1
  · exact x.2.2.2.symm.trans y.2.2.2

theorem same8 {a b : ByteArray} {p : Nat} (h : byteArrayReadU64 a p = byteArrayReadU64 b p) : Same a b p (p + 8) := by
  unfold byteArrayReadU64 at h
  have x := pick64 (byteArrayReadU32 a p) (byteArrayReadU32 a (p + 4))
  have y := pick64 (byteArrayReadU32 b p) (byteArrayReadU32 b (p + 4))
  dsimp only at x y
  rw [h] at x
  exact (same4 (x.1.symm.trans y.1)).join (same4 (x.2.symm.trans y.2))

theorem same32 {a b : ByteArray} {p : Nat} (h : byteArrayReadPubkey a p = byteArrayReadPubkey b p) :
    Same a b p (p + 32) := by
  unfold byteArrayReadPubkey at h
  injection h with h0 h1 h2 h3
  exact (same8 h0).join ((same8 h1).join ((same8 h2).join (same8 h3)))

theorem word_of {a b : ByteArray} {lo hi off : Nat} (s : Same a b lo hi) (l : lo ≤ off) (u : off + 8 ≤ hi) :
    byteArrayReadU64 a off = byteArrayReadU64 b off := by
  have r : ∀ i, i < 8 → byteArrayRead a (off + i) = byteArrayRead b (off + i) := fun i h => s _ (by omega) (by omega)
  have q : ∀ i, i < 4 → byteArrayRead a (off + 4 + i) = byteArrayRead b (off + 4 + i) := fun i h =>
    s _ (by omega) (by omega)
  unfold byteArrayReadU64
  rw [show byteArrayReadU32 a off = byteArrayReadU32 b off from
      byteArrayReadU32_eq_of_bytes (fun i h => r i (by omega)),
    show byteArrayReadU32 a (off + 4) = byteArrayReadU32 b (off + 4) from byteArrayReadU32_eq_of_bytes q]

/-- Equal fields but the queued total: equal bytes outside its eight. -/
theorem vault_same (new old : ByteArray) (q : UInt64)
    (h : _root_.Percolator.Vault.Rec.Vault.readBytes new = { _root_.Percolator.Vault.Rec.Vault.readBytes old with totalPendingShares := q }) :
    Same new old 0 296 ∧ Same new old 304 320 := by
  have f {α : Type} (g : _root_.Percolator.Vault.Rec.Vault → α) := congrArg g h
  constructor
  · refine (same4 (f (·.magic))).join
      ((same1 (f (·.pdaBump))).join
      ((same1 (f (·.allowedCount))).join
      ((same2 (f (·.reserved))).join
      ((same32 (f (·.percProg))).join
      ((same32 (f (·.dex))).join
      ((same32 (f (·.vaultPortfolio))).join
      ((same32 (f (·.vaultFeeTok))).join
      ((same8 (f (·.lockupSlots))).join
      ((same8 (f (·.depositCap))).join
      ((same8 (f (·.totalShares))).join
      ((same8 (f (·.minDeposit))).join
      ((same32 (f (·.allowedMatcherProg))).join
      ((same8 (f (·.market0))).join
      ((same8 (f (·.market1))).join
      ((same8 (f (·.market2))).join
      ((same8 (f (·.market3))).join
      ((same8 (f (·.market4))).join
      ((same8 (f (·.market5))).join
      ((same8 (f (·.market6))).join
      ((same8 (f (·.market7))).join
      ((same8 (f (·.withdrawDelaySlots))).join
      ((same8 (f (·.totalDeposited))).join
      ((same8 (f (·.totalTakeoverFees))).join
      (same8 (f (·.totalTakeoverCount))))))))))))))))))))))))))
  · exact (same8 (f (·.ammExitEpoch))).join (same8 (f (·.armedPendingShares)))

theorem oldOnlyYouRequest (only : Request.OnlyIf) : ∀ d : Request, d.ok →
    let k := key d.metas
    OV d.c d.pid (k 0) ∧ OR d.c d.pid (k 1) ∧ OP d.c (k 0) (k 4) (k 3) ∧
    k 2 ∈ d.sg ∧ OK d.c (k 1) PvRecOff.owner = k 2 ∧ OK d.c (k 1) PvRecOff.vault = k 0 ∧
    OW d.c (k 1) PvRecOff.pendingWithdrawShares = 0 ∧
    0 < byteArrayReadU64 d.ix 1 ∧ byteArrayReadU64 d.ix 1 ≤ OW d.c (k 1) PvRecOff.shares := by
  intro d ok
  have len : 5 ≤ d.metas.length := d.enough
  have h0 := key_eq d.metas 0 (by omega)
  have h1 := key_eq d.metas 1 (by omega)
  have h2 := key_eq d.metas 2 (by omega)
  have h3 := key_eq d.metas 3 (by omega)
  have h4 := key_eq d.metas 4 (by omega)
  obtain ⟨_, signed, _, _, vault, receipt, pfl, rv, ro, pp, vp, pos, le, _, pending, _⟩ := only d ok
  dsimp only
  rw [h0, h1, h2, h3, h4]
  refine ⟨?_, ?_, ?_, signed, ro, rv, pending, pos, le⟩
  · exact ⟨vault.2.1, vault.2.2.1, vault.2.2.2⟩
  · exact ⟨receipt.2.1, receipt.2.2.1, receipt.2.2.2⟩
  · exact ⟨pp.symm, vp.symm, pfl.2.1, pfl.2.2.1, pfl.2.2.2⟩


abbrev OB := _root_.Percolator.Vault.Audit.Queue.byteAt
abbrev OPos := _root_.Percolator.Vault.Audit.Queue.positionAt
abbrev ORec := _root_.Percolator.Vault.Audit.Queue.Record

theorem kept {entry : Ptr → SolanaM Unit} {op : UInt8} {n : Nat} (d : Attempt entry op n) (ok : d.ok) (k : Pubkey)
    (some_ : (d.after.acctOrEmpty k).lamports ≠ 0) : d.after.acctOrEmpty k = d.committed.acctOrEmpty k := by
  obtain ⟨post, run⟩ := ok
  have is : d.after = removeEmptied d.c d.committed := by
    unfold Attempt.after
    rw [run]
  rw [is] at some_ ⊢
  unfold removeEmptied Chain.acctOrEmpty at some_ ⊢
  dsimp only at some_ ⊢
  cases h : d.committed.accts k with
  | none => simp only
  | some a =>
    simp only [h] at some_ ⊢
    by_cases gone : a.lamports = 0 ∧ ¬ SameAcct a (d.c.acctOrEmpty k)
    · have no : (if a.lamports = 0 ∧ ¬ SameAcct a (d.c.acctOrEmpty k) then none else some a) = none :=
        ite_eq_left gone
      unfold Chain.acctOrEmpty at no
      rw [no] at some_
      exact absurd rfl some_
    · have yes : (if a.lamports = 0 ∧ ¬ SameAcct a (d.c.acctOrEmpty k) then none else some a) = some a :=
        ite_eq_right gone
      unfold Chain.acctOrEmpty at yes
      rw [yes]

theorem same {R : Type} {entry : Ptr → SolanaM Unit} {op : UInt8} {n : Nat} (d : Attempt entry op n) (ok : d.ok)
    (m : TxAccMeta) (read : ByteArray → R) (only : (d.accountAt m read).OnlyDataChanges) :
    (d.accountAt m read).new = (d.accountAt m read).committed := by
  obtain ⟨lam, is, _⟩ := only
  refine kept d ok m.key ?_
  have : (d.accountAt m read).new.lamports = (d.accountAt m read).old.lamports := by rw [is]
  exact fun zero => lam (this ▸ zero)

theorem oldRequestRecords (only : Request.OnlyIf) (effect : Request.Effect) : ∀ d : Request, d.ok →
    let k := key d.metas
    let cap := _root_.Percolator.Vault.Audit.Queue.capNow d.c (k 0) (k 3) (byteArrayReadU64 d.ix 1)
    (byteArrayReadU64 d.ix 9).toNat ≤ cap ∧
    OW d.committed (k 1) PvRecOff.pendingWithdrawShares = byteArrayReadU64 d.ix 1 ∧
    (OW d.committed (k 1) PvRecOff.exitCapPayout).toNat = cap ∧
    (OW d.committed (k 1) PvRecOff.withdrawUnlockSlot).toNat =
      d.c.slot.toNat + (OW d.c (k 0) PvOff.withdrawDelaySlots).toNat := by
  intro d ok
  have len : 5 ≤ d.metas.length := d.enough
  have a := only d ok
  have e := effect d ok
  obtain ⟨_, _, _, _, vault, receipt, _, _, _, _, _, _, _, _, _, minCap, _⟩ := a
  obtain ⟨pending, cap, _, unlock, _, _, _, _, _, _, _, _, _, _, _, _, receiptKept, _⟩ := e
  have new_ : d.receipt.new = d.receipt.committed := same d ok _ _ receiptKept
  dsimp only
  rw [key_eq d.metas 0 (by omega), key_eq d.metas 1 (by omega), key_eq d.metas 3 (by omega)]
  refine ⟨minCap, ?_, ?_, ?_⟩
  · have := pending
    unfold AttemptAccount.after at this
    rw [new_] at this
    exact this
  · have := cap
    unfold AttemptAccount.after at this
    rw [new_] at this
    exact this
  · have := unlock
    unfold AttemptAccount.after at this
    rw [new_] at this
    exact this


theorem oldUpToDate (only : Request.OnlyIf) : ∀ d : Request, d.ok → ∀ i < 8,
    let k := key d.metas
    let field := fun off => OPos i off
    OB d.c (k 3) (field LegOff.active) ≠ 0 → OB d.c (k 3) (field LegOff.side) ≠ Percolator.SIDE_FLAT →
    let market := OK d.c (k 3) (field LegOff.market)
    OW d.c (k 3) (field LegOff.lastRefreshSlot) = d.c.slot ∧ OB d.c (k 3) (field LegOff.bankruptMark) = 0 ∧
    ORec d.c (k 4) market Market.size MktOff.magic MAGIC_MARKET ∧
    (OB d.c market MktOff.status = STATUS_ACTIVE → OW d.c market MktOff.lastOracleSlot = d.c.slot) := by
  intro d ok i hi
  have len : 5 ≤ d.metas.length := d.enough
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, ready, _⟩ := only d ok
  dsimp only
  rw [key_eq d.metas 3 (by omega), key_eq d.metas 4 (by omega)]
  intro active side
  have at_ (off : UInt64) := leg_at i off
  have live : (leg d.portfolio.old.data i).active ≠ 0 := by
    intro zero
    refine active ?_
    rw [← zero]
    unfold OB _root_.Percolator.Vault.Audit.Queue.byteAt leg Rec.Leg.readBytesAt
    rw [← at_ LegOff.active, show LegOff.active = 0 from rfl, UInt64.add_zero]
    rfl
  have sided : (leg d.portfolio.old.data i).side =
      OB d.c (d.metas[3]'(by omega)).key (OPos i LegOff.side) := by
    unfold OB _root_.Percolator.Vault.Audit.Queue.byteAt leg Rec.Leg.readBytesAt
    rw [← at_ LegOff.side]
    rfl
  obtain ⟨fresh, mark, m, among, keyIs, record, _, _, current⟩ :=
    ready i hi ⟨live, fun flat => side (sided.symm.trans flat)⟩
  have old_ : m.old = d.c.acctOrEmpty m.key := by
    obtain ⟨meta_, _, rfl⟩ := List.mem_map.mp among
    rfl
  rw [old_] at record current
  have market : OK d.c (d.metas[3]'(by omega)).key (OPos i LegOff.market) = m.key := by
    rw [keyIs]
    unfold OK _root_.Percolator.Vault.Audit.Queue.keyAt leg Rec.Leg.readBytesAt
    rw [← at_ LegOff.market]
    rfl
  obtain ⟨_, owner, size, tag⟩ := record
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine Eq.trans ?_ fresh
    unfold OW _root_.Percolator.Vault.Audit.Queue.word leg Rec.Leg.readBytesAt
    rw [← at_ LegOff.lastRefreshSlot]
    rfl
  · refine Eq.trans ?_ mark
    unfold OB _root_.Percolator.Vault.Audit.Queue.byteAt leg Rec.Leg.readBytesAt
    rw [← at_ LegOff.bankruptMark]
    rfl
  · rw [market]
    exact ⟨owner, size, tag⟩
  · rw [market]
    exact current

/-! ### Cancel -/

theorem oldOnlyYouCancel (only : Cancel.OnlyIf) : ∀ d : Cancel, d.ok →
    let k := key d.metas
    OV d.c d.pid (k 0) ∧ OR d.c d.pid (k 1) ∧ k 2 ∈ d.sg ∧
    OK d.c (k 1) PvRecOff.owner = k 2 ∧ OK d.c (k 1) PvRecOff.vault = k 0 := by
  intro d ok
  have len : 3 ≤ d.metas.length := d.enough
  obtain ⟨_, signed, _, _, vault, receipt, rv, ro, _⟩ := only d ok
  dsimp only
  rw [key_eq d.metas 0 (by omega), key_eq d.metas 1 (by omega), key_eq d.metas 2 (by omega)]
  exact ⟨⟨vault.2.1, vault.2.2.1, vault.2.2.2⟩, ⟨receipt.2.1, receipt.2.2.1, receipt.2.2.2⟩, signed, ro, rv⟩

theorem oldCancelClears (effect : Cancel.Effect) : ∀ d : Cancel, d.ok →
    let k := key d.metas
    OW d.committed (k 1) PvRecOff.pendingWithdrawShares = 0 ∧
    OW d.committed (k 1) PvRecOff.exitCapPayout = 0 ∧
    OW d.committed (k 1) PvRecOff.withdrawRequestSlot = 0 ∧
    OW d.committed (k 1) PvRecOff.withdrawUnlockSlot = 0 ∧
    OW d.committed (k 1) PvRecOff.startSlot = d.c.slot := by
  intro d ok
  have len : 3 ≤ d.metas.length := d.enough
  obtain ⟨p, cap, req, unlock, start, _, _, _, _, _, _, _, _, _, _, _, kept_, _⟩ := effect d ok
  have new_ : d.receipt.new = d.receipt.committed := same d ok _ _ kept_
  unfold AttemptAccount.after at p cap req unlock start
  rw [new_] at p cap req unlock start
  dsimp only
  rw [key_eq d.metas 1 (by omega)]
  exact ⟨p, cap, req, unlock, start⟩

/-- Both ops: the reward time is credited to the shares that were not queued. -/
theorem oldQueuedShares (only : Request.OnlyIf) (effect : Request.Effect) (effect' : Cancel.Effect) :
    (∀ d : Request, d.ok → let k := key d.metas
      (OW d.committed (k 1) PvRecOff.cumShareSlots).toNat = min (2 ^ 64 - 1)
        ((OW d.c (k 1) PvRecOff.cumShareSlots).toNat +
          ((OW d.c (k 1) PvRecOff.shares).toNat - (OW d.c (k 1) PvRecOff.pendingWithdrawShares).toNat) *
            (d.c.slot.toNat - (OW d.c (k 1) PvRecOff.lastAccrualSlot).toNat)) ∧
      OW d.committed (k 1) PvRecOff.lastAccrualSlot = d.c.slot) ∧
    (∀ d : Cancel, d.ok → let k := key d.metas
      (OW d.committed (k 1) PvRecOff.cumShareSlots).toNat = min (2 ^ 64 - 1)
        ((OW d.c (k 1) PvRecOff.cumShareSlots).toNat +
          ((OW d.c (k 1) PvRecOff.shares).toNat - (OW d.c (k 1) PvRecOff.pendingWithdrawShares).toNat) *
            (d.c.slot.toNat - (OW d.c (k 1) PvRecOff.lastAccrualSlot).toNat)) ∧
      OW d.committed (k 1) PvRecOff.lastAccrualSlot = d.c.slot) := by
  constructor
  · intro d ok
    have len : 5 ≤ d.metas.length := d.enough
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, pending, _⟩ := only d ok
    obtain ⟨_, _, _, _, cum, last, _, _, _, _, _, _, _, _, _, _, kept_, _⟩ := effect d ok
    have new_ : d.receipt.new = d.receipt.committed := same d ok _ _ kept_
    unfold AttemptAccount.after at cum last
    rw [new_] at cum last
    have zero : (byteArrayReadU64 (d.c.acctOrEmpty (d.metas[1]'(by omega)).key).data 88) = 0 := pending
    dsimp only
    rw [key_eq d.metas 1 (by omega)]
    refine ⟨?_, last⟩
    have z : (OW d.c (d.metas[1]'(by omega)).key PvRecOff.pendingWithdrawShares).toNat = 0 :=
      congrArg UInt64.toNat zero
    rw [z, Nat.sub_zero]
    exact cum
  · intro d ok
    have len : 3 ≤ d.metas.length := d.enough
    obtain ⟨_, _, _, _, _, last, cum, _, _, _, _, _, _, _, _, _, kept_, _⟩ := effect' d ok
    have new_ : d.receipt.new = d.receipt.committed := same d ok _ _ kept_
    unfold AttemptAccount.after at cum last
    rw [new_] at cum last
    dsimp only
    rw [key_eq d.metas 1 (by omega)]
    exact ⟨cum, last⟩

/-! ### Nothing else changes -/

/-- One account after either op, for the two accounts that are written. -/
theorem meta_kept {R : Type} {entry : Ptr → SolanaM Unit} {op : UInt8} {n : Nat} (d : Attempt entry op n) (ok : d.ok)
    (m : TxAccMeta) (read : ByteArray → R) (only : (d.accountAt m read).OnlyDataChanges) :
    (d.committed.acctOrEmpty m.key).lamports = (d.c.acctOrEmpty m.key).lamports ∧
    (d.committed.acctOrEmpty m.key).owner = (d.c.acctOrEmpty m.key).owner ∧
    (d.committed.acctOrEmpty m.key).data.size = (d.c.acctOrEmpty m.key).data.size := by
  have new_ := same d ok m read only
  obtain ⟨_, is, size⟩ := only
  change (d.accountAt m read).committed.lamports = (d.accountAt m read).old.lamports ∧
    (d.accountAt m read).committed.owner = (d.accountAt m read).old.owner ∧
    (d.accountAt m read).committed.data.size = (d.accountAt m read).old.data.size
  rw [← new_, is]
  exact ⟨rfl, rfl, is ▸ size⟩

theorem oldCancelNothingElse (only : Cancel.OnlyIf) (effect : Cancel.Effect) : ∀ d : Cancel, d.ok →
    let k := key d.metas
    d.calls = [] ∧ (∀ a, a ≠ k 0 → a ≠ k 1 → d.committed.acctOrEmpty a = d.c.acctOrEmpty a) ∧
    (∀ off : UInt64, off.toNat + 8 ≤ PvOff.size.toNat → off.toNat + 8 ≤ PvOff.totalPendingShares.toNat ∨
        PvOff.totalPendingShares.toNat + 8 ≤ off.toNat → OW d.committed (k 0) off = OW d.c (k 0) off) ∧
    (∀ a, (d.committed.acctOrEmpty a).lamports = (d.c.acctOrEmpty a).lamports ∧
      (d.committed.acctOrEmpty a).owner = (d.c.acctOrEmpty a).owner ∧
      (d.committed.acctOrEmpty a).data.size = (d.c.acctOrEmpty a).data.size) ∧
    (OW d.committed (k 0) PvOff.totalPendingShares).toNat + (OW d.c (k 1) PvRecOff.pendingWithdrawShares).toNat =
      (OW d.c (k 0) PvOff.totalPendingShares).toNat +
        (OW d.committed (k 1) PvRecOff.pendingWithdrawShares).toNat := by
  intro d ok
  have len : 3 ≤ d.metas.length := d.enough
  obtain ⟨_, _, _, _, _, _, _, _, enough_⟩ := only d ok
  obtain ⟨p, _, _, _, _, _, _, _, _, _, _, _, _, _, queue, record, keptR, keptV, calls, changes⟩ := effect d ok
  have newR : d.receipt.new = d.receipt.committed := same d ok _ _ keptR
  have newV : d.vault.new = d.vault.committed := same d ok _ _ keptV
  unfold AttemptAccount.after at p queue
  rw [newR] at p
  rw [newV] at queue
  dsimp only
  rw [key_eq d.metas 0 (by omega), key_eq d.metas 1 (by omega)]
  have others : ∀ a, a ≠ (d.metas[0]'(by omega)).key → a ≠ (d.metas[1]'(by omega)).key →
      d.committed.acctOrEmpty a = d.c.acctOrEmpty a := by
    intro a h0 h1
    refine changes a fun among => ?_
    rcases List.mem_cons.mp among with is | among
    · exact h0 is
    · exact h1 (List.mem_singleton.mp among)
  refine ⟨calls, others, ?_, fun a => ?_, ?_⟩
  · intro off fit apart
    obtain ⟨low, high⟩ := vault_same _ _ _ record
    change byteArrayReadU64 d.vault.committed.data off.toNat = byteArrayReadU64 d.vault.old.data off.toNat
    rw [← newV]
    change off.toNat + 8 ≤ 320 at fit
    change off.toNat + 8 ≤ 296 ∨ 304 ≤ off.toNat at apart
    rcases apart with h | h
    · exact word_of low (by omega) h
    · exact word_of high h fit
  · by_cases h0 : a = (d.metas[0]'(by omega)).key
    · subst h0
      exact meta_kept d ok _ _ keptV
    by_cases h1 : a = (d.metas[1]'(by omega)).key
    · subst h1
      exact meta_kept d ok _ _ keptR
    rw [others a h0 h1]
    exact ⟨rfl, rfl, rfl⟩
  · have le := UInt64.le_iff_toNat_le.mp enough_
    have z : (OW d.committed (d.metas[1]'(by omega)).key PvRecOff.pendingWithdrawShares).toNat = 0 :=
      congrArg UInt64.toNat p
    rw [z, Nat.add_zero]
    have q : (OW d.committed (d.metas[0]'(by omega)).key PvOff.totalPendingShares).toNat =
        (OW d.c (d.metas[0]'(by omega)).key PvOff.totalPendingShares).toNat -
          (OW d.c (d.metas[1]'(by omega)).key PvRecOff.pendingWithdrawShares).toNat := queue
    have le' : (OW d.c (d.metas[1]'(by omega)).key PvRecOff.pendingWithdrawShares).toNat ≤
        (OW d.c (d.metas[0]'(by omega)).key PvOff.totalPendingShares).toNat := le
    omega

/-! ### The rest -/

theorem oldCancelNothingQueued (only : Cancel.OnlyIf) (effect : Cancel.Effect) : ∀ d : Cancel, d.ok →
    let k := key d.metas
    OW d.c (k 1) PvRecOff.pendingWithdrawShares = 0 →
    OW d.committed (k 0) PvOff.totalPendingShares = OW d.c (k 0) PvOff.totalPendingShares ∧
    OW d.committed (k 1) PvRecOff.pendingWithdrawShares = 0 ∧ OW d.committed (k 1) PvRecOff.startSlot = d.c.slot := by
  intro d ok k zero
  obtain ⟨p, _, _, _, start⟩ := oldCancelClears effect d ok
  obtain ⟨_, _, _, _, sum⟩ := oldCancelNothingElse only effect d ok
  refine ⟨UInt64.toNat_inj.mp ?_, p, start⟩
  change (OW d.committed (key d.metas 0) PvOff.totalPendingShares).toNat =
    (OW d.c (key d.metas 0) PvOff.totalPendingShares).toNat
  change (OW d.committed (key d.metas 0) PvOff.totalPendingShares).toNat +
      (OW d.c (key d.metas 1) PvRecOff.pendingWithdrawShares).toNat =
    (OW d.c (key d.metas 0) PvOff.totalPendingShares).toNat +
      (OW d.committed (key d.metas 1) PvRecOff.pendingWithdrawShares).toNat at sum
  have a : (OW d.c (key d.metas 1) PvRecOff.pendingWithdrawShares).toNat = 0 := congrArg UInt64.toNat zero
  have b : (OW d.committed (key d.metas 1) PvRecOff.pendingWithdrawShares).toNat = 0 := congrArg UInt64.toNat p
  omega

theorem oldRequestWritesOnly (effect : Request.Effect) : ∀ d : Request, d.ok → ∀ off : UInt64,
    off.toNat + 8 ≤ PvRecOff.size.toNat →
    _root_.Percolator.Vault.Audit.Queue.Apart off _root_.Percolator.Vault.Audit.Queue.requestWords →
    OW d.committed (key d.metas 1) off = OW d.c (key d.metas 1) off := by
  intro d ok off fit apart
  have len : 5 ≤ d.metas.length := d.enough
  obtain ⟨_, _, _, _, _, _, magic, reserved, vault, owner, shares, last, start, least, _, _, kept_, _⟩ := effect d ok
  have new_ : d.receipt.new = d.receipt.committed := same d ok _ _ kept_
  rw [key_eq d.metas 1 (by omega)]
  change byteArrayReadU64 d.receipt.committed.data off.toNat = byteArrayReadU64 d.receipt.old.data off.toNat
  rw [← new_]
  have low : Same d.receipt.new.data d.receipt.old.data 0 88 :=
    (same4 magic).join ((same4 reserved).join ((same32 vault).join ((same32 owner).join
      ((same8 shares).join (same8 last)))))
  have w (p : UInt64) (member : p ∈ _root_.Percolator.Vault.Audit.Queue.requestWords) := apart p member
  have a1 := w PvRecOff.pendingWithdrawShares (by simp [_root_.Percolator.Vault.Audit.Queue.requestWords])
  have a2 := w PvRecOff.withdrawUnlockSlot (by simp [_root_.Percolator.Vault.Audit.Queue.requestWords])
  have a3 := w PvRecOff.withdrawRequestSlot (by simp [_root_.Percolator.Vault.Audit.Queue.requestWords])
  have a4 := w PvRecOff.exitCapPayout (by simp [_root_.Percolator.Vault.Audit.Queue.requestWords])
  have a5 := w PvRecOff.cumShareSlots (by simp [_root_.Percolator.Vault.Audit.Queue.requestWords])
  have a6 := w PvRecOff.lastAccrualSlot (by simp [_root_.Percolator.Vault.Audit.Queue.requestWords])
  change off.toNat + 8 ≤ 88 ∨ 96 ≤ off.toNat at a1
  change off.toNat + 8 ≤ 96 ∨ 104 ≤ off.toNat at a2
  change off.toNat + 8 ≤ 112 ∨ 120 ≤ off.toNat at a3
  change off.toNat + 8 ≤ 120 ∨ 128 ≤ off.toNat at a4
  change off.toNat + 8 ≤ 136 ∨ 144 ≤ off.toNat at a5
  change off.toNat + 8 ≤ 144 ∨ 152 ≤ off.toNat at a6
  change off.toNat + 8 ≤ 152 at fit
  have : off.toNat + 8 ≤ 88 ∨ (104 ≤ off.toNat ∧ off.toNat + 8 ≤ 112) ∨
      (128 ≤ off.toNat ∧ off.toNat + 8 ≤ 136) := by omega
  rcases this with h | h | h
  · exact word_of low (by omega) h
  · exact word_of (same8 start) h.1 h.2
  · exact word_of (same8 least) h.1 h.2

theorem oldCancelWritesOnly (effect : Cancel.Effect) : ∀ d : Cancel, d.ok → ∀ off : UInt64,
    off.toNat + 8 ≤ PvRecOff.size.toNat →
    _root_.Percolator.Vault.Audit.Queue.Apart off
      (PvRecOff.startSlot :: _root_.Percolator.Vault.Audit.Queue.requestWords) →
    OW d.committed (key d.metas 1) off = OW d.c (key d.metas 1) off := by
  intro d ok off fit apart
  have len : 3 ≤ d.metas.length := d.enough
  obtain ⟨_, _, _, _, _, _, _, magic, reserved, vault, owner, shares, last, least, _, _, kept_, _⟩ := effect d ok
  have new_ : d.receipt.new = d.receipt.committed := same d ok _ _ kept_
  rw [key_eq d.metas 1 (by omega)]
  change byteArrayReadU64 d.receipt.committed.data off.toNat = byteArrayReadU64 d.receipt.old.data off.toNat
  rw [← new_]
  have low : Same d.receipt.new.data d.receipt.old.data 0 88 :=
    (same4 magic).join ((same4 reserved).join ((same32 vault).join ((same32 owner).join
      ((same8 shares).join (same8 last)))))
  have w (p : UInt64) (member : p ∈ PvRecOff.startSlot :: _root_.Percolator.Vault.Audit.Queue.requestWords) :=
    apart p member
  have a0 := w PvRecOff.startSlot List.mem_cons_self
  have a1 := w PvRecOff.pendingWithdrawShares (by simp [_root_.Percolator.Vault.Audit.Queue.requestWords])
  have a2 := w PvRecOff.withdrawUnlockSlot (by simp [_root_.Percolator.Vault.Audit.Queue.requestWords])
  have a3 := w PvRecOff.withdrawRequestSlot (by simp [_root_.Percolator.Vault.Audit.Queue.requestWords])
  have a4 := w PvRecOff.exitCapPayout (by simp [_root_.Percolator.Vault.Audit.Queue.requestWords])
  have a5 := w PvRecOff.cumShareSlots (by simp [_root_.Percolator.Vault.Audit.Queue.requestWords])
  have a6 := w PvRecOff.lastAccrualSlot (by simp [_root_.Percolator.Vault.Audit.Queue.requestWords])
  change off.toNat + 8 ≤ 104 ∨ 112 ≤ off.toNat at a0
  change off.toNat + 8 ≤ 88 ∨ 96 ≤ off.toNat at a1
  change off.toNat + 8 ≤ 96 ∨ 104 ≤ off.toNat at a2
  change off.toNat + 8 ≤ 112 ∨ 120 ≤ off.toNat at a3
  change off.toNat + 8 ≤ 120 ∨ 128 ≤ off.toNat at a4
  change off.toNat + 8 ≤ 136 ∨ 144 ≤ off.toNat at a5
  change off.toNat + 8 ≤ 144 ∨ 152 ≤ off.toNat at a6
  change off.toNat + 8 ≤ 152 at fit
  have : off.toNat + 8 ≤ 88 ∨ (128 ≤ off.toNat ∧ off.toNat + 8 ≤ 136) := by omega
  rcases this with h | h
  · exact word_of low (by omega) h
  · exact word_of (same8 least) h.1 h.2

theorem oldRequestNothingElse (only : Request.OnlyIf) (effect : Request.Effect) : ∀ d : Request, d.ok →
    let k := key d.metas
    d.calls = [] ∧ (∀ a, a ≠ k 0 → a ≠ k 1 → d.committed.acctOrEmpty a = d.c.acctOrEmpty a) ∧
    (∀ off : UInt64, off.toNat + 8 ≤ PvOff.size.toNat → off.toNat + 8 ≤ PvOff.totalPendingShares.toNat ∨
        PvOff.totalPendingShares.toNat + 8 ≤ off.toNat → OW d.committed (k 0) off = OW d.c (k 0) off) ∧
    (∀ a, (d.committed.acctOrEmpty a).lamports = (d.c.acctOrEmpty a).lamports ∧
      (d.committed.acctOrEmpty a).owner = (d.c.acctOrEmpty a).owner ∧
      (d.committed.acctOrEmpty a).data.size = (d.c.acctOrEmpty a).data.size) ∧
    (OW d.committed (k 0) PvOff.totalPendingShares).toNat + (OW d.c (k 1) PvRecOff.pendingWithdrawShares).toNat =
      (OW d.c (k 0) PvOff.totalPendingShares).toNat +
        (OW d.committed (k 1) PvRecOff.pendingWithdrawShares).toNat := by
  intro d ok
  have len : 5 ≤ d.metas.length := d.enough
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, pending, _⟩ := only d ok
  obtain ⟨p, _, _, _, _, _, _, _, _, _, _, _, _, _, queue, record, keptR, keptV, calls, changes⟩ := effect d ok
  have newR : d.receipt.new = d.receipt.committed := same d ok _ _ keptR
  have newV : d.vault.new = d.vault.committed := same d ok _ _ keptV
  unfold AttemptAccount.after at p queue
  rw [newR] at p
  rw [newV] at queue
  dsimp only
  rw [key_eq d.metas 0 (by omega), key_eq d.metas 1 (by omega)]
  have others : ∀ a, a ≠ (d.metas[0]'(by omega)).key → a ≠ (d.metas[1]'(by omega)).key →
      d.committed.acctOrEmpty a = d.c.acctOrEmpty a := by
    intro a h0 h1
    refine changes a fun among => ?_
    rcases List.mem_cons.mp among with is | among
    · exact h0 is
    · exact h1 (List.mem_singleton.mp among)
  refine ⟨calls, others, ?_, fun a => ?_, ?_⟩
  · intro off fit apart
    obtain ⟨low, high⟩ := vault_same _ _ _ record
    change byteArrayReadU64 d.vault.committed.data off.toNat = byteArrayReadU64 d.vault.old.data off.toNat
    rw [← newV]
    change off.toNat + 8 ≤ 320 at fit
    change off.toNat + 8 ≤ 296 ∨ 304 ≤ off.toNat at apart
    rcases apart with h | h
    · exact word_of low (by omega) h
    · exact word_of high h fit
  · by_cases h0 : a = (d.metas[0]'(by omega)).key
    · subst h0
      exact meta_kept d ok _ _ keptV
    by_cases h1 : a = (d.metas[1]'(by omega)).key
    · subst h1
      exact meta_kept d ok _ _ keptR
    rw [others a h0 h1]
    exact ⟨rfl, rfl, rfl⟩
  · have z : (OW d.c (d.metas[1]'(by omega)).key PvRecOff.pendingWithdrawShares).toNat = 0 :=
      congrArg UInt64.toNat pending
    have q : (OW d.committed (d.metas[0]'(by omega)).key PvOff.totalPendingShares).toNat =
        (OW d.c (d.metas[0]'(by omega)).key PvOff.totalPendingShares).toNat + (byteArrayReadU64 d.ix 1).toNat :=
      queue
    have p' : (OW d.committed (d.metas[1]'(by omega)).key PvRecOff.pendingWithdrawShares).toNat =
        (byteArrayReadU64 d.ix 1).toNat := congrArg UInt64.toNat p
    omega

/-! ### The liveness sentences -/

/-- An attempt with the callee of a chain without calls. -/
def attempt {op : UInt8} {n : Nat} (c : Chain) (pid : Pubkey) (metas : List TxAccMeta) (sg : List Pubkey)
    (ix : ByteArray) (enough : n ≤ metas.length) (fits : AgaveTxBounds c metas sg ix)
    (opcode : 0 < ix.size ∧ byteArrayRead ix 0 = op) : Attempt entry op n :=
  { c, pid, sg, ix, metas, cpi := defaultCpiHandler, linked := [], returns := fun _ _ => none, enough, fits, opcode,
    policy := defaultCpiHandler_satisfies_cpiPolicyNested _, unlinked := unlinked_nil }

theorem routes {op : UInt8} {n : Nat} (d : Attempt entry op n) (handler : Ptr → SolanaM Unit)
    (row : (op, handler) ∈ _root_.Percolator.PercolatorVault.V3.rows) :
    entry ACC_MEM_LO d.start = handler ACC_MEM_LO d.start :=
  Handler.dispatchRows_run d.fits d.opcode.1 (d.opcode.2.symm ▸ row) (by decide)

theorem ran {op : UInt8} {n : Nat} (d : Attempt entry op n) (other : Ptr → SolanaM Unit)
    (dispatch : entry ACC_MEM_LO d.start = other ACC_MEM_LO d.start) (ok : d.ok) :
    RanCalling other d.c d.metas d.sg d.ix d.pid d.committed d.calls := by
  obtain ⟨post, run⟩ := ok
  refine ⟨d.start, post, rfl, rfl, rfl, rfl, rfl, rfl, rfl, d.policy, d.unlinked, dispatch ▸ run, ?_, ?_⟩
  · unfold Attempt.committed
    rw [run]
  · unfold Attempt.calls
    rw [run]

theorem oldCancelWorks (works : Cancel.Works) (effect : Cancel.Effect)
 :
    ∀ (c : Chain) (pid : Pubkey) (metas : List TxAccMeta) (sg : List Pubkey) (ix : ByteArray),
    ConstructiveChainAuto.LocalTxSetup c metas sg ix pid →
    metas.length = 3 → (∀ m ∈ metas.take 2, m.isWritable = true) → 0 < ix.size → byteArrayRead ix 0 = 6 →
    key metas 2 ∈ sg → OV c pid (key metas 0) → OR c pid (key metas 1) →
    (c.acctOrEmpty (key metas 0)).lamports ≠ 0 → (c.acctOrEmpty (key metas 1)).lamports ≠ 0 →
    OK c (key metas 1) PvRecOff.owner = key metas 2 → OK c (key metas 1) PvRecOff.vault = key metas 0 →
    OW c (key metas 1) PvRecOff.pendingWithdrawShares ≤ OW c (key metas 0) PvOff.totalPendingShares →
    ∃ after, RanCalling Queue.cancelEntry c metas sg ix pid after [] := by
  intro c pid metas sg ix setup len writable size op signed vault receipt lv lr owner vk queued
  let d : Cancel := attempt c pid metas sg ix (by change 3 ≤ metas.length; omega) setup.bounds ⟨size, op⟩
  have w : ∀ i (h : i < 2), metaIsWritable metas (metas[i]'(by omega)).key = true := fun i h => by
    refine List.any_eq_true.mpr ⟨metas[i]'(by omega), List.getElem_mem _, ?_⟩
    have := writable (metas[i]'(by omega)) (List.mem_take_iff_getElem.mpr ⟨i, by omega, rfl⟩)
    simp [this]
  rw [key_eq metas 0 (by omega)] at vault lv vk queued
  rw [key_eq metas 1 (by omega)] at receipt lr owner vk queued
  rw [key_eq metas 2 (by omega)] at signed owner
  have allowed : d.Allowed :=
    ⟨len, signed, w 0 (by omega), w 1 (by omega), ⟨lv, vault.1, vault.2.1, vault.2.2⟩,
      ⟨lr, receipt.1, receipt.2.1, receipt.2.2⟩, vk, owner, queued⟩
  have ok : d.ok := works d setup.keys allowed
  have calls : d.calls = [] := by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, none_, _⟩ := effect d ok
    exact none_
  exact ⟨d.committed, calls ▸ ran d Queue.cancelEntry (routes d _ (by simp [_root_.Percolator.PercolatorVault.V3.rows])) ok⟩

theorem oldRequestWorks (works : Request.Works) (effect : Request.Effect)
 :
    ∀ (c : Chain) (pid : Pubkey) (metas : List TxAccMeta) (sg : List Pubkey) (ix : ByteArray),
    ConstructiveChainAuto.LocalTxSetup c metas sg ix pid →
    5 ≤ metas.length → (∀ m ∈ metas.take 2, m.isWritable = true) → 17 ≤ ix.size → byteArrayRead ix 0 = 5 →
    let k := key metas
    let asked := byteArrayReadU64 ix 1
    let shares := OW c (k 1) PvRecOff.shares
    let total := OW c (k 0) PvOff.totalShares
    k 2 ∈ sg → OV c pid (k 0) → OR c pid (k 1) → OP c (k 0) (k 4) (k 3) →
    (c.acctOrEmpty (k 0)).lamports ≠ 0 → (c.acctOrEmpty (k 1)).lamports ≠ 0 → (c.acctOrEmpty (k 3)).lamports ≠ 0 →
    OK c (k 1) PvRecOff.owner = k 2 → OK c (k 1) PvRecOff.vault = k 0 →
    OW c (k 1) PvRecOff.pendingWithdrawShares = 0 →
    0 < asked → asked ≤ shares → shares ≤ total → DEAD_PV_SHARES.toNat ≤ total.toNat - asked.toNat →
    (OW c (k 3) PflOff.capital).toNat + (OW c (k 3) PflOff.totalLockedMm).toNat < 2 ^ 64 →
    (byteArrayReadU64 ix 9).toNat ≤ _root_.Percolator.Vault.Audit.Queue.capNow c (k 0) (k 3) asked →
    c.slot.toNat + (OW c (k 0) PvOff.withdrawDelaySlots).toNat < 2 ^ 64 →
    (OW c (k 0) PvOff.totalPendingShares).toNat + asked.toNat < 2 ^ 64 →
    (∀ i < 8, _root_.Percolator.Vault.Audit.Queue.PositionReady c (k 4) (k 3) ((metas.drop 5).map (·.key)) i) →
    ∃ after, RanCalling Queue.requestEntry c metas sg ix pid after [] := by
  intro c pid metas sg ix setup len writable size op k asked shares total signed vault receipt pfl lv lr lp owner vk
    pending pos le leTotal dead value minCap delay queued ready
  let d : Request := attempt c pid metas sg ix len setup.bounds ⟨by omega, op⟩
  have w : ∀ i (h : i < 2), metaIsWritable metas (metas[i]'(by omega)).key = true := fun i h => by
    refine List.any_eq_true.mpr ⟨metas[i]'(by omega), List.getElem_mem _, ?_⟩
    have := writable (metas[i]'(by omega)) (List.mem_take_iff_getElem.mpr ⟨i, by omega, rfl⟩)
    simp [this]
  have h0 := key_eq metas 0 (by omega)
  have h1 := key_eq metas 1 (by omega)
  have h2 := key_eq metas 2 (by omega)
  have h3 := key_eq metas 3 (by omega)
  have h4 := key_eq metas 4 (by omega)
  obtain ⟨core, folio, pflRec⟩ := pfl
  have pdata : d.portfolio.old.data = (c.acctOrEmpty (metas[3]'(by omega)).key).data := rfl
  have legs : ∀ i < 8, Open d.portfolio.old.data i →
      Ready d.portfolio.old.data i d.c.slot d.core.key (d.passed id) := by
    intro i hi opened
    have own : d.portfolio.old = d.c.acctOrEmpty (k 3) := by
      rw [show k 3 = _ from h3]
      rfl
    have coreIs : k 4 = d.core.key := h4
    exact coreIs ▸ ready_of_position d (k 4) (k 3) i own (ready i hi) opened
  have allowed : d.Allowed := by
    have v0 : (c.acctOrEmpty (k 0)) = d.vault.old := by
      rw [show k 0 = _ from h0]
      rfl
    have r1 : (c.acctOrEmpty (k 1)) = d.receipt.old := by
      rw [show k 1 = _ from h1]
      rfl
    have p3 : (c.acctOrEmpty (k 3)) = d.portfolio.old := by
      rw [show k 3 = _ from h3]
      rfl
    refine ⟨size, ?_, w 0 (by omega), w 1 (by omega), ?_, ?_, ?_, ?_, ?_, ?_, ?_, pos, ?_, ?_, ?_, ?_, legs, ?_, ?_,
      ?_, ?_⟩
    · change (metas[2]'(by omega)).key ∈ sg
      rw [show k 2 = _ from h2] at signed
      exact signed
    · exact ⟨v0 ▸ lv, v0 ▸ vault.1, v0 ▸ vault.2.1, v0 ▸ vault.2.2⟩
    · exact ⟨r1 ▸ lr, r1 ▸ receipt.1, r1 ▸ receipt.2.1, r1 ▸ receipt.2.2⟩
    · have : (c.acctOrEmpty (k 3)).owner = (metas[4]'(by omega)).key := pflRec.1.trans h4
      exact ⟨p3 ▸ lp, p3 ▸ this, p3 ▸ pflRec.2.1, p3 ▸ pflRec.2.2⟩
    · rw [show k 1 = _ from h1, show k 0 = _ from h0] at vk
      exact vk
    · rw [show k 1 = _ from h1, show k 2 = _ from h2] at owner
      exact owner
    · rw [show k 4 = _ from h4, show k 0 = _ from h0] at core
      exact core.symm
    · rw [show k 3 = _ from h3, show k 0 = _ from h0] at folio
      exact folio.symm
    · change asked ≤ d.receipt.before.shares
      have : shares = d.receipt.before.shares := by
        change OW c (k 1) PvRecOff.shares = _
        rw [show k 1 = _ from h1]
        rfl
      exact this ▸ le
    · have : total = d.vault.before.totalShares := by
        change OW c (k 0) PvOff.totalShares = _
        rw [show k 0 = _ from h0]
        rfl
      change deadShares ≤ d.vault.before.totalShares.toNat - asked.toNat
      exact this ▸ dead
    · rw [show k 1 = _ from h1] at pending
      exact pending
    · change (byteArrayReadU64 ix 9).toNat ≤ d.cap
      have : _root_.Percolator.Vault.Audit.Queue.capNow c (k 0) (k 3) asked = d.cap := by
        unfold _root_.Percolator.Vault.Audit.Queue.capNow
        rw [show k 0 = _ from h0, show k 3 = _ from h3]
        rfl
      exact this ▸ minCap
    · have a : shares = d.receipt.before.shares := by
        change OW c (k 1) PvRecOff.shares = _
        rw [show k 1 = _ from h1]
        rfl
      have b : total = d.vault.before.totalShares := by
        change OW c (k 0) PvOff.totalShares = _
        rw [show k 0 = _ from h0]
        rfl
      exact a ▸ b ▸ leTotal
    · rw [show k 0 = _ from h0] at queued
      exact queued
    · rw [show k 3 = _ from h3] at value
      exact value
    · rw [show k 0 = _ from h0] at delay
      exact delay
  have ok : d.ok := works d setup.keys allowed
  have calls : d.calls = [] := by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, none_, _⟩ := effect d ok
    exact none_
  exact ⟨d.committed, calls ▸ ran d Queue.requestEntry (routes d _ (by simp [_root_.Percolator.PercolatorVault.V3.rows])) ok⟩

/-! ## The old sentences themselves

`Narrow` is what an old successful run needs to be one the new sentences speak of. `narrow` shows what gives it. -/

def Narrow {h : Ptr → SolanaM Unit} (op : UInt8) (n : Nat) (q : _root_.Percolator.Vault.Audit.Queue.Done h) : Prop :=
  ∃ d : Attempt entry op n, d.ok ∧ d.c = q.c ∧ d.pid = q.pid ∧ d.metas = q.metas ∧ d.sg = q.sg ∧ d.ix = q.ix ∧
    d.committed = q.after ∧ d.calls = q.calls

/-- The whole program gets from its own start state what the handler gets from any state of that call. -/
def SameRun (h : Ptr → SolanaM Unit) (op : UInt8) : Prop := ∀ (c : Chain) (ms : List TxAccMeta) (sg : List Pubkey)
    (ix : ByteArray) (pid : Pubkey) (st post : SvmState), 0 < ix.size → byteArrayRead ix 0 = op →
    st.mem = (serializeTx c ms sg ix pid).mem → st.stackSp = STACK_MEM_HI → st.slot = c.slot →
    st.unixTimestamp = c.unixTimestamp → st.cpiCalls = [] → st.callerProgramId = pubkeyToBytes pid →
    st.callerSlotPrivileges = (serializeTx c ms sg ix pid).callerSlotPrivileges →
    CpiPolicyNested pid st.cpiHandler → PinnedUnlinked st.linkedCalleeProgs → h ACC_MEM_LO st = .ok () post →
    ∃ post', entry ACC_MEM_LO { serializeTxWithCpi c ms sg ix pid st.cpiHandler with
        linkedCalleeProgs := st.linkedCalleeProgs, cpiReturnDataHandler := st.cpiReturnDataHandler } =
      .ok () post' ∧ commitIx c ms sg post' = commitIx c ms sg post ∧ post'.cpiCalls = post.cpiCalls

theorem narrow {h : Ptr → SolanaM Unit} {op : UInt8} {n : Nat} (run : SameRun h op)
    (q : _root_.Percolator.Vault.Audit.Queue.Done h) (opcode : 0 < q.ix.size ∧ byteArrayRead q.ix 0 = op)
    (enough : n ≤ q.metas.length) : Narrow op n q := by
  obtain ⟨st, post, a, b, c, d', e, f, g, policy, unlinked, ran_, commit, calls⟩ := q.ran
  obtain ⟨post', ran', commit', calls'⟩ :=
    run _ _ _ _ _ st post opcode.1 opcode.2 a b c d' e f g policy unlinked ran_
  let d : Attempt entry op n :=
    { c := q.c, pid := q.pid, sg := q.sg, ix := q.ix, metas := q.metas, cpi := st.cpiHandler,
      linked := st.linkedCalleeProgs, returns := st.cpiReturnDataHandler, enough, fits := q.bounds, opcode,
      policy, unlinked }
  have ran'' : entry ACC_MEM_LO d.start = .ok () post' := ran'
  refine ⟨d, ⟨post', ran''⟩, rfl, rfl, rfl, rfl, rfl, ?_, ?_⟩
  · unfold Attempt.committed
    rw [ran'']
    exact commit'.trans commit.symm
  · unfold Attempt.calls
    rw [ran'']
    exact calls'.trans calls

end Draft

namespace Percolator.Vault.Audit.Queue

open LeanSVM LeanSVM.Verify LeanSVM.Verify.ConstructiveChainAuto Percolator Percolator.PercolatorVault
open Percolator.PercolatorVault.Queue (requestEntry cancelEntry)

/-! Each `B_X` is the body of the old sentence `X`: the `example` checks it. -/

def B_OnlyYouRequest (q : Request) : Prop :=
  IsVault q.c q.pid (q.key 0) ∧ IsReceipt q.c q.pid (q.key 1) ∧
  IsVaultPortfolio q.c (q.key 0) (q.key 4) (q.key 3) ∧
  q.key 2 ∈ q.sg ∧ keyAt q.c (q.key 1) PvRecOff.owner = q.key 2 ∧ keyAt q.c (q.key 1) PvRecOff.vault = q.key 0 ∧
  word q.c (q.key 1) PvRecOff.pendingWithdrawShares = 0 ∧
  0 < q.asked ∧ q.asked ≤ word q.c (q.key 1) PvRecOff.shares
example : OnlyYouRequest ↔ ∀ q : Request, B_OnlyYouRequest q := Iff.rfl

def B_RequestRecords (q : Request) : Prop :=
  q.minCap.toNat ≤ q.cap ∧
  word q.after (q.key 1) PvRecOff.pendingWithdrawShares = q.asked ∧
  (word q.after (q.key 1) PvRecOff.exitCapPayout).toNat = q.cap ∧
  (word q.after (q.key 1) PvRecOff.withdrawUnlockSlot).toNat =
    q.c.slot.toNat + (word q.c (q.key 0) PvOff.withdrawDelaySlots).toNat
example : RequestRecords ↔ ∀ q : Request, B_RequestRecords q := Iff.rfl

def B_RequestOnlyUpToDate (q : Request) : Prop :=
  ∀ i < 8,
  let field := fun off => positionAt i off
  byteAt q.c (q.key 3) (field LegOff.active) ≠ 0 → byteAt q.c (q.key 3) (field LegOff.side) ≠ SIDE_FLAT →
  let market := keyAt q.c (q.key 3) (field LegOff.market)
  word q.c (q.key 3) (field LegOff.lastRefreshSlot) = q.c.slot ∧ byteAt q.c (q.key 3) (field LegOff.bankruptMark) = 0 ∧
  Record q.c (q.key 4) market Market.size MktOff.magic MAGIC_MARKET ∧
  (byteAt q.c market MktOff.status = STATUS_ACTIVE → word q.c market MktOff.lastOracleSlot = q.c.slot)
example : RequestOnlyUpToDate ↔ ∀ q : Request, B_RequestOnlyUpToDate q := Iff.rfl

def B_OnlyYouCancel (x : Cancel) : Prop :=
  IsVault x.c x.pid (x.key 0) ∧ IsReceipt x.c x.pid (x.key 1) ∧
  x.key 2 ∈ x.sg ∧ keyAt x.c (x.key 1) PvRecOff.owner = x.key 2 ∧ keyAt x.c (x.key 1) PvRecOff.vault = x.key 0
example : OnlyYouCancel ↔ ∀ q : Cancel, B_OnlyYouCancel q := Iff.rfl

def B_CancelClears (x : Cancel) : Prop :=
  word x.after (x.key 1) PvRecOff.pendingWithdrawShares = 0 ∧
  word x.after (x.key 1) PvRecOff.exitCapPayout = 0 ∧
  word x.after (x.key 1) PvRecOff.withdrawRequestSlot = 0 ∧
  word x.after (x.key 1) PvRecOff.withdrawUnlockSlot = 0 ∧
  word x.after (x.key 1) PvRecOff.startSlot = x.c.slot
example : CancelClears ↔ ∀ q : Cancel, B_CancelClears q := Iff.rfl

def B_CancelWithNothingQueued (x : Cancel) : Prop :=
  word x.c (x.key 1) PvRecOff.pendingWithdrawShares = 0 →
  word x.after (x.key 0) PvOff.totalPendingShares = word x.c (x.key 0) PvOff.totalPendingShares ∧
  word x.after (x.key 1) PvRecOff.pendingWithdrawShares = 0 ∧
  word x.after (x.key 1) PvRecOff.startSlot = x.c.slot
example : CancelWithNothingQueued ↔ ∀ q : Cancel, B_CancelWithNothingQueued q := Iff.rfl

def B_RequestWritesOnly (q : Request) : Prop :=
  ∀ off : UInt64, off.toNat + 8 ≤ PvRecOff.size.toNat →
  Apart off requestWords → word q.after (q.key 1) off = word q.c (q.key 1) off
example : RequestWritesOnly ↔ ∀ q : Request, B_RequestWritesOnly q := Iff.rfl

def B_CancelWritesOnly (x : Cancel) : Prop :=
  ∀ off : UInt64, off.toNat + 8 ≤ PvRecOff.size.toNat →
  Apart off (PvRecOff.startSlot :: requestWords) → word x.after (x.key 1) off = word x.c (x.key 1) off
example : CancelWritesOnly ↔ ∀ q : Cancel, B_CancelWritesOnly q := Iff.rfl

def B_QueuedSharesEarnNothing {entry : Ptr → SolanaM Unit} (a : Done entry) : Prop :=
  (word a.after (a.key 1) PvRecOff.cumShareSlots).toNat = min (2 ^ 64 - 1)
    ((word a.c (a.key 1) PvRecOff.cumShareSlots).toNat +
      ((word a.c (a.key 1) PvRecOff.shares).toNat - (word a.c (a.key 1) PvRecOff.pendingWithdrawShares).toNat) *
        (a.c.slot.toNat - (word a.c (a.key 1) PvRecOff.lastAccrualSlot).toNat)) ∧
  word a.after (a.key 1) PvRecOff.lastAccrualSlot = a.c.slot
example : QueuedSharesEarnNothing ↔ ∀ (e : Ptr → SolanaM Unit), e = Queue.requestEntry ∨ e = Queue.cancelEntry →
    ∀ a : Done e, B_QueuedSharesEarnNothing a := Iff.rfl

def B_NothingElseChanges {entry : Ptr → SolanaM Unit} (a : Done entry) : Prop :=
  a.calls = [] ∧
  (∀ k, k ≠ a.key 0 → k ≠ a.key 1 → a.after.acctOrEmpty k = a.c.acctOrEmpty k) ∧
  (∀ off : UInt64, off.toNat + 8 ≤ PvOff.size.toNat → off.toNat + 8 ≤ PvOff.totalPendingShares.toNat ∨
      PvOff.totalPendingShares.toNat + 8 ≤ off.toNat →
    word a.after (a.key 0) off = word a.c (a.key 0) off) ∧
  (∀ k, (a.after.acctOrEmpty k).lamports = (a.c.acctOrEmpty k).lamports ∧
    (a.after.acctOrEmpty k).owner = (a.c.acctOrEmpty k).owner ∧
    (a.after.acctOrEmpty k).data.size = (a.c.acctOrEmpty k).data.size) ∧
  (word a.after (a.key 0) PvOff.totalPendingShares).toNat +
      (word a.c (a.key 1) PvRecOff.pendingWithdrawShares).toNat =
    (word a.c (a.key 0) PvOff.totalPendingShares).toNat +
      (word a.after (a.key 1) PvRecOff.pendingWithdrawShares).toNat
example : NothingElseChanges ↔ ∀ (e : Ptr → SolanaM Unit), e = Queue.requestEntry ∨ e = Queue.cancelEntry →
    ∀ a : Done e, B_NothingElseChanges a := Iff.rfl
theorem new_OnlyYouRequest (only : _root_.Percolator.Vault.Audit.Requests.Request.OnlyIf) (q : Request) (is : Draft.Narrow 5 5 q) : B_OnlyYouRequest q := by
  obtain ⟨d, ok, hc, hp, hm, hs, hi, ha, hk⟩ := is
  have h := Draft.oldOnlyYouRequest only d ok
  unfold B_OnlyYouRequest
  simp only [Done.key, Request.asked, Request.minCap, Request.cap, ← hc, ← hp,
    ← hm, ← hs, ← hi, ← ha, ← hk]
  exact h

theorem new_RequestRecords (only : _root_.Percolator.Vault.Audit.Requests.Request.OnlyIf) (effect : _root_.Percolator.Vault.Audit.Requests.Request.Effect) (q : Request) (is : Draft.Narrow 5 5 q) : B_RequestRecords q := by
  obtain ⟨d, ok, hc, hp, hm, hs, hi, ha, hk⟩ := is
  have h := Draft.oldRequestRecords only effect d ok
  unfold B_RequestRecords
  simp only [Done.key, Request.asked, Request.minCap, Request.cap, ← hc, ← hp,
    ← hm, ← hs, ← hi, ← ha, ← hk]
  exact h

theorem new_RequestOnlyUpToDate (only : _root_.Percolator.Vault.Audit.Requests.Request.OnlyIf) (q : Request) (is : Draft.Narrow 5 5 q) : B_RequestOnlyUpToDate q := by
  obtain ⟨d, ok, hc, hp, hm, hs, hi, ha, hk⟩ := is
  have h := Draft.oldUpToDate only d ok
  unfold B_RequestOnlyUpToDate
  simp only [Done.key, Request.asked, Request.minCap, Request.cap, ← hc, ← hp,
    ← hm, ← hs, ← hi, ← ha, ← hk]
  exact h

theorem new_OnlyYouCancel (only : _root_.Percolator.Vault.Audit.Requests.Cancel.OnlyIf) (q : Cancel) (is : Draft.Narrow 6 3 q) : B_OnlyYouCancel q := by
  obtain ⟨d, ok, hc, hp, hm, hs, hi, ha, hk⟩ := is
  have h := Draft.oldOnlyYouCancel only d ok
  unfold B_OnlyYouCancel
  simp only [Done.key, Request.asked, Request.minCap, Request.cap, ← hc, ← hp,
    ← hm, ← hs, ← hi, ← ha, ← hk]
  exact h

theorem new_CancelClears (effect : _root_.Percolator.Vault.Audit.Requests.Cancel.Effect) (q : Cancel) (is : Draft.Narrow 6 3 q) : B_CancelClears q := by
  obtain ⟨d, ok, hc, hp, hm, hs, hi, ha, hk⟩ := is
  have h := Draft.oldCancelClears effect d ok
  unfold B_CancelClears
  simp only [Done.key, Request.asked, Request.minCap, Request.cap, ← hc, ← hp,
    ← hm, ← hs, ← hi, ← ha, ← hk]
  exact h

theorem new_CancelWithNothingQueued (only : _root_.Percolator.Vault.Audit.Requests.Cancel.OnlyIf) (effect : _root_.Percolator.Vault.Audit.Requests.Cancel.Effect) (q : Cancel) (is : Draft.Narrow 6 3 q) : B_CancelWithNothingQueued q := by
  obtain ⟨d, ok, hc, hp, hm, hs, hi, ha, hk⟩ := is
  have h := Draft.oldCancelNothingQueued only effect d ok
  unfold B_CancelWithNothingQueued
  simp only [Done.key, Request.asked, Request.minCap, Request.cap, ← hc, ← hp,
    ← hm, ← hs, ← hi, ← ha, ← hk]
  exact h

theorem new_RequestWritesOnly (effect : _root_.Percolator.Vault.Audit.Requests.Request.Effect) (q : Request) (is : Draft.Narrow 5 5 q) : B_RequestWritesOnly q := by
  obtain ⟨d, ok, hc, hp, hm, hs, hi, ha, hk⟩ := is
  have h := Draft.oldRequestWritesOnly effect d ok
  unfold B_RequestWritesOnly
  simp only [Done.key, Request.asked, Request.minCap, Request.cap, ← hc, ← hp,
    ← hm, ← hs, ← hi, ← ha, ← hk]
  exact h

theorem new_CancelWritesOnly (effect : _root_.Percolator.Vault.Audit.Requests.Cancel.Effect) (q : Cancel) (is : Draft.Narrow 6 3 q) : B_CancelWritesOnly q := by
  obtain ⟨d, ok, hc, hp, hm, hs, hi, ha, hk⟩ := is
  have h := Draft.oldCancelWritesOnly effect d ok
  unfold B_CancelWritesOnly
  simp only [Done.key, Request.asked, Request.minCap, Request.cap, ← hc, ← hp,
    ← hm, ← hs, ← hi, ← ha, ← hk]
  exact h

theorem new5_QueuedSharesEarnNothing {e : Ptr → SolanaM Unit} (only : _root_.Percolator.Vault.Audit.Requests.Request.OnlyIf) (effect : _root_.Percolator.Vault.Audit.Requests.Request.Effect) (effect' : _root_.Percolator.Vault.Audit.Requests.Cancel.Effect) (q : Done e) (is : Draft.Narrow 5 5 q) : B_QueuedSharesEarnNothing q := by
  obtain ⟨d, ok, hc, hp, hm, hs, hi, ha, hk⟩ := is
  have h := (Draft.oldQueuedShares only effect effect').1 d ok
  unfold B_QueuedSharesEarnNothing
  simp only [Done.key, Request.asked, Request.minCap, Request.cap, ← hc, ← hp,
    ← hm, ← hs, ← hi, ← ha, ← hk]
  exact h

theorem new6_QueuedSharesEarnNothing {e : Ptr → SolanaM Unit} (only : _root_.Percolator.Vault.Audit.Requests.Request.OnlyIf) (effect : _root_.Percolator.Vault.Audit.Requests.Request.Effect) (effect' : _root_.Percolator.Vault.Audit.Requests.Cancel.Effect) (q : Done e) (is : Draft.Narrow 6 3 q) : B_QueuedSharesEarnNothing q := by
  obtain ⟨d, ok, hc, hp, hm, hs, hi, ha, hk⟩ := is
  have h := (Draft.oldQueuedShares only effect effect').2 d ok
  unfold B_QueuedSharesEarnNothing
  simp only [Done.key, Request.asked, Request.minCap, Request.cap, ← hc, ← hp,
    ← hm, ← hs, ← hi, ← ha, ← hk]
  exact h

theorem new5_NothingElseChanges {e : Ptr → SolanaM Unit} (only : _root_.Percolator.Vault.Audit.Requests.Request.OnlyIf) (effect : _root_.Percolator.Vault.Audit.Requests.Request.Effect) (q : Done e) (is : Draft.Narrow 5 5 q) : B_NothingElseChanges q := by
  obtain ⟨d, ok, hc, hp, hm, hs, hi, ha, hk⟩ := is
  have h := Draft.oldRequestNothingElse only effect d ok
  unfold B_NothingElseChanges
  simp only [Done.key, Request.asked, Request.minCap, Request.cap, ← hc, ← hp,
    ← hm, ← hs, ← hi, ← ha, ← hk]
  exact h

theorem new6_NothingElseChanges {e : Ptr → SolanaM Unit} (only : _root_.Percolator.Vault.Audit.Requests.Cancel.OnlyIf) (effect : _root_.Percolator.Vault.Audit.Requests.Cancel.Effect) (q : Done e) (is : Draft.Narrow 6 3 q) : B_NothingElseChanges q := by
  obtain ⟨d, ok, hc, hp, hm, hs, hi, ha, hk⟩ := is
  have h := Draft.oldCancelNothingElse only effect d ok
  unfold B_NothingElseChanges
  simp only [Done.key, Request.asked, Request.minCap, Request.cap, ← hc, ← hp,
    ← hm, ← hs, ← hi, ← ha, ← hk]
  exact h

end Percolator.Vault.Audit.Queue

namespace Draft

open Percolator.Vault.Audit.Requests
open Percolator.PercolatorVault.V3 (entry)
open LeanSVM LeanSVM.Verify LeanSVM.Verify.ConstructiveChainAuto Percolator Percolator.PercolatorVault

/-- `five` is false as stated: it stands for "asked of calls that start with 5 only", to check that oldRequestWorks
    has the old premises. -/
example (works : Request.Works) (effect : Request.Effect)
    (five : ∀ ix : ByteArray, byteArrayRead ix 0 = 5) : _root_.Percolator.Vault.Audit.Queue.RequestWorks := by
  intro c pid metas sg ix setup key asked shares total len writable size signed vault receipt pfl lv lr lp owner vk
    pending pos le leTotal dead value _ minCap delay queued ready
  exact oldRequestWorks works effect c pid metas sg ix setup len writable size (five ix) signed vault receipt
    pfl lv lr lp owner vk pending pos le leTotal dead value minCap delay queued ready

/-- `five` is false as stated: it stands for "asked of calls that start with 6 only", to check that oldCancelWorks
    has the old premises. -/
example (works : Cancel.Works) (effect : Cancel.Effect)
    (five : ∀ ix : ByteArray, byteArrayRead ix 0 = 6) : _root_.Percolator.Vault.Audit.Queue.CancelWorks := by
  intro c pid metas sg ix setup key len writable size signed vault receipt lv lr owner vk queued
  exact oldCancelWorks works effect c pid metas sg ix setup len writable size (five ix) signed vault receipt
    lv lr owner vk queued

end Draft
