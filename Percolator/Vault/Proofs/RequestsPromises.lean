import Percolator.Vault.Audit.Requests
import LeanSVM.Verify.TransactionHandlerWorks
import Percolator.Vault.Proofs.QueueFresh
import Percolator.Vault.Proofs.QueueWorks

/-!
# Percolator.Vault.Proofs.RequestsPromises

`Percolator.Vault.Audit.Requests`: what a successful request (Op 5) and cancel (Op 6) say.
-/
set_option autoImplicit false

namespace Percolator.Vault.Audit.Requests

open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.VerifiedHandler LeanSVM.Verify.HandlerContract
open LeanSVM.Verify.ConstructiveChainAuto
open Percolator Percolator.PercolatorVault Percolator.PercolatorVault.Queue
open Percolator.Vault Percolator.Core
open Percolator.PercolatorVault.V3 (entry rows)

/-! ## From the program's entry to the handler -/

/-- A successful call whose data starts with the byte of `handler`'s row ran `handler`. -/
theorem ran {op : UInt8} {n : Nat} (d : Attempt entry op n) (handler : Ptr → SolanaM Unit)
    (row : (op, handler) ∈ rows) (ok : d.ok) :
    RanCalling handler d.c d.metas d.sg d.ix d.pid d.committed d.calls := by
  have dispatch : entry ACC_MEM_LO d.start = handler ACC_MEM_LO d.start :=
    Handler.dispatchRows_run d.fits d.opcode.1 (d.opcode.2.symm ▸ row) (by decide)
  obtain ⟨post, run⟩ := ok
  refine ⟨d.start, post, rfl, rfl, rfl, rfl, rfl, rfl, rfl, d.policy, d.unlinked, dispatch ▸ run, ?_, ?_⟩
  · unfold Attempt.committed
    rw [run]
  · unfold Attempt.calls
    rw [run]

/-! ## Reading afterwards -/

/-- An account that the call leaves with lamports is not removed. -/
theorem kept {op : UInt8} {n : Nat} (d : Attempt entry op n) (ok : d.ok) (k : Pubkey)
    (live : (d.committed.acctOrEmpty k).lamports ≠ 0) : d.after.acctOrEmpty k = d.committed.acctOrEmpty k := by
  obtain ⟨post, run⟩ := ok
  have is : d.after = removeEmptied d.c d.committed := by
    unfold Attempt.after
    rw [run]
  rw [is]
  unfold removeEmptied Chain.acctOrEmpty at *
  dsimp only
  cases h : d.committed.accts k with
  | none => simp only
  | some a =>
    simp only [h] at live ⊢
    rw [ite_eq_right fun gone => live gone.1]

/-- A byte that no write overlaps is as before. -/
theorem byte_outside (ws : Contract.Words) (a : ChainAcct) (j : Nat)
    (apart : ∀ w ∈ ws, j < w.1.toNat ∨ w.1.toNat + 8 ≤ j) :
    byteArrayRead (afterWrites a ws) j = byteArrayRead a.data j := by
  induction ws generalizing a with
  | nil => rfl
  | cons w rest ih =>
    obtain ⟨off, v⟩ := w
    rw [Audit.Queue.after_cons, ih _ fun w hw => apart w (List.mem_cons_of_mem _ hw)]
    change byteArrayRead (patch a.data off.toNat (u64ToLeBytes v)) j = _
    have len : (u64ToLeBytes v).length = 8 := rfl
    have out : j < off.toNat ∨ off.toNat + 8 ≤ j := apart (off, v) List.mem_cons_self
    by_cases small : j < a.data.size
    · rw [patch_byte small]
      rcases out with below | above
      · rw [ite_eq_right (by omega)]
        simp [byteArrayRead, small]
      · rw [ite_eq_left (by omega), List.getElem?_eq_none (by omega)]
        simp [byteArrayRead, small]
    · simp [byteArrayRead, patch_size, small]

/-! ## Words that no write overlaps -/

section Outside

variable (ws : Contract.Words) (a : ChainAcct) (p : Nat)

theorem u16_outside (apart : ∀ w ∈ ws, p + 2 ≤ w.1.toNat ∨ w.1.toNat + 8 ≤ p) :
    byteArrayReadU16 (afterWrites a ws) p = byteArrayReadU16 a.data p := by
  have b : ∀ j, j < 2 → byteArrayRead (afterWrites a ws) (p + j) = byteArrayRead a.data (p + j) := fun j h =>
    byte_outside ws a _ fun w hw => by
      have := apart w hw
      omega
  unfold byteArrayReadU16
  rw [show byteArrayRead (afterWrites a ws) p = _ from b 0 (by omega), b 1 (by omega)]
  rfl

theorem u32_outside (apart : ∀ w ∈ ws, p + 4 ≤ w.1.toNat ∨ w.1.toNat + 8 ≤ p) :
    byteArrayReadU32 (afterWrites a ws) p = byteArrayReadU32 a.data p := by
  have b : ∀ j, j < 4 → byteArrayRead (afterWrites a ws) (p + j) = byteArrayRead a.data (p + j) := fun j h =>
    byte_outside ws a _ fun w hw => by
      have := apart w hw
      omega
  unfold byteArrayReadU32
  rw [show byteArrayRead (afterWrites a ws) p = _ from b 0 (by omega), b 1 (by omega), b 2 (by omega),
    b 3 (by omega)]
  rfl

theorem u64_outside (apart : ∀ w ∈ ws, p + 8 ≤ w.1.toNat ∨ w.1.toNat + 8 ≤ p) :
    byteArrayReadU64 (afterWrites a ws) p = byteArrayReadU64 a.data p := by
  unfold byteArrayReadU64
  rw [u32_outside ws a p fun w hw => by have := apart w hw; omega,
    u32_outside ws a (p + 4) fun w hw => by have := apart w hw; omega]

theorem key_outside (apart : ∀ w ∈ ws, p + 32 ≤ w.1.toNat ∨ w.1.toNat + 8 ≤ p) :
    byteArrayReadPubkey (afterWrites a ws) p = byteArrayReadPubkey a.data p := by
  unfold byteArrayReadPubkey
  rw [u64_outside ws a p fun w hw => by have := apart w hw; omega,
    u64_outside ws a (p + 8) fun w hw => by have := apart w hw; omega,
    u64_outside ws a (p + 16) fun w hw => by have := apart w hw; omega,
    u64_outside ws a (p + 24) fun w hw => by have := apart w hw; omega]

end Outside

/-- Goals `read after off = read before off`, for offsets no write overlaps. -/
macro "untouched" : tactic => `(tactic| (
  first
  | refine key_outside _ _ _ ?_
  | refine u64_outside _ _ _ ?_
  | refine u32_outside _ _ _ ?_
  | refine u16_outside _ _ _ ?_
  | refine byte_outside _ _ _ ?_
  intro w hw
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> dsimp only <;> decide))

theorem vault_record (a : ChainAcct) (v : UInt64) :
    Rec.Vault.readBytes (afterWrites a [(PvOff.totalPendingShares, v)]) =
      { Rec.Vault.readBytes a.data with totalPendingShares :=
          (Rec.Vault.readBytes (afterWrites a [(PvOff.totalPendingShares, v)])).totalPendingShares } := by
  unfold Rec.Vault.readBytes
  dsimp only
  rw [Rec.Vault.mk.injEq]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, rfl, ?_⟩ <;> untouched

/-! ## Only if -/

private theorem size_is {op : UInt8} {n : Nat} (d : Attempt entry op n) {i : Nat} (h : i < d.metas.length)
    {size : UInt64} (sized : UInt64.ofNat (d.c.acctOrEmpty (d.metas[i]).key).data.size = size) :
    (d.c.acctOrEmpty (d.metas[i]).key).data.size = size.toNat := by
  have := d.fits.2.1 _ (List.getElem_mem h)
  rw [← sized, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]

private theorem isRecord {ι : Type} {x : Inputs ι} {i : ι} {spec : AccountSpec ι} (sat : spec.Sat x i)
    {a : ChainAcct} (acct : x.acct i = a) {owner : Pubkey} (own : a.owner = owner) (live : a.lamports ≠ 0)
    {size : UInt64} (sized : a.data.size = size.toNat) {off : UInt64} {magic : UInt32}
    (tagged : spec.tag = some (off, magic)) (zero : off.toNat = 0) : IsRecord a owner size magic := by
  have tag := sat.tag off magic tagged
  rw [acct, zero] at tag
  exact ⟨live, own, sized, tag⟩

theorem leg_at (i : Nat) (off : UInt64) :
    (Rec.Portfolio.size + Rec.Leg.size * UInt64.ofNat i + off).toNat = (Audit.Queue.positionAt i off).toNat := by
  have a : Rec.Portfolio.size = PflOff.headerSize := by decide
  have b : Rec.Leg.size = PflOff.legStride := by decide
  rw [a, b]
  rfl

/-- What `freshLeg` established of a position, in the records' words. -/
theorem ready_of_position (d : Request) (core portfolio : Pubkey) (i : Nat)
    (own : d.portfolio.old = d.c.acctOrEmpty portfolio)
    (ready : Audit.Queue.PositionReady d.c core portfolio ((d.metas.drop 5).map (·.key)) i)
    (opened : Open d.portfolio.old.data i) :
    Ready d.portfolio.old.data i d.c.slot core (d.passed id) := by
  have at_ (off : UInt64) (_ : off.toNat < 104) := leg_at i off
  have active : (leg d.portfolio.old.data i).active =
      Audit.Queue.byteAt d.c portfolio (Audit.Queue.positionAt i LegOff.active) := by
    unfold leg Rec.Leg.readBytesAt Audit.Queue.byteAt
    rw [← at_ LegOff.active (by decide), own, show LegOff.active = 0 from rfl, UInt64.add_zero]
  have side : (leg d.portfolio.old.data i).side =
      Audit.Queue.byteAt d.c portfolio (Audit.Queue.positionAt i LegOff.side) := by
    unfold leg Rec.Leg.readBytesAt Audit.Queue.byteAt
    rw [← at_ LegOff.side (by decide), own]
  have market : (leg d.portfolio.old.data i).market =
      Audit.Queue.keyAt d.c portfolio (Audit.Queue.positionAt i LegOff.market) := by
    unfold leg Rec.Leg.readBytesAt Audit.Queue.keyAt
    rw [← at_ LegOff.market (by decide), own]
  obtain ⟨fresh, mark, among, record, lam, index_, oracle, post⟩ :=
    ready (by rw [← active]; exact opened.1) (by rw [← side]; exact opened.2)
  rw [← market] at among record lam index_ oracle post
  obtain ⟨m, inDrop, keyIs⟩ := List.mem_map.mp among
  refine ⟨?_, ?_, d.accountAt m id, List.mem_map_of_mem inDrop, keyIs, ?_, ?_, ?_, ?_⟩
  · refine Eq.trans ?_ fresh
    unfold leg Rec.Leg.readBytesAt Audit.Queue.word
    rw [← at_ LegOff.lastRefreshSlot (by decide), own]
  · refine Eq.trans ?_ mark
    unfold leg Rec.Leg.readBytesAt Audit.Queue.byteAt
    rw [← at_ LegOff.bankruptMark (by decide), own]
  · change IsRecord (d.c.acctOrEmpty m.key) core Rec.Market.size marketMagic
    rw [keyIs]
    exact ⟨lam, record.1, record.2.1, record.2.2⟩
  · change (leg d.portfolio.old.data i).entryK = index (leg d.portfolio.old.data i)
      (Rec.Market.readBytes (d.c.acctOrEmpty m.key).data)
    rw [keyIs]
    have entry_ : (leg d.portfolio.old.data i).entryK =
        Audit.Queue.word d.c portfolio (Audit.Queue.positionAt i LegOff.entryK) := by
      unfold leg Rec.Leg.readBytesAt Audit.Queue.word
      rw [← at_ LegOff.entryK (by decide), own]
    rw [entry_, index_]
    unfold index
    rw [side]
    change Audit.Queue.word d.c _ (if Audit.Queue.byteAt d.c portfolio (Audit.Queue.positionAt i LegOff.side) =
      SIDE_LONG then MktOff.kLong else MktOff.kShort) = _
    split
    next long => rw [ite_eq_left (show _ = sideLong from long)]; rfl
    next short => rw [ite_eq_right (show ¬ _ = sideLong from short)]; rfl
  · change byteArrayReadU64 (d.c.acctOrEmpty m.key).data 88 = d.c.slot → (leg d.portfolio.old.data i).postOracle = 1
    rw [keyIs]
    intro now
    have post_ : (leg d.portfolio.old.data i).postOracle =
        Audit.Queue.byteAt d.c portfolio (Audit.Queue.positionAt i LegOff.postOracle) := by
      unfold leg Rec.Leg.readBytesAt Audit.Queue.byteAt
      rw [← at_ LegOff.postOracle (by decide), own]
    exact post_.trans (post.resolve_left fun no => no now)
  · change byteArrayRead (d.c.acctOrEmpty m.key).data 4 = Audit.Requests.active →
      byteArrayReadU64 (d.c.acctOrEmpty m.key).data 88 = d.c.slot
    rw [keyIs]
    exact oracle

theorem request_onlyIf : Request.OnlyIf := by
  intro d ok
  have run := ran d requestEntry (by simp [rows]) ok
  obtain ⟨-, count, facts⟩ := request_ran d.fits run
  obtain ⟨saw, sat, signed, vault, owner, core, portfolio, size3, size0, size1, positive, atMost, inTotal, dead,
    pending, fresh, valueFits, capFits, minimum, unlockFits, queuedFits, -, -⟩ := facts
  have len : 5 ≤ d.metas.length := d.enough
  have long : 17 ≤ d.ix.size := by
    rw [requestEntry_eq] at run
    obtain ⟨_, _, same, stack, now, _, none, _, _, _, _, entry_, _, _⟩ := run
    obtain ⟨_, _, _, _, _, _, long, _⟩ :=
      Handler.ran_from request (request_safe _) (request_bounded _) d.fits same stack now none entry_
    exact long
  have writable0 := (sat (0, vaultSpec) (by simp [request])).writable rfl
  have writable1 := (sat (1, receiptSpec) (by simp [request])).writable rfl
  have live0 := (sat (0, vaultSpec) (by simp [request])).lamports rfl
  have live1 := (sat (1, receiptSpec) (by simp [request])).lamports rfl
  have own0 := (sat (0, vaultSpec) (by simp [request])).owner
  have own1 := (sat (1, receiptSpec) (by simp [request])).owner
  let spec : AccountSpec (Fin 5) :=
    { owner := .account 4, minSize := PflOff.size, tag := some (PflOff.magic, MAGIC_PORTFOLIO),
      errTag := PErr.invalidMagic }
  have pflSat := sat (3, spec) (by simp [request, spec])
  have value : d.value = (byteArrayReadU64 d.portfolio.old.data PflOff.capital.toNat +
      byteArrayReadU64 d.portfolio.old.data PflOff.totalLockedMm.toNat).toNat := by
    rw [UInt64.toNat_add]
    exact (Nat.mod_eq_of_lt valueFits).symm
  have leTotal : d.receipt.before.shares ≤ d.vault.before.totalShares := inTotal
  refine ⟨long, signed, ?_, ?_, isRecord (sat (0, vaultSpec) (by simp [request])) rfl own0 live0 (size_is d (i := 0) (by omega) size0) rfl rfl,
    isRecord (sat (1, receiptSpec) (by simp [request])) rfl own1 live1 (size_is d (i := 1) (by omega) size1) rfl rfl,
    isRecord pflSat rfl pflSat.owner (pflSat.lamports rfl) (size_is d (i := 3) (by omega) size3) rfl rfl, vault, owner,
    core.symm,
    portfolio.symm, positive, atMost, ?_, pending, ?_, ?_, leTotal, ?_, ?_, ?_⟩
  · exact (saw.writable 0).symm.trans writable0
  · exact (saw.writable 1).symm.trans writable1
  · have a := UInt64.le_iff_toNat_le.mp dead
    have b := UInt64.le_iff_toNat_le.mp (UInt64.le_trans atMost inTotal)
    rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_trans atMost inTotal)] at a
    exact a
  · change d.minCap.toNat ≤ d.asked.toNat * d.value / d.vault.before.totalShares.toNat
    rw [value]
    exact minimum
  · intro i below opened
    refine ready_of_position d _ d.portfolio.key i rfl ?_ opened
    have at3 : (Query.trailingInputs d.c d.metas d.sg d.ix d.pid (prefixIndex 5 count) 5).acct 3 =
        d.c.acctOrEmpty d.portfolio.key := rfl
    refine Audit.Queue.ready_of_passes d.fits below (fresh ⟨i, below⟩) at3 fun e s _ => ?_
    exact ⟨s.owner, s.tag _ _ rfl, s.lamports rfl⟩
  · exact queuedFits
  · rw [value]
    exact UInt64.toNat_lt _
  · exact unlockFits

theorem cancel_onlyIf : Cancel.OnlyIf := by
  intro d ok
  have run := ran d cancelEntry (by simp [rows]) ok
  obtain ⟨-, three, count, facts⟩ := cancel_ran d.fits run
  obtain ⟨saw, sat, signed, size0, size1, vault, owner, enough, -, -⟩ := facts
  have len : 3 ≤ d.metas.length := d.enough
  have v := sat (0, vaultSpec) (by simp [cancel])
  have r := sat (1, receiptSpec) (by simp [cancel])
  refine ⟨three, ?_, (saw.writable 0).symm.trans (v.writable rfl), (saw.writable 1).symm.trans (r.writable rfl),
    isRecord v rfl v.owner (v.lamports rfl) (size_is d (i := 0) (by omega) size0) rfl rfl,
    isRecord r rfl r.owner (r.lamports rfl) (size_is d (i := 1) (by omega) size1) rfl rfl, vault, owner, enough⟩
  have := saw.signer 2
  rw [signed] at this
  exact (of_decide_eq_true this.symm :)

/-! ## What changes -/

/-- An account the handler wrote, at the end of the transaction: its data is the old data with the words written, and
    nothing else of it changed. -/
private theorem written_account {op : UInt8} {n : Nat} {R : Type} (d : Attempt entry op n) (ok : d.ok)
    (m : TxAccMeta) (read : ByteArray → R) {writes : List (Pubkey × Contract.Words)} {pid : Pubkey}
    (wrote : Wrote d.c d.committed pid writes) (words : Contract.Words) (listed : (m.key, words) ∈ writes)
    (live : (d.c.acctOrEmpty m.key).lamports ≠ 0) :
    (d.accountAt m read).new = { (d.accountAt m read).old with
      data := afterWrites (d.accountAt m read).old words } ∧ (d.accountAt m read).OnlyDataChanges := by
  have found : d.c.accts m.key = some (d.c.acctOrEmpty m.key) := by
    unfold Chain.acctOrEmpty at live ⊢
    cases h : d.c.accts m.key with
    | none => rw [h] at live; exact absurd rfl live
    | some r => rfl
  have now : d.committed.acctOrEmpty m.key =
      { d.c.acctOrEmpty m.key with data := afterWrites (d.c.acctOrEmpty m.key) words } := by
    have := wrote.written _ listed _ found
    unfold Chain.acctOrEmpty
    rw [this]
    rfl
  have new : d.after.acctOrEmpty m.key =
      { d.c.acctOrEmpty m.key with data := afterWrites (d.c.acctOrEmpty m.key) words } := by
    rw [kept d ok m.key (by rw [now]; exact live), now]
  refine ⟨new, live, ?_, ?_⟩
  · change d.after.acctOrEmpty m.key = { d.c.acctOrEmpty m.key with data := (d.after.acctOrEmpty m.key).data }
    rw [new]
  · change (d.after.acctOrEmpty m.key).data.size = (d.c.acctOrEmpty m.key).data.size
    rw [new]
    exact Audit.Queue.after_size words _

private theorem only_two {op : UInt8} {n : Nat} (d : Attempt entry op n) {pid : Pubkey}
    {first second : Pubkey} {a b : Contract.Words}
    (wrote : Wrote d.c d.committed pid [(first, a), (second, b)]) : d.OnlyChanges [first, second] :=
  fun k out => wrote.others k out

/-- A written word, read at its offset. -/
private theorem written (ws before rest : Contract.Words) (a : ChainAcct) (p : Nat) (off v : UInt64)
    (split : ws = before ++ (off, v) :: rest) (at_ : p = off.toNat) (fit : off.toNat + 8 ≤ a.data.size)
    (apart : ∀ w ∈ rest, off.toNat + 8 ≤ w.1.toNat ∨ w.1.toNat + 8 ≤ off.toNat) :
    byteArrayReadU64 (afterWrites a ws) p = v := by
  rw [split, at_]
  exact Audit.Queue.read_written before rest off v a fit apart

private theorem receipt_rest (a : ChainAcct) (ws : Contract.Words)
    (only : ∀ w ∈ ws, w.1.toNat = 88 ∨ w.1.toNat = 96 ∨ w.1.toNat = 104 ∨ w.1.toNat = 112 ∨ w.1.toNat = 120 ∨
      w.1.toNat = 136 ∨ w.1.toNat = 144) :
    let r := Rec.Receipt.readBytes (afterWrites a ws)
    let r' := Rec.Receipt.readBytes a.data
    r.magic = r'.magic ∧ r.reserved = r'.reserved ∧ r.vault = r'.vault ∧ r.owner = r'.owner ∧ r.shares = r'.shares ∧
      r.lastDepositSlot = r'.lastDepositSlot ∧ r.minShares = r'.minShares := by
  intro r r'
  have apart (p n : Nat) (free : p + n ≤ 88 ∨ 152 ≤ p ∨ (128 ≤ p ∧ p + n ≤ 136)) :
      ∀ w ∈ ws, p + n ≤ w.1.toNat ∨ w.1.toNat + 8 ≤ p := fun w hw => by
    have := only w hw
    omega
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact u32_outside ws a 0 (apart 0 4 (by omega))
  · exact u32_outside ws a 4 (apart 4 4 (by omega))
  · exact key_outside ws a 8 (apart 8 32 (by omega))
  · exact key_outside ws a 40 (apart 40 32 (by omega))
  · exact u64_outside ws a 72 (apart 72 8 (by omega))
  · exact u64_outside ws a 80 (apart 80 8 (by omega))
  · exact u64_outside ws a 128 (apart 128 8 (by omega))

private theorem start_rest (a : ChainAcct) (ws : Contract.Words)
    (apart : ∀ w ∈ ws, 112 ≤ w.1.toNat ∨ w.1.toNat + 8 ≤ 104) :
    (Rec.Receipt.readBytes (afterWrites a ws)).startSlot = (Rec.Receipt.readBytes a.data).startSlot :=
  u64_outside ws a 104 apart

theorem request_effect : Request.Effect := by
  intro d ok
  have allowed := request_onlyIf d ok
  obtain ⟨-, -, -, -, ⟨live0, -, vsize, -⟩, ⟨live1, -, rsize, -⟩, -⟩ := allowed
  have run := ran d requestEntry (by simp [rows]) ok
  obtain ⟨quiet, count, facts⟩ := request_ran d.fits run
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, valueFits, capFits, -, unlockFits, queuedFits, -, wrote⟩ :=
    facts
  have len : 5 ≤ d.metas.length := d.enough
  have v := written_account d ok (d.metas[0]'(by omega)) Rec.Vault.readBytes wrote _ List.mem_cons_self live0
  have r := written_account d ok (d.metas[1]'(by omega)) Rec.Receipt.readBytes wrote _
    (List.mem_cons_of_mem _ List.mem_cons_self) live1
  have vfit : d.vault.old.data.size = 320 := vsize
  have rfit : d.receipt.old.data.size = 152 := rsize
  have vafter : d.vault.after = Rec.Vault.readBytes (afterWrites d.vault.old
      [(PvOff.totalPendingShares,
        byteArrayReadU64 d.vault.old.data PvOff.totalPendingShares.toNat + d.asked)]) := by
    change Rec.Vault.readBytes d.vault.new.data = _
    rw [show d.vault.new = _ from v.1]
    rfl
  have queued : d.vault.after.totalPendingShares =
      d.vault.before.totalPendingShares + d.asked := by
    rw [vafter]
    exact written _ [] [] _ _ PvOff.totalPendingShares _ rfl rfl
      (by rw [vfit]; decide) (by simp)
  have queuedNat : d.vault.after.totalPendingShares.toNat =
      d.vault.before.totalPendingShares.toNat + d.asked.toNat := by
    rw [queued, UInt64.toNat_add]
    exact Nat.mod_eq_of_lt queuedFits
  have vrecord : d.vault.after =
      { d.vault.before with totalPendingShares := d.vault.after.totalPendingShares } := by
    rw [vafter]
    exact vault_record _ _
  let value := byteArrayReadU64 d.portfolio.old.data PflOff.capital.toNat +
    byteArrayReadU64 d.portfolio.old.data PflOff.totalLockedMm.toNat
  have valueIs : d.value = value.toNat := by
    rw [UInt64.toNat_add]
    exact (Nat.mod_eq_of_lt valueFits).symm
  let delay := byteArrayReadU64 d.vault.old.data PvOff.withdrawDelaySlots.toNat
  let cap := d.asked.toNat * value.toNat / (byteArrayReadU64 d.vault.old.data PvOff.totalShares.toNat).toNat
  let cum := accrued (byteArrayReadU64 d.receipt.old.data PvRecOff.cumShareSlots.toNat)
    (byteArrayReadU64 d.receipt.old.data PvRecOff.shares.toNat) 0 d.c.slot
    (byteArrayReadU64 d.receipt.old.data PvRecOff.lastAccrualSlot.toNat)
  let words : Contract.Words := [(PvRecOff.cumShareSlots, cum), (PvRecOff.lastAccrualSlot, d.c.slot),
    (PvRecOff.pendingWithdrawShares, d.asked), (PvRecOff.withdrawRequestSlot, d.c.slot),
    (PvRecOff.withdrawUnlockSlot, d.c.slot + delay), (PvRecOff.exitCapPayout, UInt64.ofNat cap)]
  have rafter : d.receipt.after = Rec.Receipt.readBytes (afterWrites d.receipt.old words) := by
    change Rec.Receipt.readBytes d.receipt.new.data = _
    rw [show d.receipt.new = _ from r.1]
    rfl
  have word (before rest : Contract.Words) (p : Nat) (off val : UInt64) (split : words = before ++ (off, val) :: rest)
      (at_ : p = off.toNat) (fit : off.toNat + 8 ≤ 152)
      (apart : ∀ w ∈ rest, off.toNat + 8 ≤ w.1.toNat ∨ w.1.toNat + 8 ≤ off.toNat) :
      byteArrayReadU64 (afterWrites d.receipt.old words) p = val :=
    written _ _ _ _ _ _ _ split at_ (by rw [rfit]; exact fit) apart
  have pendingIs : d.receipt.after.pendingWithdrawShares = d.asked := by
    rw [rafter]
    exact word (words.take 2) (words.drop 3) _ PvRecOff.pendingWithdrawShares _ rfl rfl (by decide)
      (by simp only [words, List.drop, List.mem_cons, List.not_mem_nil, or_false]; rintro w (rfl | rfl | rfl) <;>
            dsimp only <;> decide)
  have capIs : d.receipt.after.exitCapPayout = UInt64.ofNat cap := by
    rw [rafter]
    exact word (words.take 5) [] _ PvRecOff.exitCapPayout _ rfl rfl (by decide) (by simp)
  have requestIs : d.receipt.after.withdrawRequestSlot = d.c.slot := by
    rw [rafter]
    exact word (words.take 3) (words.drop 4) _ PvRecOff.withdrawRequestSlot _ rfl rfl (by decide)
      (by simp only [words, List.drop, List.mem_cons, List.not_mem_nil, or_false]; rintro w (rfl | rfl) <;>
            dsimp only <;> decide)
  have unlockIs : d.receipt.after.withdrawUnlockSlot = d.c.slot + delay := by
    rw [rafter]
    exact word (words.take 4) (words.drop 5) _ PvRecOff.withdrawUnlockSlot _ rfl rfl (by decide)
      (by simp only [words, List.drop, List.mem_cons, List.not_mem_nil, or_false]; rintro w rfl
          dsimp only; decide)
  have cumIs : d.receipt.after.cumShareSlots = cum := by
    rw [rafter]
    exact word [] (words.drop 1) _ PvRecOff.cumShareSlots _ rfl rfl (by decide)
      (by simp only [words, List.drop, List.mem_cons, List.not_mem_nil, or_false]
          rintro w (rfl | rfl | rfl | rfl | rfl) <;> dsimp only <;> decide)
  have lastIs : d.receipt.after.lastAccrualSlot = d.c.slot := by
    rw [rafter]
    exact word (words.take 1) (words.drop 2) _ PvRecOff.lastAccrualSlot _ rfl rfl (by decide)
      (by simp only [words, List.drop, List.mem_cons, List.not_mem_nil, or_false]
          rintro w (rfl | rfl | rfl | rfl) <;> dsimp only <;> decide)
  have rest : d.receipt.after.magic = d.receipt.before.magic ∧
      d.receipt.after.reserved = d.receipt.before.reserved ∧ d.receipt.after.vault = d.receipt.before.vault ∧
      d.receipt.after.owner = d.receipt.before.owner ∧ d.receipt.after.shares = d.receipt.before.shares ∧
      d.receipt.after.lastDepositSlot = d.receipt.before.lastDepositSlot ∧
      d.receipt.after.startSlot = d.receipt.before.startSlot ∧
      d.receipt.after.minShares = d.receipt.before.minShares := by
    rw [rafter]
    have only : ∀ w ∈ words, w.1.toNat = 136 ∨ w.1.toNat = 144 ∨ w.1.toNat = 88 ∨ w.1.toNat = 112 ∨
        w.1.toNat = 96 ∨ w.1.toNat = 120 := by
      intro w hw
      simp only [words, List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl | rfl | rfl | rfl | rfl <;> dsimp only <;> decide
    obtain ⟨a1, a2, a3, a4, a5, a6, a7⟩ := receipt_rest d.receipt.old words fun w hw => by
      have := only w hw
      omega
    exact ⟨a1, a2, a3, a4, a5, a6, start_rest d.receipt.old words fun w hw => by
      have := only w hw
      omega, a7⟩
  refine ⟨pendingIs, ?_, requestIs, ?_, ?_, lastIs, rest.1, rest.2.1, rest.2.2.1, rest.2.2.2.1, rest.2.2.2.2.1,
    rest.2.2.2.2.2.1, rest.2.2.2.2.2.2.1, rest.2.2.2.2.2.2.2, queuedNat, vrecord, r.2, v.2, quiet,
    only_two d wrote⟩
  · rw [capIs, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (show cap < 2 ^ 64 from capFits), Request.cap, valueIs]
    rfl
  · rw [unlockIs, UInt64.toNat_add]
    exact Nat.mod_eq_of_lt unlockFits
  · rw [cumIs, Audit.Queue.accrued_toNat]
    rfl

theorem cancel_effect : Cancel.Effect := by
  intro d ok
  have allowed := cancel_onlyIf d ok
  obtain ⟨-, -, -, -, ⟨live0, -, vsize, -⟩, ⟨live1, -, rsize, -⟩, -, -, enough⟩ := allowed
  have run := ran d cancelEntry (by simp [rows]) ok
  obtain ⟨quiet, -, count, facts⟩ := cancel_ran d.fits run
  obtain ⟨-, -, -, -, -, -, -, -, -, wrote⟩ := facts
  have len : 3 ≤ d.metas.length := d.enough
  have v := written_account d ok (d.metas[0]'(by omega)) Rec.Vault.readBytes wrote _ List.mem_cons_self live0
  have r := written_account d ok (d.metas[1]'(by omega)) Rec.Receipt.readBytes wrote _
    (List.mem_cons_of_mem _ List.mem_cons_self) live1
  have vfit : d.vault.old.data.size = 320 := vsize
  have rfit : d.receipt.old.data.size = 152 := rsize
  let pending := byteArrayReadU64 d.receipt.old.data PvRecOff.pendingWithdrawShares.toNat
  let total := byteArrayReadU64 d.vault.old.data PvOff.totalPendingShares.toNat
  have vafter : d.vault.after =
      Rec.Vault.readBytes (afterWrites d.vault.old [(PvOff.totalPendingShares, total - pending)]) := by
    change Rec.Vault.readBytes d.vault.new.data = _
    rw [show d.vault.new = _ from v.1]
    rfl
  have queued : d.vault.after.totalPendingShares = total - pending := by
    rw [vafter]
    exact written _ [] [] _ _ PvOff.totalPendingShares _ rfl rfl (by rw [vfit]; decide) (by simp)
  have queuedNat : d.vault.after.totalPendingShares.toNat =
      d.vault.before.totalPendingShares.toNat - d.receipt.before.pendingWithdrawShares.toNat := by
    rw [queued]
    exact UInt64.toNat_sub_of_le _ _ enough
  have vrecord : d.vault.after =
      { d.vault.before with totalPendingShares := d.vault.after.totalPendingShares } := by
    rw [vafter]
    exact vault_record _ _
  let cum := accrued (byteArrayReadU64 d.receipt.old.data PvRecOff.cumShareSlots.toNat)
    (byteArrayReadU64 d.receipt.old.data PvRecOff.shares.toNat) pending d.c.slot
    (byteArrayReadU64 d.receipt.old.data PvRecOff.lastAccrualSlot.toNat)
  let words : Contract.Words := [(PvRecOff.cumShareSlots, cum), (PvRecOff.lastAccrualSlot, d.c.slot),
    (PvRecOff.pendingWithdrawShares, 0), (PvRecOff.withdrawRequestSlot, 0), (PvRecOff.withdrawUnlockSlot, 0),
    (PvRecOff.exitCapPayout, 0), (PvRecOff.startSlot, d.c.slot)]
  have rafter : d.receipt.after = Rec.Receipt.readBytes (afterWrites d.receipt.old words) := by
    change Rec.Receipt.readBytes d.receipt.new.data = _
    rw [show d.receipt.new = _ from r.1]
    rfl
  have word (before rest : Contract.Words) (p : Nat) (off val : UInt64) (split : words = before ++ (off, val) :: rest)
      (at_ : p = off.toNat) (fit : off.toNat + 8 ≤ 152)
      (apart : ∀ w ∈ rest, off.toNat + 8 ≤ w.1.toNat ∨ w.1.toNat + 8 ≤ off.toNat) :
      byteArrayReadU64 (afterWrites d.receipt.old words) p = val :=
    written _ _ _ _ _ _ _ split at_ (by rw [rfit]; exact fit) apart
  have later (rest : Contract.Words) (off : UInt64)
      (free : (rest.all fun w => off.toNat + 8 ≤ w.1.toNat || w.1.toNat + 8 ≤ off.toNat) = true) :
      ∀ w ∈ rest, off.toNat + 8 ≤ w.1.toNat ∨ w.1.toNat + 8 ≤ off.toNat := fun w hw => by
    simpa using List.all_eq_true.mp free w hw
  have pendingIs : d.receipt.after.pendingWithdrawShares = 0 := by
    rw [rafter]
    exact word (words.take 2) (words.drop 3) _ PvRecOff.pendingWithdrawShares _ rfl rfl (by decide) (later (words.drop 3) PvRecOff.pendingWithdrawShares
      (by simp only [words, List.drop_succ_cons, List.drop_zero, List.all_cons, List.all_nil]; rfl))
  have capIs : d.receipt.after.exitCapPayout = 0 := by
    rw [rafter]
    exact word (words.take 5) (words.drop 6) _ PvRecOff.exitCapPayout _ rfl rfl (by decide) (later (words.drop 6) PvRecOff.exitCapPayout
      (by simp only [words, List.drop_succ_cons, List.drop_zero, List.all_cons, List.all_nil]; rfl))
  have requestIs : d.receipt.after.withdrawRequestSlot = 0 := by
    rw [rafter]
    exact word (words.take 3) (words.drop 4) _ PvRecOff.withdrawRequestSlot _ rfl rfl (by decide) (later (words.drop 4) PvRecOff.withdrawRequestSlot
      (by simp only [words, List.drop_succ_cons, List.drop_zero, List.all_cons, List.all_nil]; rfl))
  have unlockIs : d.receipt.after.withdrawUnlockSlot = 0 := by
    rw [rafter]
    exact word (words.take 4) (words.drop 5) _ PvRecOff.withdrawUnlockSlot _ rfl rfl (by decide) (later (words.drop 5) PvRecOff.withdrawUnlockSlot
      (by simp only [words, List.drop_succ_cons, List.drop_zero, List.all_cons, List.all_nil]; rfl))
  have startIs : d.receipt.after.startSlot = d.c.slot := by
    rw [rafter]
    exact word (words.take 6) (words.drop 7) _ PvRecOff.startSlot _ rfl rfl (by decide) (later (words.drop 7) PvRecOff.startSlot
      (by simp only [words, List.drop_succ_cons, List.drop_zero, List.all_nil]))
  have lastIs : d.receipt.after.lastAccrualSlot = d.c.slot := by
    rw [rafter]
    exact word (words.take 1) (words.drop 2) _ PvRecOff.lastAccrualSlot _ rfl rfl (by decide) (later (words.drop 2) PvRecOff.lastAccrualSlot
      (by simp only [words, List.drop_succ_cons, List.drop_zero, List.all_cons, List.all_nil]; rfl))
  have cumIs : d.receipt.after.cumShareSlots = cum := by
    rw [rafter]
    exact word (words.take 0) (words.drop 1) _ PvRecOff.cumShareSlots _ rfl rfl (by decide) (later (words.drop 1) PvRecOff.cumShareSlots
      (by simp only [words, List.drop_succ_cons, List.drop_zero, List.all_cons, List.all_nil]; rfl))
  have only : ∀ w ∈ words, w.1.toNat = 88 ∨ w.1.toNat = 96 ∨ w.1.toNat = 104 ∨ w.1.toNat = 112 ∨
      w.1.toNat = 120 ∨ w.1.toNat = 136 ∨ w.1.toNat = 144 := by
    intro w hw
    simp only [words, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> dsimp only <;> decide
  have rest : d.receipt.after.magic = d.receipt.before.magic ∧
      d.receipt.after.reserved = d.receipt.before.reserved ∧ d.receipt.after.vault = d.receipt.before.vault ∧
      d.receipt.after.owner = d.receipt.before.owner ∧ d.receipt.after.shares = d.receipt.before.shares ∧
      d.receipt.after.lastDepositSlot = d.receipt.before.lastDepositSlot ∧
      d.receipt.after.minShares = d.receipt.before.minShares := by
    rw [rafter]
    exact receipt_rest d.receipt.old words only
  obtain ⟨a1, a2, a3, a4, a5, a6, a7⟩ := rest
  refine ⟨pendingIs, capIs, requestIs, unlockIs, startIs, lastIs, ?_, a1, a2, a3, a4, a5, a6, a7, queuedNat, vrecord,
    r.2, v.2, quiet, only_two d wrote⟩
  rw [cumIs, Audit.Queue.accrued_toNat]
  rfl

/-! ## They work -/

/-- The position of an allowed request, in the handler's words. -/
theorem position_of_ready (d : Request) (core portfolio : Pubkey) (i : Nat)
    (own : d.portfolio.old = d.c.acctOrEmpty portfolio)
    (ready : Open d.portfolio.old.data i → Ready d.portfolio.old.data i d.c.slot core (d.passed id)) :
    Audit.Queue.PositionReady d.c core portfolio ((d.metas.drop 5).map (·.key)) i := by
  have at_ (off : UInt64) := leg_at i off
  have active : (leg d.portfolio.old.data i).active =
      Audit.Queue.byteAt d.c portfolio (Audit.Queue.positionAt i LegOff.active) := by
    unfold leg Rec.Leg.readBytesAt Audit.Queue.byteAt
    rw [← at_ LegOff.active, own, show LegOff.active = 0 from rfl, UInt64.add_zero]
  have side : (leg d.portfolio.old.data i).side =
      Audit.Queue.byteAt d.c portfolio (Audit.Queue.positionAt i LegOff.side) := by
    unfold leg Rec.Leg.readBytesAt Audit.Queue.byteAt
    rw [← at_ LegOff.side, own]
  have market : (leg d.portfolio.old.data i).market =
      Audit.Queue.keyAt d.c portfolio (Audit.Queue.positionAt i LegOff.market) := by
    unfold leg Rec.Leg.readBytesAt Audit.Queue.keyAt
    rw [← at_ LegOff.market, own]
  have refreshed : (leg d.portfolio.old.data i).lastRefreshSlot =
      Audit.Queue.word d.c portfolio (Audit.Queue.positionAt i LegOff.lastRefreshSlot) := by
    unfold leg Rec.Leg.readBytesAt Audit.Queue.word
    rw [← at_ LegOff.lastRefreshSlot, own]
  have marked : (leg d.portfolio.old.data i).bankruptMark =
      Audit.Queue.byteAt d.c portfolio (Audit.Queue.positionAt i LegOff.bankruptMark) := by
    unfold leg Rec.Leg.readBytesAt Audit.Queue.byteAt
    rw [← at_ LegOff.bankruptMark, own]
  have booked : (leg d.portfolio.old.data i).entryK =
      Audit.Queue.word d.c portfolio (Audit.Queue.positionAt i LegOff.entryK) := by
    unfold leg Rec.Leg.readBytesAt Audit.Queue.word
    rw [← at_ LegOff.entryK, own]
  have posted : (leg d.portfolio.old.data i).postOracle =
      Audit.Queue.byteAt d.c portfolio (Audit.Queue.positionAt i LegOff.postOracle) := by
    unfold leg Rec.Leg.readBytesAt Audit.Queue.byteAt
    rw [← at_ LegOff.postOracle, own]
  unfold Audit.Queue.PositionReady
  dsimp only
  intro live open_
  have opened : Open d.portfolio.old.data i :=
    ⟨fun h => live (active ▸ h), fun h => open_ (side ▸ h)⟩
  obtain ⟨fresh, mark, a, among, keyIs, record, index_, post, current⟩ := ready opened
  obtain ⟨m, inDrop, rfl⟩ := List.mem_map.mp among
  have mIs : m.key = (leg d.portfolio.old.data i).market := keyIs
  change IsRecord (d.c.acctOrEmpty m.key) core Rec.Market.size marketMagic at record
  change (leg d.portfolio.old.data i).entryK = index (leg d.portfolio.old.data i)
    (Rec.Market.readBytes (d.c.acctOrEmpty m.key).data) at index_
  change byteArrayReadU64 (d.c.acctOrEmpty m.key).data 88 = d.c.slot →
    (leg d.portfolio.old.data i).postOracle = 1 at post
  change byteArrayRead (d.c.acctOrEmpty m.key).data 4 = Audit.Requests.active →
    byteArrayReadU64 (d.c.acctOrEmpty m.key).data 88 = d.c.slot at current
  rw [mIs, market] at record index_ post current
  obtain ⟨lam, own_, size, tag⟩ := record
  refine ⟨refreshed.symm.trans fresh, marked.symm.trans mark, ?_, ⟨own_, size, tag⟩, lam, ?_, current, ?_⟩
  · exact List.mem_map.mpr ⟨m, inDrop, mIs.trans market⟩
  · refine booked.symm.trans (index_.trans ?_)
    unfold index
    rw [side]
    change _ = Audit.Queue.word d.c _ (if Audit.Queue.byteAt d.c portfolio (Audit.Queue.positionAt i LegOff.side) =
      SIDE_LONG then MktOff.kLong else MktOff.kShort)
    split
    next long => rw [ite_eq_left (show _ = SIDE_LONG from long)]; rfl
    next short => rw [ite_eq_right (show ¬ _ = SIDE_LONG from short)]; rfl
  · by_cases now : byteArrayReadU64 (d.c.acctOrEmpty
        (Audit.Queue.keyAt d.c portfolio (Audit.Queue.positionAt i LegOff.market))).data 88 = d.c.slot
    · exact .inr (posted.symm.trans (post now))
    · exact .inl now

private theorem writable_two {op : UInt8} {n : Nat} (d : Attempt entry op n) (distinct : d.Distinct)
    (len : 2 ≤ d.metas.length) (first : metaIsWritable d.metas (d.metas[0]'(by omega)).key = true)
    (second : metaIsWritable d.metas (d.metas[1]'(by omega)).key = true) :
    ∀ m ∈ d.metas.take 2, m.isWritable = true := by
  intro m member
  obtain ⟨i, hi, rfl⟩ := List.mem_take_iff_getElem.mp member
  have small : i < d.metas.length := Nat.lt_of_lt_of_le hi (Nat.min_le_right _ _)
  have own : metaIsWritable d.metas (d.metas[i]).key = true := by
    have : i = 0 ∨ i = 1 := by omega
    rcases this with rfl | rfl
    · exact first
    · exact second
  obtain ⟨other, inList, both⟩ := List.any_eq_true.mp own
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp inList
  simp only [Bool.and_eq_true, beq_iff_eq] at both
  have same : j = i := by
    refine (List.Nodup.getElem_inj distinct (i := j) (j := i) (hi := by simpa using hj) (hj := by simpa using small)).mp ?_
    simpa using both.1
  subst same
  exact both.2

private theorem key_at (ms : List TxAccMeta) (i : Nat) (h : i < ms.length) :
    (ms.getD i ⟨default, false⟩).key = (ms[i]).key := by
  simp [List.getD_eq_getElem?_getD, h]

/-- The handler's success from the start state is the program's. -/
private theorem ok_of {op : UInt8} {n : Nat} (d : Attempt entry op n) (handler : Ptr → SolanaM Unit)
    (row : (op, handler) ∈ rows) (run : ∃ post, handler ACC_MEM_LO d.start = .ok () post) : d.ok := by
  have dispatch : entry ACC_MEM_LO d.start = handler ACC_MEM_LO d.start :=
    Handler.dispatchRows_run d.fits d.opcode.1 (d.opcode.2.symm ▸ row) (by decide)
  obtain ⟨post, run⟩ := run
  exact ⟨post, dispatch.trans run⟩

theorem cancel_works : Cancel.Works := by
  intro d distinct allowed
  obtain ⟨three, signed, w0, w1, ⟨live0, own0, size0, tag0⟩, ⟨live1, own1, size1, tag1⟩, vault, owner, enough⟩ :=
    allowed
  have h0 := key_at d.metas 0 (by omega)
  have h1 := key_at d.metas 1 (by omega)
  have h2 := key_at d.metas 2 (by omega)
  refine ok_of d cancelEntry (by simp [rows]) ?_
  have writable := writable_two d distinct (by omega) w0 w1
  have accepts := Audit.Queue.cancel_accepts d.c d.pid d.metas d.sg d.ix distinct (by omega) writable
  dsimp only at accepts
  rw [h0, h1, h2] at accepts
  obtain ⟨v, new, sat, apart, read, computed⟩ :=
    accepts signed ⟨own0, size0, tag0⟩ ⟨own1, size1, tag1⟩ live0 live1 owner vault enough
  obtain ⟨post, run⟩ := Audit.Queue.works_start cancel d.c d.metas d.sg d.ix d.pid (cancel_safe _) (cancel_bounded _)
    (dupErr := PErr.aliasedAccounts) (cpi := d.cpi) (linked := d.linked) (returns := d.returns) d.policy d.unlinked
    d.fits (by omega) (Audit.Queue.keys_take distinct 3) (show 1 ≤ d.ix.size from d.opcode.1) sat apart read computed
    (fun _ => rfl)
  refine ⟨post, ?_⟩
  change cancelEntry ACC_MEM_LO (Handler.start d.c d.metas d.sg d.ix d.pid d.cpi d.linked d.returns) = _
  rw [cancelEntry_eq, CheckedDispatch.exactly_run d.fits (by rfl)]
  simp only [three, Nat.lt_irrefl, ↓reduceIte]
  exact run

theorem request_works : Request.Works := by
  intro d distinct allowed
  obtain ⟨long, signed, w0, w1, ⟨live0, own0, size0, tag0⟩, ⟨live1, own1, size1, tag1⟩,
    ⟨live3, own3, size3, tag3⟩, vault, owner, core, folio, positive, atMost, dead, pending, minimum, ready, inTotal,
    queuedFits, valueFits, unlockFits⟩ := allowed
  have len : 5 ≤ d.metas.length := d.enough
  have h0 := key_at d.metas 0 (by omega)
  have h1 := key_at d.metas 1 (by omega)
  have h2 := key_at d.metas 2 (by omega)
  have h3 := key_at d.metas 3 (by omega)
  have h4 := key_at d.metas 4 (by omega)
  refine ok_of d requestEntry (by simp [rows]) ?_
  have writable := writable_two d distinct (by omega) w0 w1
  have accepts := Audit.Queue.request_accepts d.c d.pid d.metas d.sg d.ix distinct len writable
  dsimp only at accepts
  rw [h0, h1, h2, h3, h4] at accepts
  have isPortfolio : Audit.Queue.IsVaultPortfolio d.c d.vault.key d.core.key d.portfolio.key :=
    ⟨core.symm, folio.symm, own3, size3, tag3⟩
  have deadNat : DEAD_PV_SHARES.toNat ≤ d.vault.before.totalShares.toNat - d.asked.toNat := dead
  have valueSum : (byteArrayReadU64 d.portfolio.old.data PflOff.capital.toNat).toNat +
      (byteArrayReadU64 d.portfolio.old.data PflOff.totalLockedMm.toNat).toNat = d.value := rfl
  have capIs : Audit.Queue.capNow d.c d.vault.key d.portfolio.key d.asked = d.cap := rfl
  have capFits : d.cap < 2 ^ 64 := by
    have le : d.asked.toNat ≤ d.vault.before.totalShares.toNat :=
      UInt64.le_iff_toNat_le.mp (UInt64.le_trans atMost inTotal)
    refine Nat.lt_of_le_of_lt ?_ valueFits
    exact Nat.div_le_of_le_mul (Nat.mul_le_mul_right _ le)
  obtain ⟨v, new, sat, apart, read, computed⟩ :=
    accepts signed ⟨own0, size0, tag0⟩ ⟨own1, size1, tag1⟩ isPortfolio live0 live1 live3 owner vault pending positive
      atMost inTotal deadNat (valueSum ▸ valueFits) (capIs ▸ capFits) (capIs ▸ minimum) unlockFits queuedFits
      (fun i below => position_of_ready d _ d.portfolio.key i rfl (ready i below))
  obtain ⟨post, run⟩ := Audit.Queue.works_start request d.c d.metas d.sg d.ix d.pid (request_safe _)
    (request_bounded _) (dupErr := PErr.aliasedAccounts) (cpi := d.cpi) (linked := d.linked) (returns := d.returns)
    d.policy d.unlinked d.fits len (Audit.Queue.keys_take distinct 5) (show 17 ≤ d.ix.size from long) sat apart read
    computed (fun _ => rfl)
  refine ⟨post, ?_⟩
  change requestEntry ACC_MEM_LO (Handler.start d.c d.metas d.sg d.ix d.pid d.cpi d.linked d.returns) = _
  rw [requestEntry_eq]
  exact run

end Percolator.Vault.Audit.Requests
