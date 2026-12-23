import Percolator.Vault.Proofs.QueueWords

/-!
# Percolator.Vault.Proofs.QueuePromises

The promises of `Percolator.Vault.Audit.Queue` about successful runs, from what one request and one cancel did
(`request_ran`, `cancel_ran`). That cancel always works is in `QueueWorks`.
-/
namespace Percolator.Vault.Audit.Queue

open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.VerifiedHandler LeanSVM.Verify.HandlerContract
open LeanSVM.Verify.ConstructiveChainAuto
open Percolator Percolator.PercolatorVault
open Percolator.PercolatorVault.Queue

/-! ## What one run wrote -/

/-- Request and cancel: the records they checked and the words they wrote into the vault and the receipt. -/
private structure Effect {entry : Ptr → SolanaM Unit} (a : Done entry) where
  queued : UInt64
  pending : UInt64
  tail : Contract.Words
  isVault : IsVault a.c a.pid (a.key 0)
  isReceipt : IsReceipt a.c a.pid (a.key 1)
  live : (a.c.acctOrEmpty (a.key 0)).lamports ≠ 0 ∧ (a.c.acctOrEmpty (a.key 1)).lamports ≠ 0
  signed : a.key 2 ∈ a.sg
  ownedBy : keyAt a.c (a.key 1) PvRecOff.owner = a.key 2
  ofVault : keyAt a.c (a.key 1) PvRecOff.vault = a.key 0
  others : ∀ w ∈ tail, w.1 = PvRecOff.withdrawRequestSlot ∨ w.1 = PvRecOff.withdrawUnlockSlot ∨
    w.1 = PvRecOff.exitCapPayout ∨ w.1 = PvRecOff.startSlot
  moves : queued.toNat + (word a.c (a.key 1) PvRecOff.pendingWithdrawShares).toNat =
    (word a.c (a.key 0) PvOff.totalPendingShares).toNat + pending.toNat
  wrote : Wrote a.c a.after a.pid [(a.key 0, [(PvOff.totalPendingShares, queued)]),
    (a.key 1, (PvRecOff.cumShareSlots, accrued (word a.c (a.key 1) PvRecOff.cumShareSlots)
        (word a.c (a.key 1) PvRecOff.shares) (word a.c (a.key 1) PvRecOff.pendingWithdrawShares) a.c.slot
        (word a.c (a.key 1) PvRecOff.lastAccrualSlot)) ::
      (PvRecOff.lastAccrualSlot, a.c.slot) :: (PvRecOff.pendingWithdrawShares, pending) :: tail)]

private theorem key_eq {entry : Ptr → SolanaM Unit} (a : Done entry) {i : Nat} (h : i < a.metas.length) :
    a.key i = (a.metas[i]).key := by
  simp [Done.key, List.getD_eq_getElem?_getD, h]

private theorem size_small {entry : Ptr → SolanaM Unit} (a : Done entry) {i : Nat} (h : i < a.metas.length) :
    (a.c.acctOrEmpty (a.key i)).data.size < 2 ^ 64 := by
  have := a.bounds.2.1 _ (List.getElem_mem h)
  rw [key_eq a h]
  omega

/-- What an account spec with a tag and a checked size says about the account on the chain. -/
private theorem record_of {ι : Type} {c : Chain} {pid k : Pubkey} {x : Inputs ι} {i : ι} {spec : AccountSpec ι}
    (sat : spec.Sat x i) (acct : x.acct i = c.acctOrEmpty k) (pidEq : x.pid = pid) {off : UInt64} {magic : UInt32}
    (tagged : spec.tag = some (off, magic)) {size : UInt64} (sized : UInt64.ofNat (x.acct i).data.size = size)
    (small : (c.acctOrEmpty k).data.size < 2 ^ 64) (program : spec.owner = .program) :
    Record c pid k size off magic ∧ (c.acctOrEmpty k).lamports ≠ 0 := by
  have own := sat.owner
  rw [program] at own
  have tag := sat.tag off magic tagged
  have lam := sat.lamports (by rw [program]; rfl)
  rw [acct] at own tag lam sized
  refine ⟨⟨own.trans pidEq, ?_, tag⟩, lam⟩
  rw [← sized, UInt64.toNat_ofNat', Nat.mod_eq_of_lt small]

private theorem cancel_effect (a : Cancel) : ∃ e : Effect a, e.pending = 0 ∧
    e.tail = [(PvRecOff.withdrawRequestSlot, 0), (PvRecOff.withdrawUnlockSlot, 0), (PvRecOff.exitCapPayout, 0),
      (PvRecOff.startSlot, a.c.slot)] := by
  obtain ⟨c, pid, ms, sg, ix, after, bounds, ran⟩ := a
  obtain ⟨st, post, same, stack, now, run, rfl⟩ := ran
  have h := cancel_ran bounds same stack now run
  obtain ⟨three, count, sat, signed, size0, size1, ofVault, ownedBy, enough, distinct, accts⟩ := h
  let a : Cancel := ⟨c, pid, ms, sg, ix, commitIx c ms sg post, bounds, ⟨st, post, same, stack, now, run, rfl⟩⟩
  have key : ∀ i : Fin 3, (Query.inputs c ms sg ix pid (prefixIndex 3 count)).key i = a.key i.val := fun i =>
    (key_eq a (Nat.lt_of_lt_of_le i.isLt count)).symm
  have key0 : (Query.inputs c ms sg ix pid (prefixIndex 3 count)).key 0 = a.key 0 := key 0
  have key1 : (Query.inputs c ms sg ix pid (prefixIndex 3 count)).key 1 = a.key 1 := key 1
  have key2 : (Query.inputs c ms sg ix pid (prefixIndex 3 count)).key 2 = a.key 2 := key 2
  have vaultSat := sat (0, vaultSpec) (by simp [cancel])
  have receiptSat := sat (1, receiptSpec) (by simp [cancel])
  obtain ⟨isVault, live0⟩ := record_of (c := c) (k := a.key 0) vaultSat (by rw [← key0]; rfl) rfl rfl size0
    (size_small a (by show 0 < ms.length; omega)) rfl
  obtain ⟨isReceipt, live1⟩ := record_of (c := c) (k := a.key 1) receiptSat (by rw [← key1]; rfl) rfl rfl size1
    (size_small a (by show 1 < ms.length; omega)) rfl
  have writable0 : metaIsWritable ms (a.key 0) = true := by
    rw [← key0]
    exact vaultSat.writable rfl
  have writable1 : metaIsWritable ms (a.key 1) = true := by
    rw [← key1]
    exact receiptSat.writable rfl
  have at0 : (Query.inputs c ms sg ix pid (prefixIndex 3 count)).acct 0 = c.acctOrEmpty (a.key 0) := by
    rw [← key0]; rfl
  have at1 : (Query.inputs c ms sg ix pid (prefixIndex 3 count)).acct 1 = c.acctOrEmpty (a.key 1) := by
    rw [← key1]; rfl
  change _ ≤ _ at enough
  rw [at0, at1] at enough
  change byteArrayReadPubkey ((Query.inputs c ms sg ix pid (prefixIndex 3 count)).acct 1).data _ = _ at ofVault
  change byteArrayReadPubkey ((Query.inputs c ms sg ix pid (prefixIndex 3 count)).acct 1).data _ = _ at ownedBy
  rw [at1, key0] at ofVault
  rw [at1, key2] at ownedBy
  simp only [at0, at1, key0, key1] at accts distinct
  have signed' : a.key 2 ∈ sg := by
    have := sat (2, { signer := true }) (by simp [cancel])
    exact key2 ▸ of_decide_eq_true (this.signer rfl)
  refine ⟨{
    queued := word c (a.key 0) PvOff.totalPendingShares - word c (a.key 1) PvRecOff.pendingWithdrawShares
    pending := 0
    tail := [(PvRecOff.withdrawRequestSlot, 0), (PvRecOff.withdrawUnlockSlot, 0), (PvRecOff.exitCapPayout, 0),
      (PvRecOff.startSlot, c.slot)]
    isVault := isVault
    isReceipt := isReceipt
    live := ⟨live0, live1⟩
    signed := signed'
    ownedBy := ownedBy
    ofVault := ofVault
    others := by simp
    moves := ?_
    wrote := ?_ }, rfl, rfl⟩
  · change (word c (a.key 0) PvOff.totalPendingShares - word c (a.key 1) PvRecOff.pendingWithdrawShares).toNat +
      (word c (a.key 1) PvRecOff.pendingWithdrawShares).toNat = _
    have le := UInt64.le_iff_toNat_le.mp enough
    rw [UInt64.toNat_sub_of_le _ _ (by exact enough)]
    change _ = (word c (a.key 0) PvOff.totalPendingShares).toNat + 0
    change (word c (a.key 1) PvRecOff.pendingWithdrawShares).toNat ≤
      (word c (a.key 0) PvOff.totalPendingShares).toNat at le
    omega
  · exact Wrote.of_two distinct writable0 writable1 isVault.1 isReceipt.1 accts rfl

private theorem request_effect (a : Request) : ∃ e : Effect a, e.pending = a.asked ∧
    e.tail = [(PvRecOff.withdrawRequestSlot, a.c.slot),
      (PvRecOff.withdrawUnlockSlot, a.c.slot + word a.c (a.key 0) PvOff.withdrawDelaySlots),
      (PvRecOff.exitCapPayout, UInt64.ofNat a.cap)] ∧
    IsVaultPortfolio a.c (a.key 0) (a.key 4) (a.key 3) ∧
    word a.c (a.key 1) PvRecOff.pendingWithdrawShares = 0 ∧
    0 < a.asked ∧ a.asked ≤ word a.c (a.key 1) PvRecOff.shares ∧ a.cap < 2 ^ 64 ∧ a.minCap.toNat ≤ a.cap ∧
    a.c.slot.toNat + (word a.c (a.key 0) PvOff.withdrawDelaySlots).toNat < 2 ^ 64 := by
  obtain ⟨c, pid, ms, sg, ix, after, bounds, ran⟩ := a
  obtain ⟨st, post, same, stack, now, run, rfl⟩ := ran
  let a : Request := ⟨c, pid, ms, sg, ix, commitIx c ms sg post, bounds, ⟨st, post, same, stack, now, run, rfl⟩⟩
  obtain ⟨count, sat, signed, ofVault, ownedBy, core, portfolio, size3, size0, size1, positive, atMost, pending, _,
    valueFits, capFits, minimum, unlockFits, queuedFits, distinct, accts⟩ := request_ran bounds same stack now run
  have key : ∀ i : Fin 5, (Query.trailingInputs c ms sg ix pid (prefixIndex 5 count) 5).key i = a.key i.val :=
    fun i => (key_eq a (Nat.lt_of_lt_of_le i.isLt count)).symm
  have at_ : ∀ i : Fin 5, (Query.trailingInputs c ms sg ix pid (prefixIndex 5 count) 5).acct i =
      c.acctOrEmpty (a.key i.val) := fun i => by
    rw [← key i]; rfl
  have data : (Query.trailingInputs c ms sg ix pid (prefixIndex 5 count) 5).ix = ix := rfl
  simp only [at_, key] at signed ofVault ownedBy core portfolio size3 size0 size1
  simp only [data, at_] at positive atMost pending valueFits
  simp only [data, at_, key] at capFits minimum unlockFits queuedFits distinct accts
  have vaultSat := sat (0, vaultSpec) (by simp [request])
  have receiptSat := sat (1, receiptSpec) (by simp [request])
  let spec : AccountSpec (Fin 5) :=
    { owner := .account 4, minSize := PflOff.size, tag := some (PflOff.magic, MAGIC_PORTFOLIO),
      errTag := PErr.invalidMagic }
  have portfolioSat := sat (3, spec) (by simp [request, spec])
  obtain ⟨isVault, live0⟩ := record_of (c := c) (pid := pid) (size := PvOff.size) (k := a.key 0) vaultSat (at_ 0)
    rfl rfl
    (by rw [at_ 0]; exact size0) (size_small a (by show 0 < ms.length; omega)) rfl
  obtain ⟨isReceipt, live1⟩ := record_of (c := c) (pid := pid) (size := PvRecOff.size) (k := a.key 1) receiptSat (at_ 1)
    rfl rfl
    (by rw [at_ 1]; exact size1) (size_small a (by show 1 < ms.length; omega)) rfl
  have isPortfolio : IsVaultPortfolio c (a.key 0) (a.key 4) (a.key 3) := by
    refine ⟨core, portfolio, ?_, ?_, ?_⟩
    · have own := portfolioSat.owner
      change ((Query.trailingInputs c ms sg ix pid (prefixIndex 5 count) 5).acct 3).owner =
        (Query.trailingInputs c ms sg ix pid (prefixIndex 5 count) 5).key 4 at own
      rwa [at_ 3, key 4] at own
    · have small : (c.acctOrEmpty (a.key 3)).data.size < 2 ^ 64 := size_small a (by show 3 < ms.length; omega)
      change UInt64.ofNat (c.acctOrEmpty (a.key 3)).data.size = PflOff.size at size3
      rw [← size3, UInt64.toNat_ofNat', Nat.mod_eq_of_lt small]
    · have tag := portfolioSat.tag PflOff.magic MAGIC_PORTFOLIO rfl
      rwa [at_ 3] at tag
  have key0 : (Query.trailingInputs c ms sg ix pid (prefixIndex 5 count) 5).key 0 = a.key 0 := key 0
  have key1 : (Query.trailingInputs c ms sg ix pid (prefixIndex 5 count) 5).key 1 = a.key 1 := key 1
  have writable0 : metaIsWritable ms (a.key 0) = true := by
    rw [← key0]
    exact vaultSat.writable rfl
  have writable1 : metaIsWritable ms (a.key 1) = true := by
    rw [← key1]
    exact receiptSat.writable rfl
  change word c (a.key 1) PvRecOff.pendingWithdrawShares = 0 at pending
  change (word c (a.key 3) PflOff.capital).toNat + (word c (a.key 3) PflOff.totalLockedMm).toNat < 2 ^ 64 at valueFits
  have valueSum : (byteArrayReadU64 (c.acctOrEmpty (a.key (3 : Fin 5).val)).data PflOff.capital.toNat +
      byteArrayReadU64 (c.acctOrEmpty (a.key (3 : Fin 5).val)).data PflOff.totalLockedMm.toNat).toNat =
      (word c (a.key (3 : Fin 5).val) PflOff.capital).toNat +
        (word c (a.key (3 : Fin 5).val) PflOff.totalLockedMm).toNat := by
    rw [UInt64.toNat_add]
    exact Nat.mod_eq_of_lt valueFits
  rw [valueSum] at capFits minimum
  have queuedSum : (word c (a.key 0) PvOff.totalPendingShares + a.asked).toNat =
      (word c (a.key 0) PvOff.totalPendingShares).toNat + a.asked.toNat := by
    rw [UInt64.toNat_add]
    exact Nat.mod_eq_of_lt queuedFits
  have moved : (word c (a.key 0) PvOff.totalPendingShares + a.asked).toNat +
      (word c (a.key 1) PvRecOff.pendingWithdrawShares).toNat =
      (word c (a.key 0) PvOff.totalPendingShares).toNat + a.asked.toNat := by
    rw [pending, queuedSum]
    exact Nat.add_zero _
  refine ⟨{
    queued := word c (a.key 0) PvOff.totalPendingShares + a.asked
    pending := a.asked
    tail := [(PvRecOff.withdrawRequestSlot, c.slot),
      (PvRecOff.withdrawUnlockSlot, c.slot + word c (a.key 0) PvOff.withdrawDelaySlots),
      (PvRecOff.exitCapPayout, UInt64.ofNat a.cap)]
    isVault := isVault
    isReceipt := isReceipt
    live := ⟨live0, live1⟩
    signed := signed
    ownedBy := ownedBy
    ofVault := ofVault
    others := by simp
    moves := ?_
    wrote := ?_ }, rfl, rfl, isPortfolio, pending, positive, atMost, capFits, minimum, unlockFits⟩
  · exact moved
  · refine Wrote.of_two distinct writable0 writable1 isVault.1 isReceipt.1 (fun k => ?_) rfl
    have none : byteArrayReadU64 (c.acctOrEmpty (a.key 1)).data PvRecOff.pendingWithdrawShares.toNat = 0 := pending
    have h := accts k
    rw [← none, valueSum] at h
    exact h

/-! ## Reading the two records afterwards -/

section Read
variable {entry : Ptr → SolanaM Unit} {a : Done entry} (e : Effect a)
include e

private theorem sizes : (a.c.acctOrEmpty (a.key 0)).data.size = 320 ∧
    (a.c.acctOrEmpty (a.key 1)).data.size = 152 :=
  ⟨e.isVault.2.1, e.isReceipt.2.1⟩

omit e in
private theorem found {k : Pubkey} (live : (a.c.acctOrEmpty k).lamports ≠ 0) :
    a.c.accts k = some (a.c.acctOrEmpty k) := by
  unfold Chain.acctOrEmpty at live ⊢
  cases h : a.c.accts k with
  | none => rw [h] at live; exact absurd rfl live
  | some r => rfl

private theorem vault_after (off : UInt64) : word a.after (a.key 0) off =
    byteArrayReadU64 (afterWrites (a.c.acctOrEmpty (a.key 0)) [(PvOff.totalPendingShares, e.queued)]) off.toNat := by
  have now := e.wrote.written _ List.mem_cons_self _ (found e.live.1)
  simp only [word, Chain.acctOrEmpty, now]

private theorem receipt_after (off : UInt64) : word a.after (a.key 1) off =
    byteArrayReadU64 (afterWrites (a.c.acctOrEmpty (a.key 1))
      ((PvRecOff.cumShareSlots, accrued (word a.c (a.key 1) PvRecOff.cumShareSlots)
          (word a.c (a.key 1) PvRecOff.shares) (word a.c (a.key 1) PvRecOff.pendingWithdrawShares) a.c.slot
          (word a.c (a.key 1) PvRecOff.lastAccrualSlot)) ::
        (PvRecOff.lastAccrualSlot, a.c.slot) :: (PvRecOff.pendingWithdrawShares, e.pending) :: e.tail)) off.toNat := by
  have now := e.wrote.written _ (List.mem_cons_of_mem _ List.mem_cons_self) _ (found e.live.2)
  simp only [word, Chain.acctOrEmpty, now]

private theorem tail_apart (p : Nat) (below : p + 8 ≤ 96) :
    ∀ w ∈ e.tail, p + 8 ≤ w.1.toNat ∨ w.1.toNat + 8 ≤ p := by
  intro w hw
  refine .inl ?_
  rcases e.others w hw with h | h | h | h
  all_goals rw [h]
  all_goals exact Nat.le_trans below (by decide)

private theorem queued_after : word a.after (a.key 0) PvOff.totalPendingShares = e.queued := by
  rw [vault_after e]
  refine read_written [] [] _ _ _ ?_ (by simp)
  rw [(sizes e).1]
  decide

private theorem cum_after : word a.after (a.key 1) PvRecOff.cumShareSlots =
    accrued (word a.c (a.key 1) PvRecOff.cumShareSlots) (word a.c (a.key 1) PvRecOff.shares)
      (word a.c (a.key 1) PvRecOff.pendingWithdrawShares) a.c.slot (word a.c (a.key 1) PvRecOff.lastAccrualSlot) := by
  rw [receipt_after e]
  refine read_written [] _ _ _ _ (by rw [(sizes e).2]; decide) fun w hw => ?_
  simp only [List.mem_cons] at hw
  rcases hw with rfl | rfl | hw
  · exact .inl (Nat.le_of_ble_eq_true rfl)
  · exact .inr (Nat.le_of_ble_eq_true rfl)
  · rcases e.others w hw with h | h | h | h
    all_goals rw [h]
    all_goals decide

end Read

/-! ## The promises -/

theorem onlyYouRequest : OnlyYouRequest := fun q => by
  obtain ⟨e, _, _, portfolio, pending, positive, atMost, _⟩ := request_effect q
  exact ⟨e.isVault, e.isReceipt, portfolio, e.signed, e.ownedBy, e.ofVault, pending, positive, atMost⟩

/-- Cancel and request both write `pending` after the two reward words and nothing overwrites it. -/
private theorem pending_after {entry : Ptr → SolanaM Unit} {a : Done entry} (e : Effect a) :
    word a.after (a.key 1) PvRecOff.pendingWithdrawShares = e.pending := by
  rw [receipt_after e]
  refine read_written [_, _] _ _ _ _ (by rw [(sizes e).2]; decide) fun w hw => ?_
  refine .inl ?_
  rcases e.others w hw with h | h | h | h
  all_goals rw [h]
  all_goals exact Nat.le_of_ble_eq_true rfl

/-- A word the operation writes last, among its `tail`. -/
private theorem tail_word {entry : Ptr → SolanaM Unit} {a : Done entry} (e : Effect a)
    (before rest : Contract.Words) (off v : UInt64) (split : e.tail = before ++ (off, v) :: rest)
    (fit : off.toNat + 8 ≤ 152)
    (apart : ∀ w ∈ rest, off.toNat + 8 ≤ w.1.toNat ∨ w.1.toNat + 8 ≤ off.toNat) :
    word a.after (a.key 1) off = v := by
  rw [receipt_after e, split]
  exact read_written (_ :: _ :: _ :: before) rest off v _ (by rw [(sizes e).2]; exact fit) apart

theorem requestRecords : RequestRecords := fun q => by
  obtain ⟨e, pending, tail, _, _, _, _, capFits, minimum, unlockFits⟩ := request_effect q
  have cap := tail_word e [_, _] [] PvRecOff.exitCapPayout (UInt64.ofNat q.cap) tail (by decide) (by simp)
  have unlock := tail_word e [_] [_] PvRecOff.withdrawUnlockSlot _ tail (by decide)
    (by
      intro w hw
      rw [List.mem_singleton] at hw
      subst hw
      exact .inl (Nat.le_of_ble_eq_true rfl))
  refine ⟨minimum, pending ▸ pending_after e, ?_, ?_⟩
  · rw [cap, UInt64.toNat_ofNat', Nat.mod_eq_of_lt capFits]
  · rw [unlock, UInt64.toNat_add, Nat.mod_eq_of_lt unlockFits]

theorem onlyYouCancel : OnlyYouCancel := fun x => by
  obtain ⟨e, _⟩ := cancel_effect x
  exact ⟨e.isVault, e.isReceipt, e.signed, e.ownedBy, e.ofVault⟩

theorem cancelClears : CancelClears := fun x => by
  obtain ⟨e, pending, tail⟩ := cancel_effect x
  have far : ∀ (w : UInt64 × UInt64) (off : UInt64), off.toNat + 8 ≤ w.1.toNat →
      off.toNat + 8 ≤ w.1.toNat ∨ w.1.toNat + 8 ≤ off.toNat := fun _ _ h => .inl h
  refine ⟨pending ▸ pending_after e, ?_, ?_, ?_, ?_⟩
  · refine tail_word e [_, _] [_] PvRecOff.exitCapPayout 0 tail (by decide) fun w hw => ?_
    rw [List.mem_singleton] at hw
    subst hw
    exact .inr (Nat.le_of_ble_eq_true rfl)
  · refine tail_word e [] [_, _, _] PvRecOff.withdrawRequestSlot 0 tail (by decide) fun w hw => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl
    · exact .inr (Nat.le_of_ble_eq_true rfl)
    · exact .inl (Nat.le_of_ble_eq_true rfl)
    · exact .inr (Nat.le_of_ble_eq_true rfl)
  · refine tail_word e [_] [_, _] PvRecOff.withdrawUnlockSlot 0 tail (by decide) fun w hw => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    all_goals exact .inl (Nat.le_of_ble_eq_true rfl)
  · exact tail_word e [_, _, _] [] PvRecOff.startSlot _ tail (by decide) (by simp)

/-- A receipt word that overlaps none of the words the operation wrote is as before. -/
private theorem receipt_outside {entry : Ptr → SolanaM Unit} {a : Done entry} (e : Effect a) {off : UInt64}
    (fit : off.toNat + 8 ≤ PvRecOff.size.toNat) {written : List UInt64} (apart : Apart off written)
    (tail : ∀ w ∈ e.tail, w.1 ∈ written) (base : PvRecOff.cumShareSlots ∈ written ∧
      PvRecOff.lastAccrualSlot ∈ written ∧ PvRecOff.pendingWithdrawShares ∈ written) :
    word a.after (a.key 1) off = word a.c (a.key 1) off := by
  rw [receipt_after e]
  refine read_outside _ _ _ (by rw [(sizes e).2]; exact fit) fun w hw => apart _ ?_
  simp only [List.mem_cons] at hw
  rcases hw with rfl | rfl | rfl | hw
  · exact base.1
  · exact base.2.1
  · exact base.2.2
  · exact tail w hw

theorem requestWritesOnly : RequestWritesOnly := fun q off fit apart => by
  obtain ⟨e, _, tail, _⟩ := request_effect q
  refine receipt_outside e fit apart (fun w hw => ?_) (by simp [requestWords])
  rw [tail] at hw
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl
  all_goals simp [requestWords]

theorem cancelWritesOnly : CancelWritesOnly := fun x off fit apart => by
  obtain ⟨e, _, tail⟩ := cancel_effect x
  refine receipt_outside e fit apart (fun w hw => ?_) (by simp [requestWords])
  rw [tail] at hw
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl
  all_goals simp [requestWords]

theorem cancelWithNothingQueued : CancelWithNothingQueued := fun x none => by
  obtain ⟨e, zero, _⟩ := cancel_effect x
  have clears := cancelClears x
  refine ⟨?_, clears.1, clears.2.2.2.2⟩
  apply UInt64.toNat_inj.mp
  have moves := e.moves
  rw [none, zero] at moves
  rw [queued_after e]
  exact Nat.add_right_cancel moves

theorem queuedSharesEarnNothing : QueuedSharesEarnNothing := fun entry which a => by
  have some : ∃ _ : Effect a, True := by
    rcases which with rfl | rfl
    · exact ⟨(request_effect a).choose, trivial⟩
    · exact ⟨(cancel_effect a).choose, trivial⟩
  obtain ⟨e, _⟩ := some
  refine ⟨by rw [cum_after e, accrued_toNat], ?_⟩
  rw [receipt_after e]
  refine read_written [_] _ _ _ _ (by rw [(sizes e).2]; decide) fun w hw => ?_
  refine .inr ?_
  rcases List.mem_cons.mp hw with rfl | hw
  · exact Nat.le_of_ble_eq_true rfl
  rcases e.others w hw with h | h | h | h
  all_goals rw [h]
  all_goals exact Nat.le_of_ble_eq_true rfl

/-- The operations write data and nothing else of an account. -/
private theorem kept {entry : Ptr → SolanaM Unit} {a : Done entry} (e : Effect a) (k : Pubkey) :
    (a.after.acctOrEmpty k).lamports = (a.c.acctOrEmpty k).lamports ∧
    (a.after.acctOrEmpty k).owner = (a.c.acctOrEmpty k).owner ∧
    (a.after.acctOrEmpty k).data.size = (a.c.acctOrEmpty k).data.size := by
  have written : ∀ (k : Pubkey) (ws : Contract.Words), (a.c.acctOrEmpty k).lamports ≠ 0 →
      (k, ws) ∈ [(a.key 0, [(PvOff.totalPendingShares, e.queued)]),
        (a.key 1, (PvRecOff.cumShareSlots, accrued (word a.c (a.key 1) PvRecOff.cumShareSlots)
          (word a.c (a.key 1) PvRecOff.shares) (word a.c (a.key 1) PvRecOff.pendingWithdrawShares) a.c.slot
          (word a.c (a.key 1) PvRecOff.lastAccrualSlot)) ::
          (PvRecOff.lastAccrualSlot, a.c.slot) :: (PvRecOff.pendingWithdrawShares, e.pending) :: e.tail)] →
      (a.after.acctOrEmpty k).lamports = (a.c.acctOrEmpty k).lamports ∧
      (a.after.acctOrEmpty k).owner = (a.c.acctOrEmpty k).owner ∧
      (a.after.acctOrEmpty k).data.size = (a.c.acctOrEmpty k).data.size := by
    intro k ws live member
    have now := e.wrote.written _ member _ (found live)
    have same : a.after.acctOrEmpty k = { a.c.acctOrEmpty k with data := afterWrites (a.c.acctOrEmpty k) ws } := by
      simp only [Chain.acctOrEmpty, now]
    rw [same]
    exact ⟨rfl, rfl, after_size ws _⟩
  by_cases vault : k = a.key 0
  · subst vault
    exact written _ _ e.live.1 List.mem_cons_self
  by_cases receipt : k = a.key 1
  · subst receipt
    exact written _ _ e.live.2 (List.mem_cons_of_mem _ List.mem_cons_self)
  have same := e.wrote.others k (fun h => by
    simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at h
    exact h.elim vault receipt)
  rw [same]
  exact ⟨rfl, rfl, rfl⟩

theorem nothingElseChanges : NothingElseChanges := fun entry which a => by
  have some : ∃ _ : Effect a, True := by
    rcases which with rfl | rfl
    · exact ⟨(request_effect a).choose, trivial⟩
    · exact ⟨(cancel_effect a).choose, trivial⟩
  obtain ⟨e, _⟩ := some
  refine ⟨fun k not0 not1 => ?_, fun off fit apart => ?_, kept e, ?_⟩
  · refine e.wrote.others k fun h => ?_
    simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at h
    exact h.elim not0 not1
  · rw [vault_after e]
    refine read_outside _ _ _ (by rw [(sizes e).1]; exact fit) fun w hw => ?_
    rw [List.mem_singleton] at hw
    subst hw
    exact apart
  · rw [queued_after e, pending_after e]
    exact e.moves

end Percolator.Vault.Audit.Queue
