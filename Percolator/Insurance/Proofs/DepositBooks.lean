import Percolator.Insurance.Proofs.DepositPayment

/-!
# Percolator.Insurance.Proofs.DepositBooks

Op 1 `Deposit`: what the pool and the receipt hold afterwards (`DepositMintsProRata`).
-/
set_option autoImplicit false

namespace Percolator.Insurance.Proofs.DepositBooks

open LeanSVM LeanSVM.Input LeanSVM.Verify LeanSVM.Verify.VerifiedHandler LeanSVM.Verify.VerifiedCpiHandler
open LeanSVM.Verify.HandlerContract LeanSVM.Verify.MathSpecs LeanSVM.Verify.FrameAuto LeanSVM.Verify.TxCommitFrame
open LeanSVM.Verify.DslStageCheckKit
open Percolator Percolator.InsuranceModule Percolator.InsuranceModule.Deposit
open DepositRun CallTrace DepositStages DepositPayment Percolator.Insurance.Audit

variable {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {pid : Pubkey}
  {cpi : VerifyCpiHandler} {post : SvmState} {hB : AgaveTxBounds c ms sg ix} {N : Named hB pid}
  {a : DepositRead} {b : DepositPlan} {mid t : SvmState}

/-- The word at `off` after the writes `fs`: the last write to it, else the old word. -/
def wordAfter (fs : Contract.Words) (off old : UInt64) : UInt64 :=
  fs.foldl (fun v f => if f.1 = off then f.2 else v) old

theorem read_word {p : Ptr} {s : SvmState} {fs : Contract.Words} {size : Nat} {off : UInt64}
    (hNW : p.toNat + size < 2 ^ 64) (hOff : off.toNat + 8 ≤ size)
    (hSep : ∀ f ∈ fs, f.1.toNat + 8 ≤ size ∧
      (f.1 = off ∨ f.1.toNat + 8 ≤ off.toNat ∨ off.toNat + 8 ≤ f.1.toNat)) :
    (Contract.writeWords p s fs).readU64 (p + off) = wordAfter fs off (s.readU64 (p + off)) := by
  induction fs generalizing s with
  | nil => rfl
  | cons f rest ih =>
    obtain ⟨hFit, hEq⟩ := hSep f List.mem_cons_self
    refine (ih fun g hg => hSep g (List.mem_cons_of_mem _ hg)).trans ?_
    change wordAfter rest off _ = wordAfter rest off (if f.1 = off then f.2 else s.readU64 (p + off))
    congr 1
    have hAt : (p + off).toNat = p.toNat + off.toNat := u64_add_toNat_noWrap (by omega)
    have hAt' : (p + f.1).toNat = p.toNat + f.1.toNat := u64_add_toNat_noWrap (by omega)
    have h8 : (8 : UInt64).toNat = 8 := rfl
    split
    · next h => rw [h, SvmState.readU64_writeU64_same]
    · next h =>
      refine readU64_writeU64_disjoint_span s _ _ _ (by omega) (by omega) ?_
      unfold spansDisjoint
      rcases hEq with hEq | hEq | hEq
      · exact absurd hEq h
      · omega
      · omega

theorem low_word (s : SvmState) (p : Ptr) : s.readU32 p = (s.readU64 p).toUInt32 :=
  (SvmState.u32_or_shl32_toUInt32 _ _).symm

/-- Core cannot touch the pool or the receipt: neither is passed to it. -/
theorem ours_same (hMem : post.mem = t.mem)
    (hKeep : ∀ i x, InWindow N i x → (x.toNat < (addr hB pid i).toNat + 40 ∨ i ≠ dex ∧ i ≠ mkt ∧ i ≠ owner ∧
      i ≠ src ∧ i ≠ mint ∧ i ≠ vault ∧ i ≠ token) → t.mem x = mid.mem x)
    {i : Fin 10} (hOurs : i = pool ∨ i = receipt) {x : Ptr} (hIn : InWindow N i x) : post.mem x = mid.mem x := by
  rw [hMem]
  refine hKeep i x hIn (Or.inr ?_)
  rcases hOurs with rfl | rfl
  all_goals decide

theorem live_acct (live : InsLive c ms) {k : Pubkey} (hW : metaIsWritable ms k = true)
    (hSize : 0 < (c.acctOrEmpty k).data.size) : (c.acctOrEmpty k).lamports ≠ 0 := by
  unfold Chain.acctOrEmpty at hSize ⊢
  cases h : c.accts k with
  | none =>
    rw [h] at hSize
    exact absurd hSize (Nat.lt_irrefl 0)
  | some r => exact live k hW r h

/-- The committed pool and receipt are what the final memory holds at their data. -/
theorem committed (M : Mid N a b mid) (live : InsLive c ms) {i : Fin 10}
    (hSame : ∀ x, InWindow N i x → post.mem x = mid.mem x) (hW : (named N).writable i = true)
    (hSize : 0 < ((named N).acct i).data.size) :
    SlotReadback (slots hB pid) post (prefixIndex 10 N.len i) := by
  refine (readback_of_header ⟨N.full i, hW⟩ (live_acct live hW hSize) fun x hx => ?_).1
  have h1 : (addr hB pid i).toNat ≤ x.toNat := hx.1
  have h2 : x.toNat < (addr hB pid i).toNat + 88 := hx.2
  have hIn : InWindow N i x := ⟨h1, by omega⟩
  exact ((hSame x hIn).trans (mid_same M hIn (Or.inl h2))).symm

/-- The state with only the pool written. -/
abbrev poolWritten (hB : AgaveTxBounds c ms sg ix) (pid : Pubkey) (w : SvmState) (a : DepositRead) (b : DepositPlan) :
    SvmState :=
  Contract.writeWords ((slots hB pid).dataPtr 0) w (deposit.fields₁ a c.slot b).words

theorem pool_total {w : SvmState}
    (hMid : mid = Contract.writeWords ((slots hB pid).dataPtr 1) (poolWritten hB pid w a b)
      (deposit.fields₂ a c.slot b).words)
    (hSame : ∀ x, InWindow N pool x → post.mem x = mid.mem x)
    (hSize : InsPoolOff.size.toNat ≤ ((named N).acct pool).data.size) :
    post.readU64 ((slots hB pid).dataPtr 0 + 16) = b.newTotal := by
  have hRoom := room
  have hSz : InsPoolOff.size.toNat = 168 := rfl
  have hRz : InsRecOff.size.toNat = 136 := rfl
  have hFit := addr_fits N pool
  have hFitR := addr_fits N receipt
  have hLo := addr_lo N pool
  have hStack : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
  have hP : ((slots hB pid).dataPtr 0).toNat = (addr hB pid pool).toNat + 88 := data_at N pool
  have hR : ((slots hB pid).dataPtr 1).toNat = (addr hB pid receipt).toNat + 88 := data_at N receipt
  have hTot : ((slots hB pid).dataPtr 0 + InsPoolOff.totalShares).toNat = ((slots hB pid).dataPtr 0).toNat + 16 :=
    u64_add_toNat_noWrap (by
      change _ + 16 < _
      omega)
  have apart {x : Ptr} (h1 : ((slots hB pid).dataPtr 0).toNat ≤ x.toNat)
      (h2 : x.toNat < ((slots hB pid).dataPtr 0).toNat + 168) :
      ¬ inSpanNat ((slots hB pid).dataPtr 1) InsRecOff.size.toNat x := fun h => by
    have h3 := h.1
    have h4 := h.2
    exact windows_disjoint (N := N) (i := pool) (j := receipt) (by decide) (x := x) ⟨by omega, by omega⟩
      ⟨by omega, by omega⟩
  have at_ {off : UInt64} (h : off.toNat < 168) :
      ((slots hB pid).dataPtr 0 + off).toNat = ((slots hB pid).dataPtr 0).toNat + off.toNat :=
    u64_add_toNat_noWrap (by omega)
  have hAt := at_ (off := 16) (by decide)
  have n16 : (16 : UInt64).toNat = 16 := rfl
  have h8 : (8 : UInt64).toNat = 8 := rfl
  refine (readU64_eq_of_memEqRange (s2 := poolWritten hB pid w a b) (by omega) fun x hx => ?_).trans
    (read_word (size := 168) (by omega) (by decide) ?_)
  · have h3 := hx.1
    have h4 := hx.2
    refine (hSame x ⟨by omega, by omega⟩).trans ?_
    rw [hMid]
    exact writeWords_off (size := InsRecOff.size.toNat) (by omega) (receipt_words_fit a c.slot b)
      (apart (by omega) (by omega))
  · intro f hf
    obtain rfl := List.mem_singleton.mp hf
    exact ⟨by
      dsimp only
      decide, Or.inl rfl⟩

theorem pool_after (M : Mid N a b mid) {w : SvmState}
    (hMid : mid = Contract.writeWords ((slots hB pid).dataPtr 1) (poolWritten hB pid w a b)
      (deposit.fields₂ a c.slot b).words)
    (hSame : ∀ x, InWindow N pool x → post.mem x = mid.mem x)
    (hSize : InsPoolOff.size.toNat ≤ ((named N).acct pool).data.size)
    (hBack : SlotReadback (slots hB pid) post (prefixIndex 10 N.len pool)) :
    InsPoolView.readBytes ((commitTx c ms sg post).acctOrEmpty ((named N).key pool)).data =
      { DepositMeaning.poolOf (named N) with totalShares := b.newTotal } := by
  have hNew := hBack.readStruct (svm_codec InsPoolView) hSize
  have hOld := (addr_facts N pool).readStruct (svm_codec InsPoolView) hSize
  refine hNew.trans (Eq.trans ?_ (congrArg (fun v : InsPoolView => InsPoolView.mk v.magic v.bump v.kind v.cooldown
    b.newTotal v.core v.dex v.market v.quoteMint v.delay v.marketId) hOld))
  have hRoom := room
  have hSz : InsPoolOff.size.toNat = 168 := rfl
  have hRz : InsRecOff.size.toNat = 136 := rfl
  have hFit := addr_fits N pool
  have hFitR := addr_fits N receipt
  have hLo := addr_lo N pool
  have hStack : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
  have hP : ((slots hB pid).dataPtr 0).toNat = (addr hB pid pool).toNat + 88 := data_at N pool
  have hR : ((slots hB pid).dataPtr 1).toNat = (addr hB pid receipt).toNat + 88 := data_at N receipt
  have hTot : ((slots hB pid).dataPtr 0 + InsPoolOff.totalShares).toNat = ((slots hB pid).dataPtr 0).toNat + 16 :=
    u64_add_toNat_noWrap (by
      change _ + 16 < _
      omega)
  have apart {x : Ptr} (h1 : ((slots hB pid).dataPtr 0).toNat ≤ x.toNat)
      (h2 : x.toNat < ((slots hB pid).dataPtr 0).toNat + 168) :
      ¬ inSpanNat ((slots hB pid).dataPtr 1) InsRecOff.size.toNat x := fun h => by
    have h3 := h.1
    have h4 := h.2
    exact windows_disjoint (N := N) (i := pool) (j := receipt) (by decide) (x := x) ⟨by omega, by omega⟩
      ⟨by omega, by omega⟩
  have at_ {off : UInt64} (h : off.toNat < 168) :
      ((slots hB pid).dataPtr 0 + off).toNat = ((slots hB pid).dataPtr 0).toNat + off.toNat :=
    u64_add_toNat_noWrap (by omega)
  have same {off : UInt64} {n : Nat} (h1 : off.toNat + n ≤ 16 ∨ 24 ≤ off.toNat) (h2 : off.toNat + n ≤ 168)
      {x : Ptr} (hx : inSpanNat ((slots hB pid).dataPtr 0 + off) n x) : post.mem x = (slots hB pid).sPre.mem x := by
    have h3 := hx.1
    have h4 := hx.2
    have hAt := at_ (off := off) (by omega)
    refine (hSame x ⟨by omega, by omega⟩).trans (M.mem x (by omega) (fun h => ?_) (apart (by omega) (by omega)))
    have h5 := h.1
    have h6 := h.2
    omega
  have total := pool_total hMid hSame hSize
  simp only [InsPoolView.read, InsPoolView.mk.injEq]
  have lt {off : UInt64} {n : Nat} (h : off.toNat + n ≤ 168) (hn : 0 < n) :
      ((slots hB pid).dataPtr 0 + off).toNat + n ≤ 2 ^ 64 := by
    have hAt := at_ (off := off) (by omega)
    omega
  refine ⟨?_, ?_, ?_, ?_, total, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact readU32_eq_of_memEqRange (lt (by decide) (by decide)) fun x hx => same (by decide) (by decide) hx
  · exact readU8_eq_of_memEqRange fun x hx => same (by decide) (by decide) hx
  · exact readU8_eq_of_memEqRange fun x hx => same (by decide) (by decide) hx
  · exact readU64_eq_of_memEqRange (lt (by decide) (by decide)) fun x hx => same (by decide) (by decide) hx
  · exact readPubkey_eq_of_memEqRange (lt (by decide) (by decide)) fun x hx => same (by decide) (by decide) hx
  · exact readPubkey_eq_of_memEqRange (lt (by decide) (by decide)) fun x hx => same (by decide) (by decide) hx
  · exact readPubkey_eq_of_memEqRange (lt (by decide) (by decide)) fun x hx => same (by decide) (by decide) hx
  · exact readPubkey_eq_of_memEqRange (lt (by decide) (by decide)) fun x hx => same (by decide) (by decide) hx
  · exact readU64_eq_of_memEqRange (lt (by decide) (by decide)) fun x hx => same (by decide) (by decide) hx
  · exact readU64_eq_of_memEqRange (lt (by decide) (by decide)) fun x hx => same (by decide) (by decide) hx

/-- The words written to the receipt, all at multiples of eight. -/
abbrev recWords (a : DepositRead) (slot : UInt64) (b : DepositPlan) : Contract.Words :=
  (deposit.fields₂ a slot b).words

theorem rec_words_aligned (a : DepositRead) (slot : UInt64) (b : DepositPlan) :
    ∀ f ∈ recWords a slot b, f.1.toNat % 8 = 0 := by
  intro f hf
  simp only [recWords, deposit, LeanSVM.Writes.put, LeanSVM.Writes.putPubkey, LeanSVM.Writes.putPubkeyWords,
    LeanSVM.Writes.nil, List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    dsimp only
    decide

/-- Every word of the receipt afterwards: the one written, else the old one. -/
theorem receipt_word {w : SvmState} (hW : MemStackOr (slots hB pid).sPre w (fun _ => False))
    (hMid : mid = Contract.writeWords ((slots hB pid).dataPtr 1) (poolWritten hB pid w a b) (recWords a c.slot b))
    (hSame : ∀ x, InWindow N receipt x → post.mem x = mid.mem x)
    (hSizeP : InsPoolOff.size.toNat ≤ ((named N).acct pool).data.size)
    (hSize : InsRecOff.size.toNat ≤ ((named N).acct receipt).data.size)
    {off : UInt64} (hOff : off.toNat + 8 ≤ 136) (hAl : off.toNat % 8 = 0) :
    post.readU64 ((slots hB pid).dataPtr 1 + off) =
      wordAfter (recWords a c.slot b) off ((slots hB pid).sPre.readU64 ((slots hB pid).dataPtr 1 + off)) := by
  have hRoom := room
  have hSz : InsPoolOff.size.toNat = 168 := rfl
  have hRz : InsRecOff.size.toNat = 136 := rfl
  have h8 : (8 : UInt64).toNat = 8 := rfl
  have hFit := addr_fits N pool
  have hFitR := addr_fits N receipt
  have hLo := addr_lo N receipt
  have hStack : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
  have hP : ((slots hB pid).dataPtr 0).toNat = (addr hB pid pool).toNat + 88 := data_at N pool
  have hR : ((slots hB pid).dataPtr 1).toNat = (addr hB pid receipt).toNat + 88 := data_at N receipt
  have hAt : ((slots hB pid).dataPtr 1 + off).toNat = ((slots hB pid).dataPtr 1).toNat + off.toNat :=
    u64_add_toNat_noWrap (by omega)
  have hTot : ((slots hB pid).dataPtr 0 + InsPoolOff.totalShares).toNat = ((slots hB pid).dataPtr 0).toNat + 16 :=
    u64_add_toNat_noWrap (by
      change _ + 16 < _
      omega)
  have before : (poolWritten hB pid w a b).readU64 ((slots hB pid).dataPtr 1 + off) =
      (slots hB pid).sPre.readU64 ((slots hB pid).dataPtr 1 + off) := by
    refine readU64_eq_of_memEqRange (by omega) fun x hx => ?_
    have h3 := hx.1
    have h4 := hx.2
    refine (writeWords_mem_outside _ w _ x ?_ ?_).trans (hW x fun h => h.elim (fun h => ?_) id)
    · intro f hf
      obtain rfl := List.mem_singleton.mp hf
      change ((slots hB pid).dataPtr 0 + InsPoolOff.totalShares).toNat + 8 ≤ _
      omega
    · intro f hf hIn
      obtain rfl := List.mem_singleton.mp hf
      have h5 : ((slots hB pid).dataPtr 0 + InsPoolOff.totalShares).toNat ≤ x.toNat := hIn.1
      have h6 : x.toNat < ((slots hB pid).dataPtr 0 + InsPoolOff.totalShares).toNat + 8 := hIn.2
      exact windows_disjoint (N := N) (i := pool) (j := receipt) (by decide) (x := x) ⟨by omega, by omega⟩
        ⟨by omega, by omega⟩
    · have h5 : x.toNat < STACK_MEM_HI.toNat := h
      omega
  refine (readU64_eq_of_memEqRange (s2 := mid) (by omega) fun x hx => ?_).trans ?_
  · have h3 := hx.1
    have h4 := hx.2
    exact hSame x ⟨by omega, by omega⟩
  · rw [hMid, read_word (size := 136) (by omega) hOff, before]
    intro f hf
    have h1 := receipt_words_fit a c.slot b f hf
    have h2 := rec_words_aligned a c.slot b f hf
    refine ⟨by omega, ?_⟩
    by_cases h : f.1.toNat = off.toNat
    · exact Or.inl (UInt64.toNat_inj.mp h)
    · exact Or.inr (by omega)

theorem receipt_after {w : SvmState} (hW : MemStackOr (slots hB pid).sPre w (fun _ => False))
    (hMid : mid = Contract.writeWords ((slots hB pid).dataPtr 1) (poolWritten hB pid w a b) (recWords a c.slot b))
    (hSame : ∀ x, InWindow N receipt x → post.mem x = mid.mem x)
    (hSizeP : InsPoolOff.size.toNat ≤ ((named N).acct pool).data.size)
    (hSize : InsRecOff.size.toNat ≤ ((named N).acct receipt).data.size)
    (hBack : SlotReadback (slots hB pid) post (prefixIndex 10 N.len receipt)) :
    InsReceiptView.readBytes ((commitTx c ms sg post).acctOrEmpty ((named N).key receipt)).data =
      { DepositMeaning.receiptOf (named N) with
        magic := MAGIC_INS_RECPT, pool := a.poolKey, owner := a.ownerKey, shares := b.newShares
        depositSlot := c.slot, startSlot := c.slot
        minShares := if a.shares == 0 || a.oldMin > b.newShares then b.newShares else a.oldMin } := by
  have hNew := hBack.readStruct (svm_codec InsReceiptView) hSize
  have hOld := (addr_facts N receipt).readStruct (svm_codec InsReceiptView) hSize
  refine hNew.trans (Eq.trans ?_ (congrArg (fun v : InsReceiptView => InsReceiptView.mk MAGIC_INS_RECPT b.newShares
    a.poolKey a.ownerKey c.slot v.pending v.unlock c.slot v.requestSlot v.exitCap
    (if a.shares == 0 || a.oldMin > b.newShares then b.newShares else a.oldMin)) hOld))
  have word {off : UInt64} (h1 : off.toNat + 8 ≤ 136) (h2 : off.toNat % 8 = 0) :=
    receipt_word (off := off) hW hMid hSame hSizeP hSize h1 h2
  have key {off : UInt64} {k : Pubkey} (h0 : post.readU64 ((slots hB pid).dataPtr 1 + off) = k.w0)
      (h1 : post.readU64 ((slots hB pid).dataPtr 1 + (off + 8)) = k.w1)
      (h2 : post.readU64 ((slots hB pid).dataPtr 1 + (off + 16)) = k.w2)
      (h3 : post.readU64 ((slots hB pid).dataPtr 1 + (off + 24)) = k.w3) :
      readPubkey post ((slots hB pid).dataPtr 1 + off) = k := by
    unfold readPubkey
    rw [UInt64.add_assoc, UInt64.add_assoc, UInt64.add_assoc, h0, h1, h2, h3]
  simp only [InsReceiptView.read, InsReceiptView.mk.injEq]
  refine ⟨?_, word (off := 8) (by decide) (by decide), key ?_ ?_ ?_ ?_, key ?_ ?_ ?_ ?_,
    word (off := 80) (by decide) (by decide), word (off := 88) (by decide) (by decide),
    word (off := 96) (by decide) (by decide), word (off := 104) (by decide) (by decide),
    word (off := 112) (by decide) (by decide), word (off := 120) (by decide) (by decide),
    word (off := 128) (by decide) (by decide)⟩
  · rw [low_word]
    exact congrArg UInt64.toUInt32 (word (off := 0) (by decide) (by decide))
  all_goals exact word (by decide) (by decide)

theorem min_shares (old new held : UInt64) :
    (if held == 0 || old > new then new else old) = if held = 0 then new else min old new := by
  by_cases h : held = 0
  · rw [ite_eq_left h, ite_eq_left (by simp [h])]
  · rw [ite_eq_right h, UInt64.min_def]
    by_cases hLe : old ≤ new
    · rw [ite_eq_left hLe, ite_eq_right (by simp [h, hLe])]
    · rw [ite_eq_right hLe, ite_eq_left (by simp [UInt64.not_le.mp hLe])]

theorem depositMintsProRata : DepositMintsProRata := by
  intro c pid ms sg ix cpi hB live hPos hOp hGood
  unfold insCpiOk Contract.succeeded at hGood
  cases hOk : dispatch ACC_MEM_LO (serializeTxWithCpi c ms sg ix pid cpi) with
  | err e s =>
    rw [hOk] at hGood
    cases hGood
  | ok u post =>
  obtain ⟨N, a, b, w, mid, t, hIx, hSat, hRead, hPrice, hWMem, hMid, M, hCall, hMem, hTrace⟩ := ran hB hPos hOp hOk
  have hRun : runInsCpi c pid ms sg ix cpi = commitTx c ms sg post := by
    unfold runInsCpi executeChainTxnWithCpi
    simp only [hOk]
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
  have hNewP := pool_after M hMid sameP hSizeP
    (committed M live sameP (sPool.writable rfl) (by omega))
  have hNewR := receipt_after hWMem hMid sameR hSizeP hSizeR
    (committed M live sameR (sRec.writable rfl) (by omega))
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
  rw [min_shares] at hNewR
  rw [← hSum] at hNewR hShares
  rw [← hRun] at hNewP hNewR
  obtain ⟨m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, rest, hMs⟩ := split_ten N.len
  subst hMs
  refine ⟨m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, rest, b.minted, b.newTotal, rfl, hIx, of_decide_eq_true hOwner,
    ⟨sPool.owner, hSizeP, hTag, hCore, hDex, hMkt, hMint⟩, hTok, hMatch, hStatus, hFront, sRec.owner, hExact, ?_,
    hMinted, hMin, ?_, hShares, hNewP, hNewR⟩
  · split at hRec
    · next h => exact (ite_eq_left h).mpr ⟨of_decide_eq_true hRec.1, hRec.2⟩
    · next h => exact (ite_eq_right h).mpr ⟨sRec.owner, hExact, hRec⟩
  · exact hSupply

end Percolator.Insurance.Proofs.DepositBooks
