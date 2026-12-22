import Percolator.Matchers.Impl.LimitMatcherBase
import LeanSVM.Svm.Decl
import LeanSVM.Verify.DslPostStage

/-!
# Percolator.Matchers.Impl.LimitMatcherDsl

Declarative `LeanSVM.Svm` DSL specifications compiled into `Percolator.LimitMatcher`:

* Op 0 `InitBook`, Op 1 `PlaceOrder`, Op 3 `CancelOrder`, Op 4 `CancelAll` are
  `VerifiedHandlerEv` (silent, CPI-free, single target `ctx`).
* Op 2 `FillOrders` and Op 5 `CrankTrailing` are `VerifiedPostStage`: a guard prefix (with the
  fill loop, respectively the clock read) followed by a declarative post-stage.

Account-meta, dup-account and arity checks are done by `Input.parseStrict*` in
`Percolator.LimitMatcher`. No `Percolator.Core` imports.
-/
set_option autoImplicit false

namespace Percolator.LimitMatcher.Dsl

open LeanSVM LeanSVM.Input LeanSVM.Math LeanSVM.CPI Percolator
open LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.HandlerContract
open LeanSVM.Verify.VerifiedHandler LeanSVM.Verify.DslEvent LeanSVM.Verify.DslBranch
open LeanSVM.Verify.DslPostStage LeanSVM.Verify.DslPubkeyQuery
open LeanSVM.Verify.DslSubWordAndSize

/-! ### 1. Reusable queries, specs and write batches -/

/-- Read a serialized account key. -/
@[inline] def readKey {ι : Type} {l : Nat} (i : ι) : Query ι l Pubkey :=
  ⟨fun p => loadPubkeyAt (AccountView.keyPtr (p.slot i)) 0,
   fun x => .ok (x.key i),
   fun _ => True,
   fun h _ => by
     have hk := h.key (.account i) trivial
     exact (loadPubkeyAt_ok_iff _ 0 _ _ _).mpr ⟨by simpa [Key.ptr, Key.get, u64_add_0] using hk.symm, rfl⟩⟩

@[inline] def signerSpec {ι : Type} : AccountSpec ι := { signer := true }

/-- Writable, program-owned `ctx` account. -/
@[inline] def bookSpec {ι : Type} : AccountSpec ι := { writable := true, owner := .program }

/-- Data offset of order slot `slot`. -/
@[inline] def slotOff (slot : UInt64) : UInt64 := BookOff.ordersBase + slot * BookOff.orderStride

/-- The `(offset, 0)` words written by `CPI.zeroWords` over `n` words starting at `base + off`. -/
def zeroList (base : UInt64) : Nat → UInt64 → Contract.Words
  | 0, _ => []
  | n + 1, off => (base + off, 0) :: zeroList base n (off + 8)

theorem zeroWords_bind_eq (p : Ptr) (base : UInt64) (done : SolanaM Unit) :
    ∀ (n : Nat) (off : UInt64), n < UInt64.size →
    (zeroWords (p + base) off (UInt64.ofNat n) >>= fun _ => done) = wordStores p (zeroList base n off) done
  | 0, _, _ => funext fun s => by
    show SolanaM.bind (zeroWords (p + base) _ 0) _ s = done s
    rw [zeroWords.eq_def]
    rfl
  | n + 1, off, hn => funext fun s => by
    have hNe : (UInt64.ofNat (n + 1) == 0) = false := beq_eq_false_iff_ne.mpr fun h => by
      have hNat := congrArg UInt64.toNat h
      rw [UInt64.toNat_ofNat_of_lt' hn] at hNat
      exact Nat.succ_ne_zero n hNat
    have hGe : (1 : UInt64) ≤ UInt64.ofNat (n + 1) := by
      rw [UInt64.le_iff_toNat_le, UInt64.toNat_ofNat_of_lt' hn]
      exact Nat.succ_pos n
    have hSub : UInt64.ofNat (n + 1) - 1 = UInt64.ofNat n := UInt64.toNat_inj.mp (by
      rw [UInt64.toNat_sub_of_le _ _ hGe, UInt64.toNat_ofNat_of_lt' hn,
        UInt64.toNat_ofNat_of_lt' (by omega)]
      rfl)
    have hStep : (zeroWords (p + base) off (UInt64.ofNat (n + 1)) >>= fun _ => done) s =
        (storeU64 p (base + off) 0 >>= fun _ =>
          zeroWords (p + base) (off + 8) (UInt64.ofNat n) >>= fun _ => done) s := by
      change SolanaM.bind (zeroWords (p + base) off (UInt64.ofNat (n + 1))) (fun _ => done) s = _
      rw [zeroWords.eq_def]
      simp only [hNe, Bool.false_eq_true, ↓reduceDIte, hSub, Bind.bind, SolanaM.bind, storeU64,
        UInt64.add_assoc]
      cases rawStoreU64 (p + (base + off)) 0 s with
      | ok _ _ => rfl
      | err _ _ => rfl
    rw [hStep, zeroWords_bind_eq p base done n (off + 8) (by omega)]
    rfl

/-- Zero `n` words starting at data offset `base` through `@[noinline] CPI.zeroWords`. -/
@[inline] def zeroAt (base : UInt64) (n : Nat) (hn : n < UInt64.size := by decide) (next : LeanSVM.Writes) :
    LeanSVM.Writes :=
  ⟨zeroList base n 0 ++ next.words,
   fun p done => zeroWords (p + base) 0 (UInt64.ofNat n) >>= fun _ => next.emit p done,
   fun p done => by rw [next.valid, zeroWords_bind_eq p base _ n 0 hn, wordStores_append]⟩

/-- Pre-state view of the reciprocal OCO back-link that clearing a slot removes. -/
structure Unlink where
  hit : Bool
  off : UInt64
  w0  : UInt64

/-- Decide whether clearing `slot` must rewrite its OCO partner's `ocoLink`. -/
@[inline] def unlinkQuery {ι : Type} {l : Nat} (i : ι) (slot : UInt64) : Query ι l Unlink := do
  let none : Unlink := ⟨false, 0, 0⟩
  let active ← Query.byte i (slotOff slot + OrdOff.active)
  Query.branch (active != 0) (do
    let oco ← Query.byte i (slotOff slot + OrdOff.ocoLink)
    let j := oco.toUInt64
    Query.branch (j < MAX_ORDERS && j != slot) (do
      let pa ← Query.byte i (slotOff j + OrdOff.active)
      let po ← Query.byte i (slotOff j + OrdOff.ocoLink)
      Query.branch (pa != 0 && po.toUInt64 == slot) (do
        let w0 ← Query.word i (slotOff j)
        return ⟨true, slotOff j, w0⟩)
        (Pure.pure none))
      (Pure.pure none))
    (Pure.pure none)

/-- `clearOrderSlot` as a write batch: unlink the partner, zero the slot, then `next`. -/
@[inline] def clearSlotWrites (u : Unlink) (slot : UInt64) (next : LeanSVM.Writes) : LeanSVM.Writes :=
  appendWrites (whenWrites u.hit (LeanSVM.Writes.nil.put u.off (patchWordU8 u.w0 OrdOff.ocoLink OCO_NONE)))
    (zeroAt (slotOff slot) 10 (by decide) next)

/-- `magic`, length and owner checks shared by every op that edits an initialized book. -/
@[inline] def bookChecks {ι : Type} {l : Nat} (ctx : ι) : Query ι l Unit := do
  Query.check ((← Query.size ctx) == BookOff.size) Err.invalidAccountData
  Query.check ((← Query.tag ctx BookOff.magic) == MAGIC_MRET) PErr.invalidMagic

/-! ### 2. Op 0 `InitBook` -/

/-- Op 0: accounts `0 ctx (W,S)`, `1 owner (S)`, `2 percolatorProg`, `3 dex`. -/
@[inline] def initBookHandler : VerifiedHandlerEv (Fin 4) 0 (Pubkey × Pubkey × Pubkey) (Pubkey × Pubkey × Pubkey) where
  target := 0
  specs := [(0, signerSpec), (1, signerSpec), (0, bookSpec)]
  read := do
    Query.check ((← Query.size 0) == BookOff.size) Err.invalidAccountData
    Query.check ((← Query.tag 0 BookOff.magic) == 0) Err.accountAlreadyInitialized
    Query.check (← Query.same (.owner 3) (.account 2)) LErr.badMarket
    Query.check ((← Query.size 3) == DexOff.size) LErr.badMarket
    Query.check ((← Query.tag 3 DexOff.magic) == MAGIC_DEX) LErr.badMarket
    return (← readKey 1, ← readKey 2, ← readKey 3)
  compute := fun r _ => Pure.pure r
  fields := fun _ _ (owner, prog, dex) =>
    zeroAt 0 112 (by decide)
      (LeanSVM.Writes.put BookOff.magic MAGIC_MRET.toUInt64
        (putPubkey BookOff.owner owner
          (putPubkey BookOff.percolatorProg prog
            (putPubkey BookOff.dex dex LeanSVM.Writes.nil))))

/-! ### 3. Op 1 `PlaceOrder` -/

/-- Decoded instruction fields of `PlaceOrder`. -/
structure OrderArgs where
  slot       : UInt64
  orderType  : UInt8
  makerIsBuy : UInt8
  flags      : UInt8
  ocoLink    : UInt8
  marketId   : UInt64
  limitPrice : UInt64
  trigPrice  : UInt64
  remQty     : UInt64
  expirySlot : UInt64
  paramA     : UInt64

/-- Decode `PlaceOrder` instruction data (offsets `1..54`). -/
@[inline] def orderArgsQuery {ι : Type} {l : Nat} : Query ι l OrderArgs := do
  let slot ← Query.argByteAt 1
  let orderType ← Query.argByteAt 2
  let makerIsBuy ← Query.argByteAt 3
  let flags ← Query.argByteAt 4
  let ocoLink ← Query.argByteAt 5
  let marketId ← Query.argAt 6
  let limitPrice ← Query.argAt 14
  let trigPrice ← Query.argAt 22
  let remQty ← Query.argAt 30
  let expirySlot ← Query.argAt 38
  let paramA ← Query.argAt 46
  return ⟨slot.toUInt64, orderType, makerIsBuy, flags, ocoLink, marketId, limitPrice, trigPrice, remQty,
    expirySlot, paramA⟩

/-- Slot, order-type and per-type parameter validation. -/
@[inline] def orderParamChecks {ι : Type} {l : Nat} (a : OrderArgs) : Query ι l Unit := do
  Query.check (a.slot < MAX_ORDERS) LErr.badSlot
  Query.check (a.orderType <= OrdType.twap) LErr.badOrderType
  Query.check (a.marketId > 0 && a.remQty > 0 && a.limitPrice <= MAX_PRICE) PErr.invalidParams
  Query.branch (a.orderType == OrdType.limit)
    (Query.check (a.limitPrice > 0) PErr.invalidParams)
    (Query.branch (a.orderType == OrdType.stopLoss || a.orderType == OrdType.takeProfit)
      (Query.check (a.trigPrice > 0 && a.trigPrice <= MAX_PRICE && a.paramA <= BPS_DEN) PErr.invalidParams)
      (Query.branch (a.orderType == OrdType.trailingStop)
        (Query.check (a.trigPrice > 0 && a.trigPrice <= MAX_PRICE && a.paramA > 0 && a.paramA <= 5000)
          PErr.invalidParams)
        (Query.branch (a.orderType == OrdType.twap)
          (Query.check (a.trigPrice > 0) PErr.invalidParams)
          (Pure.pure ()))))

/-- Reciprocal OCO partner validation. Returns no value: a tuple joined across the branch has no sBPF form. -/
@[inline] def partnerChecks {ι : Type} {l : Nat} (i : ι) (a : OrderArgs) : Query ι l Unit :=
  Query.branch (a.ocoLink != OCO_NONE) (do
    let j := a.ocoLink.toUInt64
    Query.check (j < MAX_ORDERS && j != a.slot) LErr.badSlot
    let pa ← Query.byte i (slotOff j + OrdOff.active)
    let pm ← Query.word i (slotOff j + OrdOff.marketId)
    Query.check (pa != 0 && pm == a.marketId) LErr.badSlot
    let po ← Query.byte i (slotOff j + OrdOff.ocoLink)
    Query.check (po == OCO_NONE || po.toUInt64 == a.slot) LErr.badSlot)
    (Pure.pure ())

/-- Word 0 of a freshly placed order (`active, orderType, makerIsBuy, flags, ocoLink`, 3 zero bytes). -/
@[inline] def orderWord0 (orderType makerIsBuy flags ocoLink : UInt8) : UInt64 :=
  (1 : UInt64) ||| (orderType.toUInt64 <<< 8) ||| (makerIsBuy.toUInt64 <<< 16) ||| (flags.toUInt64 <<< 24) |||
    (ocoLink.toUInt64 <<< 32)

/-- Guards and reads of `PlaceOrder`, all taken from the pre-state. -/
@[inline] def placeRead : Query (Fin 2) 54 (OrderArgs × Unlink × Bool × UInt64) := do
  AccountSpec.check 1 signerSpec
  AccountSpec.check 0 bookSpec
  bookChecks 0
  Query.check (← Query.same (.account 1) (.field 0 BookOff.owner)) PErr.ownerMismatch
  let a ← orderArgsQuery
  orderParamChecks a
  partnerChecks 0 a
  let u ← unlinkQuery 0 a.slot
  return (a, u, a.ocoLink != OCO_NONE, slotOff a.ocoLink.toUInt64)

/-- Clear the slot (unlinking its old partner) and write the new order words. -/
@[inline] def orderWrites (a : OrderArgs) (u : Unlink) : LeanSVM.Writes :=
  let op := slotOff a.slot
  let w0 := orderWord0 a.orderType (if a.makerIsBuy != 0 then 1 else 0) (a.flags &&& 0x1F) a.ocoLink
  clearSlotWrites u a.slot
    (LeanSVM.Writes.put op w0
      (LeanSVM.Writes.put (op + OrdOff.marketId) a.marketId
        (LeanSVM.Writes.put (op + OrdOff.limitPrice) a.limitPrice
          (LeanSVM.Writes.put (op + OrdOff.triggerPrice) a.trigPrice
            (LeanSVM.Writes.put (op + OrdOff.remainingQty) a.remQty
              (LeanSVM.Writes.put (op + OrdOff.expirySlot) a.expirySlot
                (LeanSVM.Writes.put (op + OrdOff.paramA) a.paramA
                  (LeanSVM.Writes.put (op + OrdOff.lastFillSlot) 0 LeanSVM.Writes.nil))))))))

/-- Write stage. Returns whether to back-link, the partner word offset and the new slot. -/
@[inline] def placePrefix (p : Query.Cursor (Fin 2)) : SolanaM (Bool × UInt64 × UInt8) := do
  SolanaM.require (p.ix.len >= 54) Err.invalidInstructionData
  let (a, u, link, pOff) ← placeRead.run p
  (orderWrites a u).emit (AccountView.dataPtr (p.slot 0)) (Pure.pure ())
  return (link, pOff, a.slot.toUInt8)

/-- Op 1: accounts `0 ctx (W)`, `1 owner (S)`. The post-stage writes the partner's back-link. -/
@[inline] def placeOrderHandler :
    VerifiedPostStage (Fin 2) 0 (Bool × UInt64 × UInt8) UInt64 UInt64 :=
  VerifiedPostStageN.mk1 placePrefix 0
    (read := fun (link, pOff, _) => Query.branch link (Query.word 0 pOff) (Pure.pure 0))
    (compute := fun _ w _ => Pure.pure w)
    (fields := fun (link, pOff, slot) _ _ w =>
      whenWrites link (LeanSVM.Writes.nil.put pOff (patchWordU8 w OrdOff.ocoLink slot)))

/-! ### 4. Ops 3 and 4 `CancelOrder`, `CancelAll` -/

/-- Op 3: accounts `0 ctx (W)`, `1 owner (S)`. -/
@[inline] def cancelOrderHandler : VerifiedHandlerEv (Fin 2) 2 (UInt64 × Unlink) (UInt64 × Unlink) where
  target := 0
  specs := [(1, signerSpec), (0, bookSpec)]
  read := do
    bookChecks 0
    Query.check (← Query.same (.account 1) (.field 0 BookOff.owner)) PErr.ownerMismatch
    let slot := (← Query.argByteAt 1).toUInt64
    Query.check (slot < MAX_ORDERS) LErr.badSlot
    let u ← unlinkQuery 0 slot
    return (slot, u)
  compute := fun r _ => Pure.pure r
  fields := fun _ _ (slot, u) => clearSlotWrites u slot LeanSVM.Writes.nil

/-- Op 4: accounts `0 ctx (W)`, `1 owner (S)`. Zeroes all eight slots at once. -/
@[inline] def cancelAllHandler : VerifiedHandlerEv (Fin 2) 0 Unit Unit where
  target := 0
  specs := [(1, signerSpec), (0, bookSpec)]
  read := do
    bookChecks 0
    Query.check (← Query.same (.account 1) (.field 0 BookOff.owner)) PErr.ownerMismatch
  compute := fun r _ => Pure.pure r
  fields := fun _ _ _ => zeroAt BookOff.ordersBase 80 (by decide) LeanSVM.Writes.nil

/-! ### 5. Op 5 `CrankTrailing` -/

/-- Guards on `ctx`, the pinned `Market`, and the market's freshness at the current clock. -/
@[inline] def crankPrefix (p : Query.Cursor (Fin 2)) : SolanaM Unit := do
  let ctx := p.slot 0
  let mkt := p.slot 1
  SolanaM.require (p.ix.len >= 2) Err.invalidInstructionData
  SolanaM.require (← AccountView.isWritable ctx) Err.invalidAccountData
  SolanaM.require (← pubkeyEq (AccountView.ownerPtr ctx) p.pid) Err.illegalOwner
  SolanaM.require ((← AccountView.dataLen ctx) == BookOff.size) Err.invalidAccountData
  let d := AccountView.dataPtr ctx
  SolanaM.require ((← loadU32 d BookOff.magic) == MAGIC_MRET) PErr.invalidMagic
  SolanaM.require (← pubkeyEq (AccountView.ownerPtr mkt) (d + BookOff.percolatorProg)) LErr.badMarket
  SolanaM.require ((← AccountView.dataLen mkt) == MktOff.size) LErr.badMarket
  let mData := AccountView.dataPtr mkt
  SolanaM.require ((← loadU32 mData MktOff.magic) == MAGIC_MARKET) LErr.badMarket
  SolanaM.require (← pubkeyEq (mData + MktOff.dex) (d + BookOff.dex)) LErr.badMarket
  SolanaM.require ((← loadU8 mData MktOff.status) == STATUS_ACTIVE) PErr.invalidStatus
  let lastOrac ← loadU64 mData MktOff.lastOracleSlot
  let maxStale ← loadU64 mData MktOff.maxStaleness
  let curSlot ← getClockSlot
  SolanaM.require (curSlot >= lastOrac && curSlot - lastOrac <= maxStale) PErr.oracleStale

/-- Op 5: accounts `0 ctx (W)`, `1 mkt`. Ratchets an untriggered trailing-stop watermark. -/
@[inline] def crankTrailingHandler :
    VerifiedPostStage (Fin 2) 0 Unit (Bool × UInt64 × UInt64) (Bool × UInt64 × UInt64) :=
  VerifiedPostStageN.mk1 crankPrefix 0
    (read := fun _ => do
      let slot := (← Query.argByteAt 1).toUInt64
      Query.check (slot < MAX_ORDERS) LErr.badSlot
      let op := slotOff slot
      let active ← Query.byte 0 (op + OrdOff.active)
      let orderType ← Query.byte 0 (op + OrdOff.orderType)
      Query.check (active != 0 && orderType == OrdType.trailingStop) LErr.badOrderType
      let mid ← Query.word 0 (op + OrdOff.marketId)
      let mktId ← Query.word 1 MktOff.marketId
      Query.check (mid == mktId) LErr.badMarket
      let flags ← Query.byte 0 (op + OrdOff.flags)
      Query.check ((flags &&& OrdFlag.triggered) == 0) LErr.badOrderType
      let markP ← Query.word 1 MktOff.markPrice
      let oldWm ← Query.word 0 (op + OrdOff.triggerPrice)
      let makerIsBuy ← Query.byte 0 (op + OrdOff.makerIsBuy)
      let ratchet : Bool := if makerIsBuy != 0 then markP < oldWm else markP > oldWm
      return (ratchet, op + OrdOff.triggerPrice, markP))
    (compute := fun _ r _ => Pure.pure r)
    (fields := fun _ _ _ (ratchet, off, markP) => whenWrites ratchet (LeanSVM.Writes.nil.put off markP))

/-! ### 6. Op 2 `FillOrders` -/

/-- Book, bound-portfolio and instructions-sysvar authentication, then the batch fill loop.
    Returns `reqSeq` for the header post-stage. -/
@[inline] def fillPrefix (p : Query.Cursor (Fin 3)) : SolanaM UInt64 := do
  let ctx := p.slot 0
  let sysvarIx := p.slot 1
  let lpPfl := p.slot 2
  SolanaM.require (p.ix.len >= 80) Err.invalidInstructionData
  SolanaM.require (← AccountView.isWritable ctx) Err.invalidAccountData
  SolanaM.require (← pubkeyEq (AccountView.ownerPtr ctx) p.pid) Err.illegalOwner
  SolanaM.require ((← AccountView.dataLen ctx) == BookOff.size) Err.invalidAccountData
  let d := AccountView.dataPtr ctx
  SolanaM.require ((← loadU32 d BookOff.magic) == MAGIC_MRET) PErr.invalidMagic
  SolanaM.require ((← loadU8 d BookOff.paused) == 0) LErr.paused
  SolanaM.require (← pubkeyEq (AccountView.ownerPtr lpPfl) (d + BookOff.percolatorProg)) LErr.wrongCaller
  SolanaM.require ((← AccountView.dataLen lpPfl) == PflOff.size) Err.invalidAccountData
  let fData := AccountView.dataPtr lpPfl
  SolanaM.require ((← loadU32 fData PflOff.magic) == MAGIC_PORTFOLIO) PErr.invalidMagic
  SolanaM.require (← pubkeyEq (fData + PflOff.dex) (d + BookOff.dex)) PErr.dexMismatch
  SolanaM.require (← pubkeyEq (fData + PflOff.owner) (d + BookOff.owner)) PErr.ownerMismatch
  SolanaM.require (← pubkeyEq (fData + PflOff.matcherCtx) (AccountView.keyPtr ctx)) LErr.wrongCaller
  checkCallerIsPercolatorTradeWithMatcher ctx sysvarIx lpPfl (d + BookOff.percolatorProg) (d + BookOff.dex)
  let k := (← loadU8 p.ix.ptr 1).toUInt64
  SolanaM.require (k >= 1 && k <= MAX_LEGS && p.ix.len >= 32 + k * 48) Err.invalidInstructionData
  let curSlot ← loadU64 p.ix.ptr 16
  let reqSeq ← loadU64 p.ix.ptr 24
  fillBatchOffersLoop d p.ix.ptr curSlot 0 k
  return reqSeq

/-- Op 2: accounts `0 ctx (W)`, `1 Sysvar1nstructions`, `2 lpPfl`. Stamps the `MRET` header. -/
@[inline] def fillOrdersHandler : VerifiedPostStage (Fin 3) 0 UInt64 Unit Unit :=
  VerifiedPostStageN.mk1 fillPrefix 0
    (read := fun _ => Pure.pure ())
    (compute := fun _ r _ => Pure.pure r)
    (fields := fun reqSeq _ _ _ =>
      LeanSVM.Writes.put BookOff.magic MAGIC_MRET.toUInt64 (LeanSVM.Writes.put BookOff.seq reqSeq LeanSVM.Writes.nil))

end Percolator.LimitMatcher.Dsl
