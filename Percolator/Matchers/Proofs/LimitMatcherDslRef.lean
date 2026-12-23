import Percolator.LimitMatcher

/-!
# Percolator.Matchers.Proofs.LimitMatcherDslRef

Reference semantics: the six hand-written handlers of `Percolator.LimitMatcher` exactly as they
were before the port onto `Impl/LimitMatcherDsl`. `LimitMatcherDslEq` proves each DSL-backed
handler equal to its reference here. Nothing in this file is compiled into the program.
-/
set_option autoImplicit false

namespace Percolator.LimitMatcher.Ref

open LeanSVM LeanSVM.Input LeanSVM.Math LeanSVM.CPI Percolator Percolator.LimitMatcher

/-- Op 0 (`InitBook`): Initialize an 896-byte 8-slot `LimitBookCtx` (`magic == 0`,
    pins `owner`, `percolatorProg`, and `dex`).
    Accounts: `0. ctx (W, S)`, `1. owner (S)`, `2. percolatorProg`,
    `3. dex` (valid `Percolator` `Dex` account). Ix data (1B): `[0]`. -/
def handleInitBook (input : Ptr) : SolanaM Unit := do
  let (ctx, owner, percProg, dex, _, progId) ← parseStrict4 input PErr.aliasedAccounts
  -- #56 #14b: `ctx` must co-sign so a front-runner cannot hijack it between `CreateAccount` and `InitBook`.
  SolanaM.require (← AccountView.isSigner ctx) Err.missingRequiredSignature
  SolanaM.require (← AccountView.isSigner owner) Err.missingRequiredSignature
  SolanaM.require (← AccountView.isWritable ctx) Err.invalidAccountData
  SolanaM.require (← pubkeyEq (AccountView.ownerPtr ctx) progId) Err.illegalOwner
  SolanaM.require ((← AccountView.lamports ctx) != 0) Err.accountNotRentExempt
  SolanaM.require ((← AccountView.dataLen ctx) == BookOff.size) Err.invalidAccountData
  let d := AccountView.dataPtr ctx
  SolanaM.require ((← loadU32 d BookOff.magic) == 0) Err.accountAlreadyInitialized
  -- Validate genuine `Dex` owned by `percProg` (`MAGIC_DEX`, exact `DexOff.size`)!
  SolanaM.require (← pubkeyEq (AccountView.ownerPtr dex) (AccountView.keyPtr percProg)) LErr.badMarket
  SolanaM.require ((← AccountView.dataLen dex) == DexOff.size) LErr.badMarket
  SolanaM.require ((← loadU32 (AccountView.dataPtr dex) DexOff.magic) == MAGIC_DEX) LErr.badMarket
  zeroWords d 0 (BookOff.size >>> 3)
  storeU32 d BookOff.magic  MAGIC_MRET
  storeU32 d BookOff.status 0
  pubkeyCopy (d + BookOff.owner)          (AccountView.keyPtr owner)
  pubkeyCopy (d + BookOff.percolatorProg) (AccountView.keyPtr percProg)
  pubkeyCopy (d + BookOff.dex)            (AccountView.keyPtr dex)

/-- Op 1 (`PlaceOrder`): Owner writes/replaces an order in slot `slotIdx ∈ 0..7`.
    Accounts: `0. ctx (W)`, `1. owner (S)`.
    Ix data (54B):
      `[1:u8, slotIdx:u8, orderType:u8, makerIsBuy:u8, flags:u8, ocoLink:u8,
        marketId:u64, limitPrice:u64, triggerPrice:u64, remainingQty:u64, expirySlot:u64, paramA:u64]`. -/
def handlePlaceOrder (input : Ptr) : SolanaM Unit := do
  let (ctx, owner, ix, progId) ← parseStrict2 input PErr.aliasedAccounts
  SolanaM.require (ix.len >= 54) Err.invalidInstructionData
  SolanaM.require (← AccountView.isSigner owner) Err.missingRequiredSignature
  SolanaM.require (← AccountView.isWritable ctx) Err.invalidAccountData
  SolanaM.require (← pubkeyEq (AccountView.ownerPtr ctx) progId) Err.illegalOwner
  SolanaM.require ((← AccountView.lamports ctx) != 0) Err.accountNotRentExempt
  SolanaM.require ((← AccountView.dataLen ctx) == BookOff.size) Err.invalidAccountData
  let d := AccountView.dataPtr ctx
  SolanaM.require ((← loadU32 d BookOff.magic) == MAGIC_MRET) PErr.invalidMagic
  SolanaM.require (← pubkeyEq (AccountView.keyPtr owner) (d + BookOff.owner)) PErr.ownerMismatch

  let slotIdx    := (← loadU8 ix.ptr 1).toUInt64
  let orderType  ← loadU8  ix.ptr 2
  let makerIsBuy ← loadU8  ix.ptr 3
  let flags      ← loadU8  ix.ptr 4
  let ocoLink    ← loadU8  ix.ptr 5
  let marketId   ← loadU64 ix.ptr 6
  let limitPrice ← loadU64 ix.ptr 14
  let trigPrice  ← loadU64 ix.ptr 22
  let remQty     ← loadU64 ix.ptr 30
  let expirySlot ← loadU64 ix.ptr 38
  let paramA     ← loadU64 ix.ptr 46

  SolanaM.require (slotIdx < MAX_ORDERS) LErr.badSlot
  SolanaM.require (orderType <= OrdType.twap) LErr.badOrderType
  SolanaM.require (marketId > 0 && remQty > 0 && limitPrice <= MAX_PRICE) PErr.invalidParams
  if orderType == OrdType.limit then
    SolanaM.require (limitPrice > 0) PErr.invalidParams
  else if orderType == OrdType.stopLoss || orderType == OrdType.takeProfit then
    SolanaM.require (trigPrice > 0 && trigPrice <= MAX_PRICE && paramA <= BPS_DEN) PErr.invalidParams
  else if orderType == OrdType.trailingStop then
    SolanaM.require (trigPrice > 0 && trigPrice <= MAX_PRICE && paramA > 0 && paramA <= 5000) PErr.invalidParams
  else if orderType == OrdType.twap then
    SolanaM.require (trigPrice > 0) PErr.invalidParams
  if ocoLink != OCO_NONE then
    let ocoU64 := ocoLink.toUInt64
    SolanaM.require (ocoU64 < MAX_ORDERS && ocoU64 != slotIdx) LErr.badSlot
    -- Reciprocal OCO pair validation: partner slot MUST already be active on the exact same
    -- `marketId` and NOT linked to a third slot (`pOco == OCO_NONE || pOco == slotIdx`)!
    let pPtr := orderPtrAt d ocoU64
    SolanaM.require ((← loadU8 pPtr OrdOff.active) != 0 &&
                     (← loadU64 pPtr OrdOff.marketId) == marketId) LErr.badSlot
    let pOco ← loadU8 pPtr OrdOff.ocoLink
    SolanaM.require (pOco == OCO_NONE || pOco.toUInt64 == slotIdx) LErr.badSlot

  clearOrderSlot d slotIdx
  let op := orderPtrAt d slotIdx
  storeU8  op OrdOff.active       1
  storeU8  op OrdOff.orderType    orderType
  storeU8  op OrdOff.makerIsBuy   (if makerIsBuy != 0 then 1 else 0)
  storeU8  op OrdOff.flags        (flags &&& 0x1F)
  storeU8  op OrdOff.ocoLink      ocoLink
  storeU64 op OrdOff.marketId     marketId
  storeU64 op OrdOff.limitPrice   limitPrice
  storeU64 op OrdOff.triggerPrice trigPrice
  storeU64 op OrdOff.remainingQty remQty
  storeU64 op OrdOff.expirySlot   expirySlot
  storeU64 op OrdOff.paramA       paramA
  storeU64 op OrdOff.lastFillSlot 0
  if ocoLink != OCO_NONE then
    storeU8 (orderPtrAt d ocoLink.toUInt64) OrdOff.ocoLink slotIdx.toUInt8

/-- Op 2 (`FillOrders`): Invoked ONLY via `Percolator::TradeWithMatcher` (`[ctx, SysvarInstructions, lpPfl]`).
    Verifies BOTH `SysvarInstructions` top-level caller AND `lpPfl.owner == ctx.owner` so no third party
    can bind their own portfolio to `ctx` and grief-drain another user's resting orders! -/
def handleFillOrders (input : Ptr) : SolanaM Unit := do
  let (ctx, sysvarIx, lpPfl, ix, progId) ← parseStrict3 input PErr.aliasedAccounts
  SolanaM.require (ix.len >= 80) Err.invalidInstructionData
  SolanaM.require (← AccountView.isWritable ctx) Err.invalidAccountData
  SolanaM.require (← pubkeyEq (AccountView.ownerPtr ctx) progId) Err.illegalOwner
  SolanaM.require ((← AccountView.dataLen ctx) == BookOff.size) Err.invalidAccountData
  let d := AccountView.dataPtr ctx
  SolanaM.require ((← loadU32 d BookOff.magic) == MAGIC_MRET) PErr.invalidMagic
  SolanaM.require ((← loadU8 d BookOff.paused) == 0) LErr.paused

  -- Authenticate `lpPfl` owned by `ctx.percolatorProg` on `ctx.dex`, owned by `ctx.owner`, bound to `ctx`!
  SolanaM.require (← pubkeyEq (AccountView.ownerPtr lpPfl) (d + BookOff.percolatorProg)) LErr.wrongCaller
  SolanaM.require ((← AccountView.dataLen lpPfl) == PflOff.size) Err.invalidAccountData
  let fData := AccountView.dataPtr lpPfl
  SolanaM.require ((← loadU32 fData PflOff.magic) == MAGIC_PORTFOLIO) PErr.invalidMagic
  SolanaM.require (← pubkeyEq (fData + PflOff.dex) (d + BookOff.dex)) PErr.dexMismatch
  SolanaM.require (← pubkeyEq (fData + PflOff.owner) (d + BookOff.owner)) PErr.ownerMismatch
  SolanaM.require (← pubkeyEq (fData + PflOff.matcherCtx) (AccountView.keyPtr ctx)) LErr.wrongCaller

  checkCallerIsPercolatorTradeWithMatcher ctx sysvarIx lpPfl (d + BookOff.percolatorProg) (d + BookOff.dex)

  let k := (← loadU8 ix.ptr 1).toUInt64
  SolanaM.require (k >= 1 && k <= MAX_LEGS && ix.len >= 32 + k * 48) Err.invalidInstructionData
  let curSlot ← loadU64 ix.ptr 16
  let reqSeq  ← loadU64 ix.ptr 24

  fillBatchOffersLoop d ix.ptr curSlot 0 k
  storeU32 d BookOff.magic  MAGIC_MRET
  storeU32 d BookOff.status 0
  storeU64 d BookOff.seq    reqSeq

/-- Op 3 (`CancelOrder`): Owner cancels slot `slotIdx` (and optionally pauses/unpauses book).
    Accounts: `0. ctx (W)`, `1. owner (S)`. Ix data (2B): `[3:u8, slotIdx:u8]`. -/
def handleCancelOrder (input : Ptr) : SolanaM Unit := do
  let (ctx, owner, ix, progId) ← parseStrict2 input PErr.aliasedAccounts
  SolanaM.require (ix.len >= 2) Err.invalidInstructionData
  SolanaM.require (← AccountView.isSigner owner) Err.missingRequiredSignature
  SolanaM.require (← AccountView.isWritable ctx) Err.invalidAccountData
  SolanaM.require (← pubkeyEq (AccountView.ownerPtr ctx) progId) Err.illegalOwner
  SolanaM.require ((← AccountView.lamports ctx) != 0) Err.accountNotRentExempt
  SolanaM.require ((← AccountView.dataLen ctx) == BookOff.size) Err.invalidAccountData
  let d := AccountView.dataPtr ctx
  SolanaM.require ((← loadU32 d BookOff.magic) == MAGIC_MRET) PErr.invalidMagic
  SolanaM.require (← pubkeyEq (AccountView.keyPtr owner) (d + BookOff.owner)) PErr.ownerMismatch
  let slotIdx := (← loadU8 ix.ptr 1).toUInt64
  SolanaM.require (slotIdx < MAX_ORDERS) LErr.badSlot
  clearOrderSlot d slotIdx

/-- Op 4 (`CancelAll`): Owner cancels ALL 8 slots atomically in 1 tx!
    Accounts: `0. ctx (W)`, `1. owner (S)`. Ix data (1B): `[4:u8]`. -/
def handleCancelAll (input : Ptr) : SolanaM Unit := do
  let (ctx, owner, _, progId) ← parseStrict2 input PErr.aliasedAccounts
  SolanaM.require (← AccountView.isSigner owner) Err.missingRequiredSignature
  SolanaM.require (← AccountView.isWritable ctx) Err.invalidAccountData
  SolanaM.require (← pubkeyEq (AccountView.ownerPtr ctx) progId) Err.illegalOwner
  SolanaM.require ((← AccountView.lamports ctx) != 0) Err.accountNotRentExempt
  SolanaM.require ((← AccountView.dataLen ctx) == BookOff.size) Err.invalidAccountData
  let d := AccountView.dataPtr ctx
  SolanaM.require ((← loadU32 d BookOff.magic) == MAGIC_MRET) PErr.invalidMagic
  SolanaM.require (← pubkeyEq (AccountView.keyPtr owner) (d + BookOff.owner)) PErr.ownerMismatch
  clearAllOrdersLoop d 0

/-- Op 5 (`CrankTrailing`): Permissionless trailing-stop watermark ratchet from live `Percolator` `Market`!
    Accounts: `0. ctx (W)`, `1. mkt (R, owned by ctx.percolatorProg, MAGIC_MARKET)`.
    Ix data (2B): `[5:u8, slotIdx:u8]`. -/
def handleCrankTrailing (input : Ptr) : SolanaM Unit := do
  let (ctx, mkt, ix, progId) ← parseStrict2 input PErr.aliasedAccounts
  SolanaM.require (ix.len >= 2) Err.invalidInstructionData
  SolanaM.require (← AccountView.isWritable ctx) Err.invalidAccountData
  SolanaM.require (← pubkeyEq (AccountView.ownerPtr ctx) progId) Err.illegalOwner
  SolanaM.require ((← AccountView.dataLen ctx) == BookOff.size) Err.invalidAccountData
  let d := AccountView.dataPtr ctx
  SolanaM.require ((← loadU32 d BookOff.magic) == MAGIC_MRET) PErr.invalidMagic
  -- Verify `mkt` is a genuine `Percolator` Market account belonging to this book's pinned `dex`!
  SolanaM.require (← pubkeyEq (AccountView.ownerPtr mkt) (d + BookOff.percolatorProg)) LErr.badMarket
  SolanaM.require ((← AccountView.dataLen mkt) == MktOff.size) LErr.badMarket
  let mData := AccountView.dataPtr mkt
  SolanaM.require ((← loadU32 mData MktOff.magic) == MAGIC_MARKET) LErr.badMarket
  SolanaM.require (← pubkeyEq (mData + MktOff.dex) (d + BookOff.dex)) LErr.badMarket
  -- F6: never ratchet off a resolved / wind-down (stale) mark.
  SolanaM.require ((← loadU8 mData MktOff.status) == STATUS_ACTIVE) PErr.invalidStatus
  -- #56 #8b: never ratchet off a stale active mark either (`curSlot - lastOracleSlot <= maxStaleness`).
  let lastOrac ← loadU64 mData MktOff.lastOracleSlot
  let maxStale ← loadU64 mData MktOff.maxStaleness
  let curSlot  ← getClockSlot
  SolanaM.require (curSlot >= lastOrac && curSlot - lastOrac <= maxStale) PErr.oracleStale

  let slotIdx := (← loadU8 ix.ptr 1).toUInt64
  SolanaM.require (slotIdx < MAX_ORDERS) LErr.badSlot
  let op := orderPtrAt d slotIdx
  SolanaM.require ((← loadU8 op OrdOff.active) != 0 && (← loadU8 op OrdOff.orderType) == OrdType.trailingStop)
    LErr.badOrderType
  SolanaM.require ((← loadU64 op OrdOff.marketId) == (← loadU64 mData MktOff.marketId)) LErr.badMarket

  -- A latched (partially filled) trailing stop keeps its watermark frozen.
  SolanaM.require (((← loadU8 op OrdOff.flags) &&& OrdFlag.triggered) == 0) LErr.badOrderType
  let markP ← loadU64 mData MktOff.markPrice
  let oldWm ← loadU64 op OrdOff.triggerPrice
  let makerIsBuy := (← loadU8 op OrdOff.makerIsBuy) != 0
  if makerIsBuy then
    if markP < oldWm then storeU64 op OrdOff.triggerPrice markP
  else
    if markP > oldWm then storeU64 op OrdOff.triggerPrice markP
end Percolator.LimitMatcher.Ref
