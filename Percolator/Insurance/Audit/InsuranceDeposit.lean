import Percolator.Insurance.Audit.InsuranceCpi

/-! Promises of Op 1 `Deposit`, and of a failed call to any opcode. -/

namespace Percolator.Insurance.Audit
open LeanSVM LeanSVM.Verify LeanSVM.Verify.ConstructiveChainAuto
open Percolator Percolator.InsuranceModule

/-- A call to another program: which program, the bytes sent, and each account as `(key, writable, signer)`. -/
structure Call where
  program : Pubkey
  data : List UInt8
  accounts : List (Pubkey × Bool × Bool)

/-- The calls a finished run made, in order. The runtime records a call only when the callee accepted it. -/
def callsOf (post : SvmState) : List Call := post.cpiTrace.map fun inv =>
  { program := readPubkey post inv.progKeyPtr
    data := memReadBytes post.mem inv.dataPtr inv.dataLen.toNat
    accounts := (decodeCpiMetas post.mem inv.metasPtr inv.metasLen.toNat).map fun m =>
      (readPubkey post m.pubkeyPtr, m.isWritable, m.isSigner) }

/-- A deposit succeeds only if the owner signed, the market is the pool's own and active, and an insurance pool's
    cash is not fronted. It mints the pro-rata shares, rounded down, into a receipt of that owner: rounding never
    dilutes the other holders (`subsequent_deposit_zero_dilution`). The cooldown restarts, also for shares the
    receipt already held, and a queued withdrawal stays as it was. -/
def DepositMintsProRata : Prop :=
  ∀ c pid ms sg ix cpi, AgaveTxBounds c ms sg ix → InsLive c ms → 0 < ix.size → byteArrayRead ix 0 = 1 →
    insCpiOk c pid ms sg ix cpi = true →
    ∃ pool receipt owner dex mkt src mint vault tok core rest minted newTotal,
      ms = pool :: receipt :: owner :: dex :: mkt :: src :: mint :: vault :: tok :: core :: rest ∧ 17 ≤ ix.size ∧
      let amount := (byteArrayReadU64 ix 1).toNat
      let p := InsPoolView.readBytes (c.acctOrEmpty pool.key).data
      let r := InsReceiptView.readBytes (c.acctOrEmpty receipt.key).data
      let m := Market.readBytes (c.acctOrEmpty mkt.key).data
      let cash := (if p.kind = 0 then m.insurance else m.buffer).toNat
      let post := runInsCpi c pid ms sg ix cpi
      let shares := r.shares + minted
      owner.key ∈ sg ∧ PoolBound c pid pool.key core.key dex.key mkt.key mint.key ∧
      (tok.key = splTokenProgId ∨ tok.key = splToken2022ProgId) ∧
      insMktMatchesPool c pool.key mkt.key = true ∧ m.status = STATUS_ACTIVE ∧ (p.kind = 0 → m.insFronted = 0) ∧
      (c.acctOrEmpty receipt.key).owner = pid ∧ (c.acctOrEmpty receipt.key).data.size = InsRecOff.size.toNat ∧
      (if r.magic = 0 then receipt.key ∈ sg ∧ r.shares = 0 ∧ r.pending = 0 ∧ r.unlock = 0 ∧ r.requestSlot = 0 ∧
          r.exitCap = 0
        else RecBound c pid receipt.key pool.key owner.key) ∧
      0 < minted ∧ byteArrayReadU64 ix 9 ≤ minted ∧
      (if p.totalShares = 0 then amount = minted.toNat + DEAD_INS_SHARES.toNat ∧ newTotal.toNat = cash + amount
        else 0 < cash ∧ minted.toNat = amount * p.totalShares.toNat / cash ∧
          newTotal.toNat = p.totalShares.toNat + minted.toNat) ∧
      shares.toNat = r.shares.toNat + minted.toNat ∧
      InsPoolView.readBytes (post.acctOrEmpty pool.key).data = { p with totalShares := newTotal } ∧
      InsReceiptView.readBytes (post.acctOrEmpty receipt.key).data =
        { r with magic := MAGIC_INS_RECPT, pool := pool.key, owner := owner.key, shares := shares
                 depositSlot := c.slot, startSlot := c.slot
                 minShares := if r.shares = 0 then shares else min r.minShares shares }

/-- Shares are backed: a successful deposit made exactly one call. It went to the pool's own Core program, which
    accepted it, and it deposits exactly `amount` from the source account into the vault, for this pool's
    market, with the owner's signature. -/
def DepositPaysCore : Prop :=
  ∀ c pid ms sg ix cpi post, AgaveTxBounds c ms sg ix → 0 < ix.size → byteArrayRead ix 0 = 1 →
    dispatch ACC_MEM_LO (serializeTxWithCpi c ms sg ix pid cpi) = .ok () post →
    ∃ pool receipt owner dex mkt src mint vault tok core rest,
      ms = pool :: receipt :: owner :: dex :: mkt :: src :: mint :: vault :: tok :: core :: rest ∧
      let p := InsPoolView.readBytes (c.acctOrEmpty pool.key).data
      p.core = core.key ∧ p.dex = dex.key ∧ p.market = mkt.key ∧ p.quoteMint = mint.key ∧ owner.key ∈ sg ∧
      src.key ≠ vault.key ∧
      callsOf post = [{
        program := core.key
        data := poolDepositOp p.kind :: u64ToLeBytes (byteArrayReadU64 ix 1)
        accounts := [(dex.key, true, false), (mkt.key, true, false), (owner.key, false, true),
          (src.key, true, false), (mint.key, false, false), (vault.key, true, false), (tok.key, false, false)] }]

/-- A failed call, to any opcode, changes no account. -/
def FailedCallChangesNothing : Prop :=
  ∀ c pid ms sg ix cpi, insCpiOk c pid ms sg ix cpi = false → (runInsCpi c pid ms sg ix cpi).accts = c.accts

/-- The pool's total is `locked` plus the shares of exactly the receipts that exist. -/
def TotalIs (c : Chain) (pid pool : Pubkey) (locked : Nat) : Prop :=
  ∃ receipts : List Pubkey, receipts.Nodup ∧ (∀ k, k ∈ receipts ↔ isInsReceipt c pid pool k = true) ∧
    (InsPoolView.readBytes (c.acctOrEmpty pool).data).totalShares.toNat = locked + liveReceiptSum c pid pool receipts

/-- NOT PROVED, waits for lean-svm#185, which supplies `Transaction`: one whole transaction.
    After every transaction the pool's total is the locked shares plus the shares of all existing receipts.
    The locked shares are fixed by the first deposit: 1000, plus one for each unit of cash that was already there
    (the new total is cash + amount, the receipt gets amount - 1000). Nobody holds them, and they never change. -/
def TotalIsLockedPlusReceipts (Transaction : Pubkey → Chain → Chain → Prop) : Prop :=
  ∀ c c' pid pool locked, TotalIs c pid pool locked → Transaction pid c c' →
    ∃ locked', TotalIs c' pid pool locked' ∧
      (locked' = locked ∨ (InsPoolView.readBytes (c.acctOrEmpty pool).data).totalShares = 0 ∧ 1000 ≤ locked')

/-- A normal deposit into a pool with shares works. The same deposit with the vault as its own source is refused:
    otherwise it would look like a payment without one. -/
def DepositNV : Prop :=
  ∃ c pid pool receipt owner dex mkt src mint vault core cpi,
    let good := depositMetas pool receipt owner dex mkt src mint vault splTokenProgId core
    let bad := depositMetas pool receipt owner dex mkt vault mint vault splTokenProgId core
    let ix := depositIxMin 1000 1
    AgaveTxBounds c good [owner] ix ∧ InsLive c good ∧ AgaveTxBounds c bad [owner] ix ∧
    (InsPoolView.readBytes (c.acctOrEmpty pool).data).totalShares ≠ 0 ∧
    insCpiOk c pid good [owner] ix cpi = true ∧ insCpiOk c pid bad [owner] ix cpi = false

/-- Every proved promise about the opcodes that call Core, and about a failed call to any opcode. -/
@[irreducible] def InsuranceCpiPromises : Prop :=
  DepositMintsProRata ∧ DepositPaysCore ∧ FailedCallChangesNothing ∧ WithdrawCashOnlyAndBounds ∧
  WithdrawRejectsInvalidCall ∧ WithdrawLive ∧ DelayedExitLive ∧ DispatchRejectsUnknownOpcode ∧
  InsOwnedTypedGenesis ∧ ShareLedgerGenesis ∧ OwnerOnlyReceiptFrame ∧ DepositNV ∧
  WithdrawCashOnlyAndBoundsNV ∧ WithdrawRejectsInvalidCallNV ∧ WithdrawLiveNV ∧ DelayedExitLiveNV ∧
  DispatchRejectsUnknownOpcodeNV ∧ InsOwnedTypedGenesisNV ∧ ShareLedgerGenesisNV ∧ OwnerOnlyReceiptFrameNV

theorem failedCallChangesNothing : FailedCallChangesNothing := by
  intro c pid ms sg ix cpi h
  unfold insCpiOk HandlerContract.Contract.succeeded at h
  unfold runInsCpi executeChainTxnWithCpi
  split at h
  · cases h
  · next hE => simp only [hE]

end Percolator.Insurance.Audit
