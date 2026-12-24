import Percolator.Insurance.Audit.InsuranceCancel
import Percolator.Insurance.Audit.InsuranceWithdraw
import Percolator.Insurance.Proofs.Records
import LeanSVM.Verify.TransactionStepFacts
import LeanSVM.Verify.DslPostStage
import Percolator.Insurance.Proofs.DepositRun
import Percolator.Insurance.Proofs.CancelPromises
import Percolator.Insurance.Proofs.WithdrawRealCore
import Percolator.Insurance.Proofs.RequestPromises
set_option autoImplicit false

/-
The old statements about an LP's `Withdraw` (main at e2d03e89), from the pages alone. One file that stands alone: it
takes the place of `wip-w272/derive/OldCall.lean`, `OldWithdraw.lean` and `DeriveWithdraw.lean`. The words of the old
statements are copied, read in the receipt's layout of today: the slot of a request is gone
(`7cae7799`, nobody read it).
Other differences are said at each statement: a payout of 0 is refused (decision 5), 9 bytes of data are refused, the
called program obeys Solana's rules, and what the market holds afterwards needs the real Core.

WithdrawCashOnlyAndBounds: weaker: cash_only_and_bounds
WithdrawRejectsInvalidCall: rejects_invalid_call
WithdrawLive: weaker: live
DelayedExitLive: weaker: delayed_exit_live; the limit of the request is what `Request.IsQueued` says
compiled_withdraw_exact_payout: weaker: asks_for_the_payout; the market falls by the payout with the real Core only
tx_withdraw_exact_payout: weaker: as compiled_withdraw_exact_payout
compiled_buffer_pool_withdraw_cpi_op25: weaker: asks_for_the_payout (op 25), is_a_pool_step (real Core),
  cash_only_and_bounds (the timer gate), kinds_differ (the two tags)
tx_insWithdraw_refines_insPoolStep: weaker: is_a_pool_step, with the real Core
-/

namespace Percolator.Insurance.Audit
open LeanSVM LeanSVM.Verify LeanSVM.Verify.ConstructiveChainAuto
open LeanSVM.Verify.HandlerContract
open Percolator Percolator.InsuranceModule

/-! ### The words of the old statements, as they were at e2d03e89 -/

def MAGIC_INS_POOL : UInt32 := 0x50534E49
def MAGIC_INS_RECPT : UInt32 := 0x52534E49
def InsPoolOff.size : UInt64 := 168
def InsRecOff.size : UInt64 := 128

abbrev InsLive (c : Chain) (ms : List TxAccMeta) : Prop :=
  ∀ k, metaIsWritable ms k = true → ∀ a, c.accts k = some a → a.lamports ≠ 0

/-- Typed read/write view of `InsPool` (`InsPoolOff`, 168 bytes). -/
svm_struct InsPoolView where
  | magic : u32 @ 0
  | bump : u8 @ 4
  | kind : u8 @ 5
  | cooldown : u64 @ 8
  | totalShares : u64 @ 16
  | core : pubkey @ 24
  | dex : pubkey @ 56
  | market : pubkey @ 88
  | quoteMint : pubkey @ 120
  | delay : u64 @ 152
  | marketId : u64 @ 160

/-- Typed read/write view of `InsReceipt` (`InsRecOff`, 128 bytes). -/
svm_struct InsReceiptView where
  | magic : u32 @ 0
  | shares : u64 @ 8
  | pool : pubkey @ 16
  | owner : pubkey @ 48
  | depositSlot : u64 @ 80
  | pending : u64 @ 88
  | unlock : u64 @ 96
  | startSlot : u64 @ 104
  | exitCap : u64 @ 112
  | minShares : u64 @ 120

def floorMulDivNat (a b d : Nat) : Nat :=
  if d = 0 then 0 else (a * b) / d

def requestWithdrawMetas (pool receipt owner mkt : Pubkey) : List TxAccMeta :=
  [⟨pool, false⟩, ⟨receipt, true⟩, ⟨owner, false⟩, ⟨mkt, false⟩]

/-- Agave linked-callee runner (`linkedCalleeProgs := linked`, enabling `.committed` writeback for
    nested Core -> SPL Token v1 CPIs, and equal to `runInsCpi` when `linked = []`). -/
abbrev runInsCpiL (c : Chain) (pid : Pubkey) (ms : List TxAccMeta) (sg : List Pubkey) (ix : ByteArray)
    (cpi : VerifyCpiHandler) (linked : List (List UInt8)) : Chain :=
  match Percolator.InsuranceModule.dispatch ACC_MEM_LO
      { serializeTxWithCpi c ms sg ix pid cpi with linkedCalleeProgs := linked } with
  | .ok () sPost => commitTx c ms sg sPost
  | .err _ _ => c

abbrev insCpiOkL (c : Chain) (pid : Pubkey) (ms : List TxAccMeta) (sg : List Pubkey) (ix : ByteArray)
    (cpi : VerifyCpiHandler) (linked : List (List UInt8)) : Bool :=
  Contract.succeeded (Percolator.InsuranceModule.dispatch ACC_MEM_LO
    { serializeTxWithCpi c ms sg ix pid cpi with linkedCalleeProgs := linked })

/-- Compact pool/receipt validity abbrevs shared across `Deposit*`, `Withdraw*`, and `DelayedExitLive`. -/
abbrev PoolBound (c : Chain) (pid pool core dex mkt mint : Pubkey) : Prop :=
  let p0 := InsPoolView.readBytes (c.acctOrEmpty pool).data
  (c.acctOrEmpty pool).owner = pid ∧ InsPoolOff.size.toNat ≤ (c.acctOrEmpty pool).data.size ∧
  p0.magic = MAGIC_INS_POOL ∧ p0.core = core ∧ p0.dex = dex ∧ p0.market = mkt ∧ p0.quoteMint = mint

abbrev RecBound (c : Chain) (pid receipt pool owner : Pubkey) : Prop :=
  let r0 := InsReceiptView.readBytes (c.acctOrEmpty receipt).data
  (c.acctOrEmpty receipt).owner = pid ∧ (c.acctOrEmpty receipt).data.size = InsRecOff.size.toNat ∧
  r0.magic = MAGIC_INS_RECPT ∧ r0.pool = pool ∧ r0.owner = owner

def withdrawnPool (burn : UInt64) (p : InsPoolView) : InsPoolView := { p with totalShares := p.totalShares - burn }

def withdrawnReceipt (p : InsPoolView) (burn : UInt64) (r : InsReceiptView) : InsReceiptView :=
  let newSh := r.shares - burn
  let newPend := if p.delay > 0 then r.pending - burn else r.pending
  let capLim := UInt64.ofNat (floorMulDivNat burn.toNat r.exitCap.toNat r.pending.toNat)
  { r with shares := newSh, pending := newPend
           minShares := if newSh == 0 then 0 else if r.minShares <= newSh then r.minShares else newSh
           unlock := if p.delay > 0 && newPend == 0 then 0 else r.unlock
           exitCap := if p.delay > 0 then (if newPend == 0 then 0 else r.exitCap - capLim) else r.exitCap }

def depositMetas (pool receipt owner dex mkt srcTok mint vault tok core : Pubkey) : List TxAccMeta :=
  [⟨pool, true⟩, ⟨receipt, true⟩, ⟨owner, false⟩, ⟨dex, true⟩, ⟨mkt, true⟩,
   ⟨srcTok, true⟩, ⟨mint, false⟩, ⟨vault, true⟩, ⟨tok, false⟩, ⟨core, false⟩]

def withdrawMetas (pool receipt owner dex mkt dest mint vault tok core : Pubkey) : List TxAccMeta :=
  depositMetas pool receipt owner dex mkt dest mint vault tok core

end Percolator.Insurance.Audit

namespace Percolator.Insurance.Proofs.RecordRun
open LeanSVM LeanSVM.Input LeanSVM.Verify LeanSVM.Verify.HandlerContract LeanSVM.Verify.ConstructiveChainAuto
open Percolator Percolator.InsuranceModule Percolator.Insurance.Audit
variable {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey}

/-! ### Removing empty accounts at the end of the transaction -/

private theorem reaped_go (all : List TxAccMeta) (specs : List SerializedAccSpec) (post : SvmState) :
    ∀ (idx : Nat) (ms : List TxAccMeta) (ss : List SerializedAccSpec) (acc acc' : Pubkey → Option ChainAcct),
      (∀ k a, a.lamports ≠ 0 → acc k = some a → acc' k = some a) →
      ∀ k a, a.lamports ≠ 0 → commitIxAcctsGo all specs post idx ms ss acc k = some a →
        commitAcctsGo all specs post idx ms ss acc' k = some a := by
  intro idx ms
  induction ms generalizing idx with
  | nil => exact fun _ _ _ same => same
  | cons m ms ih =>
    intro ss acc acc' same
    cases ss with
    | nil => exact same
    | cons s ss =>
      refine ih (idx + 1) ss _ _ fun k a funded get => ?_
      dsimp only at get ⊢
      split at get
      · next wr =>
        rw [ite_eq_left wr]
        dsimp only at get ⊢
        split at get
        · next eq =>
          cases get
          rw [ite_eq_left eq, beq_false_of_ne funded]
          rfl
        · next ne =>
          rw [ite_eq_right ne]
          exact same k a funded get
      · next wr =>
        rw [ite_eq_right wr]
        exact same k a funded get

/-- An account that has lamports after the instruction is still there after the transaction. -/
theorem commitTx_of_commitIx {post : SvmState} {k : Pubkey} {a : ChainAcct} (funded : a.lamports ≠ 0)
    (get : (commitIx c ms sg post).accts k = some a) : (commitTx c ms sg post).accts k = some a :=
  reaped_go ms _ post 0 ms _ _ _ (fun _ _ _ h => h) k a funded get

private theorem unreaped_go (all : List TxAccMeta) (specs : List SerializedAccSpec) (post : SvmState) :
    ∀ (idx : Nat) (ms : List TxAccMeta) (ss : List SerializedAccSpec) (acc acc' : Pubkey → Option ChainAcct),
      (∀ k a, acc' k = some a → acc k = some a ∧ (a.lamports ≠ 0 ∨ c.accts k = some a)) →
      ∀ k a, commitAcctsGo all specs post idx ms ss acc' k = some a →
        commitIxAcctsGo all specs post idx ms ss acc k = some a ∧ (a.lamports ≠ 0 ∨ c.accts k = some a) := by
  intro idx ms
  induction ms generalizing idx with
  | nil => exact fun _ _ _ same => same
  | cons m ms ih =>
    intro ss acc acc' same
    cases ss with
    | nil => exact same
    | cons s ss =>
      refine ih (idx + 1) ss _ _ fun k a get => ?_
      dsimp only at get ⊢
      split at get
      · next wr =>
        rw [ite_eq_left wr]
        dsimp only at get ⊢
        split at get
        · next eq =>
          split at get
          · cases get
          · next funded =>
            cases get
            rw [ite_eq_left eq]
            exact ⟨rfl, .inl fun zero => funded (beq_iff_eq.mpr zero)⟩
        · next ne =>
          rw [ite_eq_right ne]
          exact same k a get
      · next wr =>
        rw [ite_eq_right wr]
        exact same k a get

/-- An account that is there after the transaction was there after the instruction. -/
theorem commitIx_of_commitTx {post : SvmState} {k : Pubkey} {a : ChainAcct}
    (get : (commitTx c ms sg post).accts k = some a) :
    (commitIx c ms sg post).accts k = some a ∧ (a.lamports ≠ 0 ∨ c.accts k = some a) :=
  unreaped_go ms _ post 0 ms _ _ _ (fun _ _ h => ⟨h, .inr h⟩) k a get

end Percolator.Insurance.Proofs.RecordRun

namespace Percolator.Insurance.Proofs.DepositRun
open LeanSVM LeanSVM.Verify Percolator Percolator.InsuranceModule

/-- The state in which a transaction starts, for any called program and any list of linked ones. -/
abbrev start (c : Chain) (ms : List TxAccMeta) (sg : List Pubkey) (ix : ByteArray) (pid : Pubkey)
    (cpi : VerifyCpiHandler) (linked : List (List UInt8)) : SvmState :=
  { serializeTxWithCpi c ms sg ix pid cpi with linkedCalleeProgs := linked }

end Percolator.Insurance.Proofs.DepositRun

/-! ### An old-style call as an `Attempt` -/

namespace Percolator.Insurance.Audit
open LeanSVM LeanSVM.Verify LeanSVM.Verify.ConstructiveChainAuto Percolator Percolator.InsuranceModule
open Percolator.Insurance.Proofs Percolator.Insurance.Proofs.RecordRun
open Percolator.Insurance.Audit (insCpiOkL runInsCpiL)
variable {c : Chain} {pid : Pubkey} {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray}
  {cpi : VerifyCpiHandler} {linked : List (List UInt8)} {op : UInt8} {n : Nat}

abbrev asCall (n : Nat) (bounds : AgaveTxBounds c ms sg ix) (enough : n ≤ ms.length)
    (opcode : 0 < ix.size ∧ byteArrayRead ix 0 = op) (policy : CpiPolicyNested pid cpi) (unlinked : PinnedUnlinked linked) :
    Attempt InsuranceModule.dispatch op n where
  c := c
  pid := pid
  sg := sg
  ix := ix
  metas := ms
  cpi := cpi
  linked := linked
  returns := (DepositRun.start c ms sg ix pid cpi linked).cpiReturnDataHandler
  enough := enough
  fits := bounds
  opcode := opcode
  policy := policy
  unlinked := unlinked

theorem ok_iff (bounds : AgaveTxBounds c ms sg ix) (enough : n ≤ ms.length)
    (opcode : 0 < ix.size ∧ byteArrayRead ix 0 = op) (policy : CpiPolicyNested pid cpi) (unlinked : PinnedUnlinked linked) :
    (asCall n bounds enough opcode policy unlinked).ok ↔ insCpiOkL c pid ms sg ix cpi linked = true := by
  change (∃ post, dispatch ACC_MEM_LO (DepositRun.start c ms sg ix pid cpi linked) = .ok () post) ↔
    LeanSVM.Verify.HandlerContract.Contract.succeeded
      (dispatch ACC_MEM_LO (DepositRun.start c ms sg ix pid cpi linked)) = true
  cases dispatch ACC_MEM_LO (DepositRun.start c ms sg ix pid cpi linked) with
  | ok u s => exact ⟨fun _ => rfl, fun _ => ⟨s, rfl⟩⟩
  | err e s => exact ⟨fun ⟨_, h⟩ => (nomatch h), fun h => absurd h Bool.false_ne_true⟩

/-- The old chain after the call, compared with `committed`: an account of it was committed, and a committed one with
lamports is in it. -/
theorem old_after (bounds : AgaveTxBounds c ms sg ix) (enough : n ≤ ms.length)
    (opcode : 0 < ix.size ∧ byteArrayRead ix 0 = op) (policy : CpiPolicyNested pid cpi) (unlinked : PinnedUnlinked linked)
    (ok : (asCall n bounds enough opcode policy unlinked).ok) (k : Pubkey) :
    let d := asCall n bounds enough opcode policy unlinked
    let old := runInsCpiL c pid ms sg ix cpi linked
    (∀ a, old.accts k = some a → d.committed.accts k = some a ∧ (a.lamports ≠ 0 ∨ c.accts k = some a)) ∧
    ((d.committed.acctOrEmpty k).lamports ≠ 0 → old.accts k = some (d.committed.acctOrEmpty k)) := by
  obtain ⟨post, run⟩ := ok
  have run' : dispatch ACC_MEM_LO (DepositRun.start c ms sg ix pid cpi linked) = .ok () post := run
  have here : (asCall n bounds enough opcode policy unlinked).committed = commitIx c ms sg post := by
    unfold Attempt.committed
    rw [run]
  have there : runInsCpiL c pid ms sg ix cpi linked = commitTx c ms sg post := by
    change (match dispatch ACC_MEM_LO (DepositRun.start c ms sg ix pid cpi linked) with
      | .ok () s => commitTx c ms sg s
      | .err _ _ => c) = _
    rw [run']
  dsimp only
  rw [here, there]
  refine ⟨fun a get => commitIx_of_commitTx get, fun live => ?_⟩
  cases get : (commitIx c ms sg post).accts k with
  | none => simp [Chain.acctOrEmpty, get] at live
  | some a =>
    simp only [Chain.acctOrEmpty, get] at live ⊢
    exact commitTx_of_commitIx live get
end Percolator.Insurance.Audit


/-! ### The old statements about `Withdraw` -/

namespace Percolator.Insurance.Old.Withdraw
open LeanSVM LeanSVM.Verify LeanSVM.Verify.ConstructiveChainAuto Percolator Percolator.InsuranceModule
open Percolator.Insurance.Audit

/-- Copied from `AbstractInsuranceSpecsModel`. -/
inductive InsPoolStep (maxFrontBps : Nat) : (Nat × Nat × Nat × Bool) → (Nat × Nat × Nat × Bool) → Prop
  | deposit (I F S amt m : Nat) (res : Bool) (hNav : 0 < I + F) (hM : m ≤ (amt * S) / (I + F)) :
      InsPoolStep maxFrontBps (I, F, S, res) (I + amt, F, S + m, res)
  | donate (I F S amt : Nat) (res : Bool) : InsPoolStep maxFrontBps (I, F, S, res) (I + amt, F, S, res)
  | withdraw (I F S b p : Nat) (res : Bool) (hLt : b < S) (hP : p ≤ (b * I) / S) :
      InsPoolStep maxFrontBps (I, F, S, res) (I - p, F, S - b, res)
  | fronting (I F S fromIns : Nat) (hLe : fromIns ≤ I) (hCap : (F + fromIns) * 10_000 ≤ (I + F) * maxFrontBps) :
      InsPoolStep maxFrontBps (I, F, S, false) (I - fromIns, F + fromIns, S, false)
  | repay (I F S rep : Nat) (res : Bool) (hLe : rep ≤ F) :
      InsPoolStep maxFrontBps (I, F, S, res) (I + rep, F - rep, S, res)
  | resolveSweep (I F S : Nat) (res : Bool) : InsPoolStep maxFrontBps (I, F, S, res) (I, 0, S, true)

/-- `insMktMatchesPool` -/
def Matches (c : Chain) (pool mkt : Pubkey) : Prop :=
  let p := InsPoolView.readBytes (c.acctOrEmpty pool).data
  (c.acctOrEmpty mkt).owner = p.core ∧ Percolator.Rec.Market.size.toNat ≤ (c.acctOrEmpty mkt).data.size ∧
  byteArrayReadU32 (c.acctOrEmpty mkt).data 0 = Percolator.Rec.Market.marker ∧
  (Percolator.Rec.Market.readBytes (c.acctOrEmpty mkt).data).marketId = p.marketId
open Classical in
/-- `insWithdrawCash` -/
noncomputable def cash (c : Chain) (pool mkt : Pubkey) : UInt64 :=
  if Matches c pool mkt then
    let m := Percolator.Rec.Market.readBytes (c.acctOrEmpty mkt).data
    if (InsPoolView.readBytes (c.acctOrEmpty pool).data).kind == 0 then m.insurance else m.buffer
  else 0
/-- `insWithdrawPayout` -/
noncomputable def payout (c : Chain) (pool receipt mkt : Pubkey) (burn : UInt64) : UInt64 :=
  let p := InsPoolView.readBytes (c.acctOrEmpty pool).data
  let r := InsReceiptView.readBytes (c.acctOrEmpty receipt).data
  let live := UInt64.ofNat (floorMulDivNat burn.toNat (cash c pool mkt).toNat p.totalShares.toNat)
  let cap := if p.delay > 0 then UInt64.ofNat (floorMulDivNat burn.toNat r.exitCap.toNat r.pending.toNat)
    else 0xFFFFFFFFFFFFFFFF
  if live <= cap then live else cap

/-- Different: the called program obeys Solana's rules (`CpiPolicyNested`). The old one spoke of an unlinked program
only. 9 bytes of data are refused now, so 17 are there. Another account at the end is refused, so `rest` is gone. -/
def CashOnlyAndBounds : Prop :=
  ∀ (kind : PoolKind) c pid ms sg ix cpi linked, AgaveTxBounds c ms sg ix → CpiPolicyNested pid cpi →
    PinnedUnlinked linked → 0 < ix.size → byteArrayRead ix 0 = kind.withdrawOp →
    insCpiOkL c pid ms sg ix cpi linked = true →
    ∃ pool receipt owner dex mkt dest mint vault tok core p' r',
      ms = [pool, receipt, owner, dex, mkt, dest, mint, vault, tok, core] ∧ 17 ≤ ix.size ∧
      let burn := byteArrayReadU64 ix 1
      let p0 := InsPoolView.readBytes (c.acctOrEmpty pool.key).data
      let r0 := InsReceiptView.readBytes (c.acctOrEmpty receipt.key).data
      let cash := cash c pool.key mkt.key
      let payout := payout c pool.key receipt.key mkt.key burn
      let after := runInsCpiL c pid ms sg ix cpi linked
      owner.key ∈ sg ∧ PoolBound c pid pool.key core.key dex.key mkt.key mint.key ∧
      RecBound c pid receipt.key pool.key owner.key ∧
      0 < burn ∧ burn ≤ r0.shares ∧ r0.shares ≤ p0.totalShares ∧
      (0 < p0.cooldown → r0.depositSlot.toNat + p0.cooldown.toNat ≤ c.slot.toNat) ∧
      (0 < p0.delay → 0 < r0.pending ∧ burn ≤ r0.pending ∧ r0.unlock ≤ c.slot) ∧
      payout.toNat ≤ floorMulDivNat burn.toNat cash.toNat p0.totalShares.toNat ∧ payout ≤ cash ∧
      (p0.delay = 0 → payout.toNat = floorMulDivNat burn.toNat cash.toNat p0.totalShares.toNat) ∧
      byteArrayReadU64 ix 9 ≤ payout ∧ 0 < payout ∧
      cash.toNat * (p0.totalShares.toNat - burn.toNat) ≤ (cash.toNat - payout.toNat) * p0.totalShares.toNat ∧
      after.accts pool.key = some p' ∧ after.accts receipt.key = some r' ∧
      InsPoolView.readBytes p'.data = withdrawnPool burn p0 ∧
      InsReceiptView.readBytes r'.data = withdrawnReceipt p0 burn r0
/-- Different: as above. The cases of the old statement that no longer exist are refusals of more. -/
def RejectsInvalidCall : Prop :=
  ∀ (kind : PoolKind) c pid pool receipt owner dex mkt dest mint vault tok core rest sg ix cpi linked,
    let ms := pool :: receipt :: owner :: dex :: mkt :: dest :: mint :: vault :: tok :: core :: rest
    let p0 := InsPoolView.readBytes (c.acctOrEmpty pool.key).data
    let r0 := InsReceiptView.readBytes (c.acctOrEmpty receipt.key).data
    let burn := byteArrayReadU64 ix 1
    AgaveTxBounds c ms sg ix → CpiPolicyNested pid cpi → PinnedUnlinked linked →
    0 < ix.size → byteArrayRead ix 0 = kind.withdrawOp →
    (owner.key ∉ sg ∨ r0.owner ≠ owner.key ∨ p0.totalShares < r0.shares ∨ ix.size < 17 ∨ burn = 0 ∨ r0.shares < burn ∨
      payout c pool.key receipt.key mkt.key burn < byteArrayReadU64 ix 9 ∨
      (0 < p0.cooldown ∧ c.slot.toNat < r0.depositSlot.toNat + p0.cooldown.toNat) ∨
      (0 < p0.delay ∧ (r0.pending = 0 ∨ r0.pending < burn ∨ c.slot < r0.unlock))) →
    insCpiOkL c pid ms sg ix cpi linked = false

/-- What the old statements ask before a payment (`PoolBound`, `RecBound`, `InsLive`, the timers, `WithdrawPayPre`
without Core's own conditions), for all ten accounts by key. Different: the pool has exactly the size of a pool, its
address is the one that `InitPool` finds now, Core is another program, and the market is there. -/
structure Ready (kind : PoolKind) (c : Chain) (pid pool receipt owner dex mkt dest mint vault tok core : Pubkey) :
    Prop where
  live_ : InsLive c (withdrawMetas pool receipt owner dex mkt dest mint vault tok core)
  pool_ : PoolBound c pid pool core dex mkt mint
  size_ : (c.acctOrEmpty pool).data.size = Rec.Pool.size.toNat
  receipt_ : RecBound c pid receipt pool owner
  kind_ : (InsPoolView.readBytes (c.acctOrEmpty pool).data).kind = kind.byte
  token_ : tok = poolTokenProg
  apart : core ≠ pid
  signs : let p := InsPoolView.readBytes (c.acctOrEmpty pool).data
    DslPdaExt.IsProgramAddress (u32ToLeBytes kind.tag ++ pubkeyToBytes mkt ++ u64ToLeBytes p.cooldown ++
      u64ToLeBytes p.delay) p.bump pid pool
  there : Matches c pool mkt

/-- `WithdrawSettled`. Different: the tokens and the market are read right after the instruction (`Attempt.committed`),
and that they moved needs the real Core. The totals of the dex are gone from Core. -/
def Settled (kind : PoolKind) (c : Chain) (pid : Pubkey) (ms : List TxAccMeta) (sg : List Pubkey) (ix : ByteArray)
    (cpi : VerifyCpiHandler) (linked : List (List UInt8)) (pool receipt mkt dest mint vault core : Pubkey)
    (pay : UInt64) (pExp : InsPoolView) (rExp : InsReceiptView) : Prop :=
  let after := runInsCpiL c pid ms sg ix cpi linked
  (∃ p' r', after.accts pool = some p' ∧ after.accts receipt = some r' ∧
    InsPoolView.readBytes p'.data = pExp ∧ InsReceiptView.readBytes r'.data = rExp) ∧
  (Deployed core Percolator.Core.program cpi linked →
    ∃ post, dispatch ACC_MEM_LO (Proofs.DepositRun.start c ms sg ix pid cpi linked) = .ok () post ∧
      let now := commitIx c ms sg post
      Transferred c now mint vault dest vault pay ∧
      cashIn kind (Percolator.Core.Audit.marketAt now mkt) + pay.toNat =
        cashIn kind (Percolator.Core.Audit.marketAt c mkt))

/-- `WithdrawLive`. Different: the least that is accepted is named. That Core accepts is assumed for the new call. -/
def Live : Prop :=
  ∀ (kind : PoolKind) c pid pool receipt owner dex mkt dest mint vault tok core sg ix cpi linked,
    let ms := withdrawMetas pool receipt owner dex mkt dest mint vault tok core
    let p0 := InsPoolView.readBytes (c.acctOrEmpty pool).data
    let r0 := InsReceiptView.readBytes (c.acctOrEmpty receipt).data
    let burn := byteArrayReadU64 ix 1
    let pay := payout c pool receipt mkt burn
    ∀ (bounds : AgaveTxBounds c ms sg ix) (op : 0 < ix.size ∧ byteArrayRead ix 0 = kind.withdrawOp)
      (policy : CpiPolicyNested pid cpi) (unlinked : PinnedUnlinked linked),
    (ms.map TxAccMeta.key).Nodup → owner ∈ sg → 17 ≤ ix.size →
    Ready kind c pid pool receipt owner dex mkt dest mint vault tok core →
    0 < burn → burn ≤ r0.shares → r0.shares ≤ p0.totalShares →
    (0 < p0.cooldown → r0.depositSlot.toNat + p0.cooldown.toNat ≤ c.slot.toNat) →
    (0 < p0.delay → 0 < r0.pending ∧ burn ≤ r0.pending ∧ r0.unlock ≤ c.slot) →
    0 < byteArrayReadU64 ix 9 → byteArrayReadU64 ix 9 ≤ pay →
    Percolator.Insurance.Audit.Withdraw.CoreAccepts (kind := kind)
      (asCall 10 (ms := ms) bounds (Nat.le_refl 10) op policy unlinked) →
    insCpiOkL c pid ms sg ix cpi linked = true ∧
    Settled kind c pid ms sg ix cpi linked pool receipt mkt dest mint vault core pay (withdrawnPool burn p0)
      (withdrawnReceipt p0 burn r0)
end Percolator.Insurance.Old.Withdraw


/-! ### Their proofs -/

namespace Percolator.Insurance.Derive.DeriveWithdraw
open LeanSVM LeanSVM.Verify LeanSVM.Verify.ConstructiveChainAuto Percolator Percolator.InsuranceModule
open Percolator.Insurance.Audit
open Percolator.Insurance.Audit (insCpiOkL runInsCpiL InsReceiptView InsPoolView PoolBound RecBound)
open Percolator.Insurance.Old.Withdraw (Matches cash payout)
open Percolator.Core.Audit (marketAt)

theorem pool_eq {a b : InsPoolView} (h1 : a.magic = b.magic) (h2 : a.bump = b.bump) (h3 : a.kind = b.kind)
    (h4 : a.cooldown = b.cooldown) (h5 : a.totalShares = b.totalShares) (h6 : a.core = b.core) (h7 : a.dex = b.dex)
    (h8 : a.market = b.market) (h9 : a.quoteMint = b.quoteMint) (h10 : a.delay = b.delay)
    (h11 : a.marketId = b.marketId) : a = b := by
  cases a
  cases b
  simp_all
theorem view_eq {a b : InsReceiptView} (h1 : a.magic = b.magic) (h2 : a.shares = b.shares) (h3 : a.pool = b.pool)
    (h4 : a.owner = b.owner) (h5 : a.depositSlot = b.depositSlot) (h6 : a.pending = b.pending)
    (h7 : a.unlock = b.unlock) (h8 : a.startSlot = b.startSlot)
    (h10 : a.exitCap = b.exitCap) (h11 : a.minShares = b.minShares) : a = b := by
  cases a
  cases b
  simp_all

variable {kind : PoolKind} (d : Percolator.Insurance.Audit.Withdraw kind)

/-- The cash that the old text means. -/
theorem cash_eq (byte : d.pool.before.poolKind = kind.byte) (named : IsMarketOf d.pool.before d.mkt) :
    (cash d.c d.pool.key d.mkt.key).toNat = d.cash := by
  have is : Matches d.c d.pool.key d.mkt.key := named
  unfold cash
  rw [ite_eq_left is]
  have byte' : (InsPoolView.readBytes (d.c.acctOrEmpty d.pool.key).data).kind = kind.byte := byte
  dsimp only
  rw [byte']
  cases kind <;> rfl

theorem part_fits {a b n : Nat} (le : a ≤ n) (_ : 0 < n) : a * b / n ≤ b :=
  Nat.div_le_of_le_mul (Nat.mul_le_mul_right b le)

/-- The payout that the old text means. -/
theorem payout_eq (byte : d.pool.before.poolKind = kind.byte) (named : IsMarketOf d.pool.before d.mkt) (due : d.Due) :
    (payout d.c d.pool.key d.receipt.key d.mkt.key (byteArrayReadU64 d.ix 1)).toNat = d.payout := by
  obtain ⟨some_, few, held, _, wait⟩ := due
  have total : d.total ≠ 0 := by omega
  have all : d.shares ≤ d.total := Nat.le_trans few held
  have cashEq := cash_eq d byte named
  have small : d.cash < 2 ^ 64 := cashEq ▸ (cash d.c d.pool.key d.mkt.key).toNat_lt
  have live : (UInt64.ofNat (floorMulDivNat (byteArrayReadU64 d.ix 1).toNat (cash d.c d.pool.key d.mkt.key).toNat
      (InsPoolView.readBytes (d.c.acctOrEmpty d.pool.key).data).totalShares.toNat)).toNat =
      d.shares * d.cash / d.total := by
    rw [cashEq]
    unfold floorMulDivNat
    rw [ite_eq_right (show ¬ (InsPoolView.readBytes (d.c.acctOrEmpty d.pool.key).data).totalShares.toNat = 0 from total)]
    exact UInt64.toNat_ofNat_of_lt' (Nat.lt_of_le_of_lt (part_fits all (Nat.pos_of_ne_zero total)) small)
  unfold payout Percolator.Insurance.Audit.Withdraw.payout
  dsimp only
  by_cases waits : d.waits
  · have ask := (wait waits).1
    have delay : (InsPoolView.readBytes (d.c.acctOrEmpty d.pool.key).data).delay > 0 :=
      UInt64.lt_iff_toNat_lt.mpr (Nat.pos_of_ne_zero fun none => waits (UInt64.toNat_inj.mp none))
    have asked : d.requested ≠ 0 := by omega
    have limit : (UInt64.ofNat (floorMulDivNat (byteArrayReadU64 d.ix 1).toNat
        (InsReceiptView.readBytes (d.c.acctOrEmpty d.receipt.key).data).exitCap.toNat
        (InsReceiptView.readBytes (d.c.acctOrEmpty d.receipt.key).data).pending.toNat)).toNat =
        d.shares * d.receipt.before.exitCapPayout.toNat / d.requested := by
      unfold floorMulDivNat
      rw [ite_eq_right (show ¬ (InsReceiptView.readBytes (d.c.acctOrEmpty d.receipt.key).data).pending.toNat = 0 from asked)]
      exact UInt64.toNat_ofNat_of_lt' (Nat.lt_of_le_of_lt (part_fits ask (Nat.pos_of_ne_zero asked))
        d.receipt.before.exitCapPayout.toNat_lt)
    rw [ite_eq_left delay, ite_eq_left waits]
    split
    · next le =>
      rw [UInt64.le_iff_toNat_le, live, limit] at le
      rw [live, Nat.min_eq_left le]
    · next more =>
      rw [UInt64.le_iff_toNat_le, live, limit] at more
      rw [limit, Nat.min_eq_right (Nat.le_of_lt (Nat.lt_of_not_le more))]
  · have delay : ¬ (InsPoolView.readBytes (d.c.acctOrEmpty d.pool.key).data).delay > 0 := fun more =>
      waits fun none => by
        rw [show (InsPoolView.readBytes (d.c.acctOrEmpty d.pool.key).data).delay = 0 from none] at more
        exact absurd more (by decide)
    rw [ite_eq_right delay, ite_eq_right waits, ite_eq_left, live]
    rw [UInt64.le_iff_toNat_le]
    exact Nat.le_of_lt_succ (UInt64.toNat_lt _)

theorem lt_iff_ne (x : UInt64) : 0 < x ↔ x ≠ 0 := by
  rw [UInt64.lt_iff_toNat_lt]
  exact ⟨fun h e => by simp [e] at h, fun h => Nat.pos_of_ne_zero fun e => h (UInt64.toNat_inj.mp e)⟩

/-- The pool after the call, in the old words. -/
theorem pool_after (new : Percolator.Insurance.Audit.Withdraw.Promises) (ok : d.ok) :
    InsPoolView.readBytes d.pool.new.data =
      withdrawnPool (byteArrayReadU64 d.ix 1) (InsPoolView.readBytes d.pool.old.data) := by
  obtain ⟨formed, _⟩ := (new.1.2 d).1 ok
  obtain ⟨_, _, _, _, _, _, _, p, _⟩ := formed
  obtain ⟨pool, sum, _, _, _, _, tag⟩ := new.2.2.2.1 d ok
  have field {β : Type} (f : Rec.Pool → β) := congrArg f pool
  refine pool_eq (tag.trans p.2.2.2.symm) (field (·.bump)) (field (·.poolKind)) (field (·.cooldownSlots)) ?_
    (field (·.percolatorProg)) (field (·.dex)) (field (·.market)) (field (·.quoteMint)) (field (·.withdrawDelaySlots))
    (field (·.marketId))
  change d.pool.after.totalShares = d.pool.before.totalShares - byteArrayReadU64 d.ix 1
  unfold Withdraw.shares Withdraw.total at sum
  rw [← UInt64.toNat_inj, UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega))]
  omega

/-- The receipt after the call, in the old words. -/
theorem receipt_after (new : Percolator.Insurance.Audit.Withdraw.Promises) (ok : d.ok) :
    InsReceiptView.readBytes d.receipt.new.data = withdrawnReceipt (InsPoolView.readBytes d.pool.old.data)
      (byteArrayReadU64 d.ix 1) (InsReceiptView.readBytes d.receipt.old.data) := by
  obtain ⟨⟨_, _, _, _, r, _⟩, _, ⟨some_, _, _, _, wait⟩, _⟩ := (new.1.2 d).1 ok
  obtain ⟨sum, _, ⟨_, _, _, tag⟩, quick, slow⟩ := new.2.2.2.2.1 d ok
  have shares : d.receipt.after.shares = d.receipt.before.shares - byteArrayReadU64 d.ix 1 := by
    unfold Withdraw.shares at sum
    rw [← UInt64.toNat_inj, UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega))]
    omega
  have least : min d.receipt.before.minShares d.receipt.after.shares =
      if d.receipt.after.shares == 0 then 0 else
        if d.receipt.before.minShares <= d.receipt.after.shares then d.receipt.before.minShares else
          d.receipt.after.shares := by
    by_cases none : d.receipt.after.shares = 0
    · rw [none]
      simp only [beq_self_eq_true, ite_true]
      exact UInt64.toNat_inj.mp (by
        change (if _ then _ else _ : UInt64).toNat = _
        split
        · next le => exact Nat.le_zero.mp (UInt64.le_iff_toNat_le.mp le)
        · rfl)
    · rw [ite_eq_right (by simpa using none)]
      rfl
  have marker := tag.trans r.2.2.2.symm
  by_cases waits : d.waits
  · obtain ⟨left, all, limit⟩ := slow waits
    have delay : (InsPoolView.readBytes d.pool.old.data).delay > 0 := (lt_iff_ne _).mpr waits
    have pending : d.receipt.after.pendingWithdrawShares =
        d.receipt.before.pendingWithdrawShares - byteArrayReadU64 d.ix 1 := by
      unfold Withdraw.shares Withdraw.requested at left
      rw [← UInt64.toNat_inj, UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega))]
      omega
    have few := (wait waits).1
    have asked : d.requested ≠ 0 := by omega
    have part : d.shares * d.receipt.before.exitCapPayout.toNat / d.requested ≤ d.receipt.before.exitCapPayout.toNat :=
      part_fits few (Nat.pos_of_ne_zero asked)
    have cap : d.receipt.after.exitCapPayout = if d.receipt.after.pendingWithdrawShares == 0 then 0 else
        d.receipt.before.exitCapPayout - UInt64.ofNat (floorMulDivNat (byteArrayReadU64 d.ix 1).toNat
          d.receipt.before.exitCapPayout.toNat d.receipt.before.pendingWithdrawShares.toNat) := by
      have small : (UInt64.ofNat (floorMulDivNat (byteArrayReadU64 d.ix 1).toNat
          d.receipt.before.exitCapPayout.toNat d.receipt.before.pendingWithdrawShares.toNat)).toNat =
          d.shares * d.receipt.before.exitCapPayout.toNat / d.requested := by
        unfold floorMulDivNat
        rw [ite_eq_right (show ¬ d.receipt.before.pendingWithdrawShares.toNat = 0 from asked)]
        exact UInt64.toNat_ofNat_of_lt' (Nat.lt_of_le_of_lt part d.receipt.before.exitCapPayout.toNat_lt)
      rw [← UInt64.toNat_inj, limit]
      by_cases gone : d.receipt.after.pendingWithdrawShares = 0
      · simp only [gone, beq_self_eq_true, ite_true]
        rfl
      · rw [ite_eq_right gone, ite_eq_right (by simpa using gone),
          UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (small ▸ part)), small]
    have field {β : Type} (f : Rec.Receipt → β) := congrArg f all
    have slot (x : UInt64) : (if d.receipt.after.pendingWithdrawShares = 0 then 0 else x) =
        if (decide ((InsPoolView.readBytes d.pool.old.data).delay > 0) &&
          d.receipt.after.pendingWithdrawShares == 0) = true then 0 else x := by
      simp only [delay, decide_true, Bool.true_and, beq_iff_eq]
    unfold withdrawnReceipt
    dsimp only
    refine view_eq marker shares (field (·.pool)) (field (·.owner)) (field (·.lastDepositSlot)) ?_ ?_
      (field (·.startSlot)) ?_ ?_
    · dsimp only
      rw [ite_eq_left delay]
      exact pending
    · dsimp only
      rw [ite_eq_left delay]
      exact (field (·.withdrawUnlockSlot)).trans ((slot _).trans (by rw [pending]; rfl))
    · dsimp only
      rw [ite_eq_left delay, ite_eq_left delay]
      exact cap.trans (by rw [pending]; rfl)
    · exact (field (·.minShares)).trans (least.trans (by rw [shares]; rfl))
  · have all := quick waits
    have delay : ¬ (InsPoolView.readBytes d.pool.old.data).delay > 0 := fun more => waits ((lt_iff_ne _).mp more)
    have field {β : Type} (f : Rec.Receipt → β) := congrArg f all
    unfold withdrawnReceipt
    dsimp only
    refine view_eq marker shares (field (·.pool)) (field (·.owner)) (field (·.lastDepositSlot)) ?_ ?_
      (field (·.startSlot)) ?_ ?_
    · dsimp only
      rw [ite_eq_right delay]
      exact field (·.pendingWithdrawShares)
    · dsimp only
      simp only [delay, decide_false, Bool.false_and, ite_false]
      exact field (·.withdrawUnlockSlot)
    · dsimp only
      rw [ite_eq_right delay]
      exact field (·.exitCapPayout)
    · exact (field (·.minShares)).trans (least.trans (by rw [shares]; rfl))

theorem ten {ms : List TxAccMeta} (count : ms.length = 10) :
    ∃ a b c d e f g h i j, ms = [a, b, c, d, e, f, g, h, i, j] := by
  match ms, count with
  | [a, b, c, d, e, f, g, h, i, j], _ => exact ⟨a, b, c, d, e, f, g, h, i, j, rfl⟩

theorem cash_only_and_bounds (new : Percolator.Insurance.Audit.Withdraw.Promises) :
    Percolator.Insurance.Old.Withdraw.CashOnlyAndBounds := by
  intro kind c pid ms sg ix cpi linked bounds policy unlinked some_ op ok
  have count : ms.length = 10 := new.1.1 kind _
    ((ok_iff (n := 0) bounds (Nat.zero_le _) ⟨some_, op⟩ policy unlinked).mpr ok)
  obtain ⟨pool, receipt, owner, dex, mkt, dest, mint, vault, tok, core, rfl⟩ := ten count
  have enough : 10 ≤ [pool, receipt, owner, dex, mkt, dest, mint, vault, tok, core].length := Nat.le_refl 10
  let d : Percolator.Insurance.Audit.Withdraw kind := asCall 10 bounds enough ⟨some_, op⟩ policy unlinked
  have done : d.ok := (ok_iff (n := 10) bounds enough ⟨some_, op⟩ policy unlinked).mpr ok
  obtain ⟨formed, lives, due, least, enough'⟩ := (new.1.2 d).1 done
  obtain ⟨_, long, _, signed, r, r1, r2, p, p1, p2, p3, p4, _, byte, _⟩ := formed
  have cashEq : (cash c pool.key mkt.key).toNat = d.cash := cash_eq d byte lives.2
  have payEq : (payout c pool.key receipt.key mkt.key (byteArrayReadU64 ix 1)).toNat = d.payout :=
    payout_eq d byte lives.2 due
  obtain ⟨atMost, stay⟩ := new.2.2.2.2.2.1 d done
  obtain ⟨h1, h2, h3, h4, h5⟩ := due
  obtain ⟨_, _, _, livePool, _⟩ := new.2.2.2.1 d done
  obtain ⟨_, _, ⟨liveReceipt, _⟩, _⟩ := new.2.2.2.2.1 d done
  have here (k : Pubkey) (live : (d.after.acctOrEmpty k).lamports ≠ 0) :
      (runInsCpiL c pid [pool, receipt, owner, dex, mkt, dest, mint, vault, tok, core] sg ix cpi linked).accts k = some (d.after.acctOrEmpty k) := by
    have same := d.after_survivor done live
    rw [same]
    exact (old_after (n := 10) bounds enough ⟨some_, op⟩ policy unlinked done k).2 (same ▸ live)
  have total : d.total ≠ 0 := by omega
  have floor (a b : Nat) : floorMulDivNat a b (InsPoolView.readBytes (c.acctOrEmpty pool.key).data).totalShares.toNat =
      a * b / d.total := ite_eq_right (show ¬ d.total = 0 from total)
  refine ⟨pool, receipt, owner, dex, mkt, dest, mint, vault, tok, core, d.pool.new, d.receipt.new, rfl, long, signed,
    ⟨p.2.1, Nat.le_of_eq p.2.2.1.symm, p.2.2.2, p4, p2, p1, p3⟩, ⟨r.2.1, r.2.2.1, r.2.2.2, r1, r2⟩,
    UInt64.lt_iff_toNat_lt.mpr h1, UInt64.le_iff_toNat_le.mpr h2, UInt64.le_iff_toNat_le.mpr h3,
    fun more => h4 ((lt_iff_ne _).mp more), fun more => ?_, ?_, ?_, fun none => ?_, ?_, ?_, ?_,
    here _ livePool, here _ liveReceipt, pool_after d new done, receipt_after d new done⟩
  · obtain ⟨few, over⟩ := h5 ((lt_iff_ne _).mp more)
    exact ⟨UInt64.lt_iff_toNat_lt.mpr (Nat.lt_of_lt_of_le h1 few), UInt64.le_iff_toNat_le.mpr few, over⟩
  · rw [floor]
    refine Nat.le_trans (Nat.le_of_eq payEq) ?_
    rw [cashEq]
    unfold Percolator.Insurance.Audit.Withdraw.payout
    dsimp only
    split
    · exact Nat.min_le_left _ _
    · exact Nat.le_refl _
  · rw [UInt64.le_iff_toNat_le]
    exact payEq ▸ cashEq ▸ atMost
  · rw [floor]
    refine payEq.trans ?_
    rw [cashEq]
    exact ite_eq_right fun waits => waits none
  · rw [UInt64.le_iff_toNat_le]
    exact payEq ▸ enough'
  · rw [UInt64.lt_iff_toNat_lt]
    exact payEq ▸ Nat.lt_of_lt_of_le least enough'
  · exact payEq ▸ cashEq ▸ stay

theorem rejects_invalid_call (new : Percolator.Insurance.Audit.Withdraw.Promises) :
    Percolator.Insurance.Old.Withdraw.RejectsInvalidCall := by
  intro kind c pid pool receipt owner dex mkt dest mint vault tok core rest sg ix cpi linked ms p0 r0 burn bounds policy
    unlinked some_ op bad
  refine Bool.eq_false_iff.mpr fun ok => ?_
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, eq, long, signed, _, r, h1, h2, h3, h4, h5, _, _, _, h6, _⟩ :=
    cash_only_and_bounds new kind c pid ms sg ix cpi linked bounds policy unlinked some_ op ok
  simp only [ms, List.cons.injEq] at eq
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := eq
  have no {a b : UInt64} (le : a ≤ b) : ¬ b < a := UInt64.not_lt.mpr le
  rcases bad with bad | bad | bad | bad | bad | bad | bad | ⟨more, bad⟩ | ⟨more, bad⟩
  · exact bad signed
  · exact bad r.2.2.2.2
  · exact no h3 bad
  · omega
  · exact (lt_iff_ne _).mp h1 bad
  · exact no h2 bad
  · exact no h6 bad
  · exact Nat.not_lt.mpr (h4 more) bad
  · obtain ⟨a, b, e⟩ := h5 more
    rcases bad with bad | bad | bad
    · exact (lt_iff_ne _).mp a bad
    · exact no b bad
    · exact no e bad

theorem there_lives {c : Chain} {ms : List TxAccMeta} (live : InsLive c ms) {k : Pubkey}
    (writable : metaIsWritable ms k = true) (some_ : 0 < (c.acctOrEmpty k).data.size) :
    (c.acctOrEmpty k).lamports ≠ 0 := by
  cases get : c.accts k with
  | none =>
    rw [Chain.acctOrEmpty, get] at some_
    exact absurd some_ (Nat.lt_irrefl 0)
  | some a =>
    have := live k writable a get
    simpa [Chain.acctOrEmpty, get] using this

theorem live (new : Percolator.Insurance.Audit.Withdraw.Promises) : Percolator.Insurance.Old.Withdraw.Live := by
  intro kind c pid pool receipt owner dex mkt dest mint vault tok core sg ix cpi linked ms p0 r0 burn pay bounds op
    policy unlinked apart signed long ready h1 h2 h3 h4 h5 least enough accepts
  let d : Percolator.Insurance.Audit.Withdraw kind := asCall 10 (ms := ms) bounds (Nat.le_refl 10) op policy unlinked
  obtain ⟨all, ⟨p1, _, p2, p3, p4, p5, p6⟩, size, ⟨r1, r2, r3, r4, r5⟩, byte, token, other, signs, there⟩ := ready
  have writable (k : Pubkey) (h : k ∈ [pool, receipt, mkt, dest, vault]) : metaIsWritable ms k = true := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl <;>
      simp [ms, withdrawMetas, depositMetas, metaIsWritable]
  have poolLives : (c.acctOrEmpty pool).lamports ≠ 0 :=
    there_lives all (writable _ (by simp)) (size ▸ by decide)
  have receiptLives : (c.acctOrEmpty receipt).lamports ≠ 0 :=
    there_lives all (writable _ (by simp)) (r2 ▸ by decide)
  have mktLives : (c.acctOrEmpty mkt).lamports ≠ 0 :=
    there_lives all (writable _ (by simp)) (Nat.lt_of_lt_of_le (by decide) there.2.1)
  have due : d.Due := ⟨UInt64.lt_iff_toNat_lt.mp h1, UInt64.le_iff_toNat_le.mp h2, UInt64.le_iff_toNat_le.mp h3,
    fun more => h4 ((lt_iff_ne _).mpr more), fun waits =>
      have ⟨_, few, over⟩ := h5 ((lt_iff_ne _).mpr waits)
      ⟨UInt64.le_iff_toNat_le.mp few, over⟩⟩
  have payEq : pay.toNat = d.payout := payout_eq d byte there due
  have formed : d.WellFormed := by
    refine ⟨rfl, long, apart, signed, ⟨receiptLives, r1, r2, r3⟩, r4, r5, ⟨poolLives, p1, size, p2⟩, p5, p4, p6, p3,
      other, byte, ?_, ⟨writable pool (by simp), writable receipt (by simp), writable mkt (by simp),
        writable dest (by simp), writable vault (by simp)⟩, token⟩
    unfold Percolator.Insurance.Audit.Withdraw.PoolCanSign
    dsimp only
    rw [show d.pool.before.market = mkt from p5]
    exact signs
  have done : d.ok := (new.1.2 d).2 ⟨formed, ⟨mktLives, there⟩, due, UInt64.lt_iff_toNat_lt.mp least,
    payEq ▸ UInt64.le_iff_toNat_le.mp enough⟩ accepts
  have ok : insCpiOkL c pid ms sg ix cpi linked = true :=
    (ok_iff (n := 10) bounds (Nat.le_refl 10) op policy unlinked).mp done
  refine ⟨ok, ?_, fun deployed => ?_⟩
  · obtain ⟨_, _, _, _, _, _, _, _, _, _, p', r', eq, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, a, b, e, f⟩ :=
      cash_only_and_bounds new kind c pid ms sg ix cpi linked bounds policy unlinked op.1 op.2 ok
    simp only [ms, withdrawMetas, depositMetas, List.cons.injEq] at eq
    obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, _⟩ := eq
    exact ⟨p', r', a, b, e, f⟩
  · obtain ⟨moved, less, _⟩ := new.2.2.2.2.2.2.2.2.1 d done (by
      unfold Percolator.Insurance.Audit.Withdraw.CoreIsDeployed
      exact deployed)
    obtain ⟨post, run⟩ := done
    have committed : d.committed = commitIx c ms sg post := by
      unfold Attempt.committed
      rw [run]
    rw [committed, show d.pool.before.quoteMint = mint from p6, ← payEq, UInt64.ofNat_toNat] at moved
    rw [committed, ← payEq] at less
    exact ⟨post, run, moved, less⟩

/-- What a request leaves on the old chain: the receipt with the request, and every other account with lamports. -/
theorem request_leaves (new : Request.Promises) {c : Chain} {pid pool receipt owner mkt : Pubkey} {sg : List Pubkey}
    {ix : ByteArray} {cpi : VerifyCpiHandler} {linked : List (List UInt8)}
    (bounds : AgaveTxBounds c (requestWithdrawMetas pool receipt owner mkt) sg ix)
    (op : 0 < ix.size ∧ byteArrayRead ix 0 = 4) (policy : CpiPolicyNested pid cpi) (unlinked : PinnedUnlinked linked)
    (done : (asCall 4 (ms := requestWithdrawMetas pool receipt owner mkt) bounds (Nat.le_refl 4) op policy
      unlinked).ok) :
    let r : Request := asCall 4 (ms := requestWithdrawMetas pool receipt owner mkt) bounds (Nat.le_refl 4) op policy
      unlinked
    let after := runInsCpiL c pid (requestWithdrawMetas pool receipt owner mkt) sg ix cpi linked
    after.accts receipt = some r.receipt.new ∧ r.receipt.new.lamports ≠ 0 ∧
    ∀ k, k ≠ receipt → (c.acctOrEmpty k).lamports ≠ 0 → after.accts k = c.accts k := by
  intro r after
  obtain ⟨only, ⟨was, data, _⟩, _⟩ := new.2.2.1 r done
  have stays : r.receipt.new.lamports ≠ 0 := by
    rw [data]
    exact was
  have same := r.after_survivor done stays
  refine ⟨?_, stays, fun k other live => ?_⟩
  · have get := (old_after (n := 4) bounds (Nat.le_refl 4) op policy unlinked done receipt).2 (same ▸ stays)
    exact get.trans (congrArg some same.symm)
  · have kept : r.committed.acctOrEmpty k = c.acctOrEmpty k := only k fun h => other (List.mem_singleton.mp h)
    have now := (old_after (n := 4) bounds (Nat.le_refl 4) op policy unlinked done k).2
      (fun none => live ((congrArg ChainAcct.lamports kept).symm.trans none))
    refine now.trans ((congrArg some kept).trans ?_)
    cases get : c.accts k with
    | none => simp [Chain.acctOrEmpty, get] at live
    | some a => simp [Chain.acctOrEmpty, get]

/-- `DelayedExitLive`: a request, the waiting time, and the withdrawal of all that was requested. Different: as in
`Live`, and that the shares are worth something is said by the least that is accepted. -/
theorem delayed_exit_live (asks : Request.Promises) (new : Percolator.Insurance.Audit.Withdraw.Promises)
    (kind : PoolKind) (c : Chain) (pid pool receipt owner dex mkt dest mint vault tok core : Pubkey)
    (sg sg' : List Pubkey) (ix ix' : ByteArray) (cpi cpi' : VerifyCpiHandler) (linked linked' : List (List UInt8))
    (slot2 : UInt64) :
    let reqMs := requestWithdrawMetas pool receipt owner mkt
    let ms := withdrawMetas pool receipt owner dex mkt dest mint vault tok core
    let p0 := InsPoolView.readBytes (c.acctOrEmpty pool).data
    let r0 := InsReceiptView.readBytes (c.acctOrEmpty receipt).data
    let req := byteArrayReadU64 ix 1
    let c2 : Chain := { runInsCpiL c pid reqMs sg ix cpi linked with slot := slot2 }
    let pay := payout c2 pool receipt mkt req
    ∀ (bounds : AgaveTxBounds c reqMs sg ix) (op : 0 < ix.size ∧ byteArrayRead ix 0 = 4)
      (policy : CpiPolicyNested pid cpi) (unlinked : PinnedUnlinked linked)
      (bounds' : AgaveTxBounds c2 ms sg' ix') (op' : 0 < ix'.size ∧ byteArrayRead ix' 0 = kind.withdrawOp)
      (policy' : CpiPolicyNested pid cpi') (unlinked' : PinnedUnlinked linked'),
    (ms.map TxAccMeta.key).Nodup → owner ∈ sg → owner ∈ sg' → 9 ≤ ix.size → 17 ≤ ix'.size →
    byteArrayReadU64 ix' 1 = req →
    Old.Withdraw.Ready kind c pid pool receipt owner dex mkt dest mint vault tok core →
    0 < p0.delay → r0.pending = 0 → 0 < req → req ≤ r0.shares → r0.shares ≤ p0.totalShares →
    let r : Request := asCall 4 (ms := reqMs) bounds (Nat.le_refl 4) op policy unlinked
    0 < r.worth → r.worth < 2 ^ 64 →
    c.slot.toNat + p0.delay.toNat < 2 ^ 64 → c.slot.toNat + p0.delay.toNat ≤ slot2.toNat →
    (0 < p0.cooldown → r0.depositSlot.toNat + p0.cooldown.toNat ≤ slot2.toNat) →
    0 < byteArrayReadU64 ix' 9 → byteArrayReadU64 ix' 9 ≤ pay →
    Percolator.Insurance.Audit.Withdraw.CoreAccepts (kind := kind)
      (asCall 10 (ms := ms) bounds' (Nat.le_refl 10) op' policy' unlinked') →
    insCpiOkL c pid reqMs sg ix cpi linked = true ∧
    insCpiOkL c2 pid ms sg' ix' cpi' linked' = true ∧
    Old.Withdraw.Settled kind c2 pid ms sg' ix' cpi' linked' pool receipt mkt dest mint vault core pay
      (withdrawnPool req p0) (withdrawnReceipt p0 req (InsReceiptView.readBytes r.receipt.new.data)) := by
  intro reqMs ms p0 r0 req c2 pay bounds op policy unlinked bounds' op' policy' unlinked' apart signed signed' long
    long' same ready waits none_ h1 h2 h3 r worth fits room over cool least enough accepts
  obtain ⟨all, ⟨p1, p1', p2, p3, p4, p5, p6⟩, size, ⟨r1, r2, r3, r4, r5⟩, byte, token, other, signs, there⟩ := ready
  have writable (k : Pubkey) (h : k ∈ [pool, receipt, mkt, dest, vault]) : metaIsWritable ms k = true := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl <;>
      simp [ms, withdrawMetas, depositMetas, metaIsWritable]
  have poolLives : (c.acctOrEmpty pool).lamports ≠ 0 :=
    there_lives all (writable _ (by simp)) (size ▸ by decide)
  have receiptLives : (c.acctOrEmpty receipt).lamports ≠ 0 :=
    there_lives all (writable _ (by simp)) (r2 ▸ by decide)
  have mktLives : (c.acctOrEmpty mkt).lamports ≠ 0 :=
    there_lives all (writable _ (by simp)) (Nat.lt_of_lt_of_le (by decide) there.2.1)
  have keys : [pool, receipt, owner, dex, mkt, dest, mint, vault, tok, core].Nodup := apart
  have poolNot : pool ≠ receipt := fun e => by simp [e] at keys
  have mktNot : mkt ≠ receipt := fun e => by simp [e] at keys
  have four_ : (reqMs.map TxAccMeta.key).Nodup := by
    refine List.Sublist.nodup ?_ keys
    exact .cons_cons _ (.cons_cons _ (.cons_cons _ (.cons _ (.cons_cons _ (List.nil_sublist _)))))
  have asked : r.ok := (asks.1.2 r).mpr ⟨⟨rfl, long, four_, signed, by
      change metaIsWritable reqMs receipt = true
      simp [reqMs, requestWithdrawMetas, metaIsWritable], ⟨receiptLives, r1, r2, r3⟩, r4, r5,
    ⟨poolLives, p1, size, p2⟩, p5⟩, there, h1, h2, fun none => by
      have := UInt64.le_iff_toNat_le.mp h3
      have := UInt64.le_iff_toNat_le.mp h2
      have := UInt64.lt_iff_toNat_lt.mp h1
      have zero : p0.totalShares.toNat = 0 := congrArg UInt64.toNat none
      simp only [UInt64.toNat_zero] at *
      omega, worth, (lt_iff_ne _).mp waits, none_, fits, room⟩
  obtain ⟨got, stays, kept⟩ := request_leaves asks bounds op policy unlinked asked
  have poolSame : c2.acctOrEmpty pool = c.acctOrEmpty pool := by
    unfold Chain.acctOrEmpty
    rw [show c2.accts pool = c.accts pool from kept pool poolNot poolLives]
  have mktSame : c2.acctOrEmpty mkt = c.acctOrEmpty mkt := by
    unfold Chain.acctOrEmpty
    rw [show c2.accts mkt = c.accts mkt from kept mkt mktNot mktLives]
  have receiptNew : c2.acctOrEmpty receipt = r.receipt.new := by
    unfold Chain.acctOrEmpty
    rw [show c2.accts receipt = some r.receipt.new from got]
  obtain ⟨queued, unlock, _⟩ := asks.2.1 r asked
  obtain ⟨_, _, ⟨_, own, long2, tag⟩, _⟩ := asks.2.2.1 r asked
  have field {β : Type} (f : Rec.Receipt → β) := congrArg f queued
  have ready2 : Old.Withdraw.Ready kind c2 pid pool receipt owner dex mkt dest mint vault tok core := by
    refine ⟨fun k w a get => ?_, ?_, ?_, ?_, ?_, token, other, ?_, ?_⟩
    · by_cases here : k = receipt
      · subst here
        have := got.symm.trans get
        cases this
        exact stays
      · obtain ⟨was, _⟩ := (old_after (n := 4) bounds (Nat.le_refl 4) op policy unlinked asked k).1 a get
        have keep : r.committed.acctOrEmpty k = c.acctOrEmpty k :=
          (asks.2.2.1 r asked).1 k fun h => here (List.mem_singleton.mp h)
        have isA : c.acctOrEmpty k = a := by
          rw [← keep, Chain.acctOrEmpty, was]
        obtain live | same := ((old_after (n := 4) bounds (Nat.le_refl 4) op policy unlinked asked k).1 a get).2
        · exact live
        · exact all k w a same
    · rw [PoolBound, poolSame]
      exact ⟨p1, p1', p2, p3, p4, p5, p6⟩
    · rw [poolSame]
      exact size
    · rw [RecBound, receiptNew]
      exact ⟨own, long2, tag, (field (·.pool)).trans r4, (field (·.owner)).trans r5⟩
    · rw [poolSame]
      exact byte
    · rw [poolSame]
      exact signs
    · unfold Old.Withdraw.Matches
      rw [poolSame, mktSame]
      exact there
  have shares : (InsReceiptView.readBytes r.receipt.new.data).shares = r0.shares := field (·.shares)
  have pending : (InsReceiptView.readBytes r.receipt.new.data).pending = req := field (·.pendingWithdrawShares)
  have deposit : (InsReceiptView.readBytes r.receipt.new.data).depositSlot = r0.depositSlot :=
    field (·.lastDepositSlot)
  have result := live new kind c2 pid pool receipt owner dex mkt dest mint vault tok core sg' ix' cpi' linked' bounds'
    op' policy' unlinked' apart signed' long' ready2
  simp only [same, poolSame, receiptNew, shares, pending, deposit] at result
  exact ⟨(ok_iff (n := 4) bounds (Nat.le_refl 4) op policy unlinked).mp asked, result h1 h2 h3 cool
    (fun _ => ⟨h1, UInt64.le_refl _, UInt64.le_iff_toNat_le.mpr (Nat.le_trans (Nat.le_of_eq unlock) over)⟩) least
    enough accepts⟩

/-! ### `AbstractInsuranceSpecs`, `PromiseInsuranceTxSpecs` and `PromiseCompBackwardSafety`

The timers, the consumed request, the bounds, the named minimum and the market's id are in `cash_only_and_bounds`:
they are its conclusion, on whole transactions. What it does not say is here. -/

def coreOp : PoolKind → UInt8
  | .insurance => 9
  | .buffer => 25

/-- `compiled_withdraw_exact_payout`, `tx_withdraw_exact_payout`: Core is asked for exactly the payout, with the opcode
of the kind (9, or 25 as in `compiled_buffer_pool_withdraw_cpi_op25`), and only when the market is the pool's own
(`compiled_withdraw_live_binds_marketId`). -/
theorem asks_for_the_payout (new : Percolator.Insurance.Audit.Withdraw.Promises) (ok : d.ok) :
    Matches d.c d.pool.key d.mkt.key ∧ ∃ made, d.calls = [made] ∧ made.Is d.core.key d.asked
      (coreOp kind ::
        u64ToLeBytes (payout d.c d.pool.key d.receipt.key d.mkt.key (byteArrayReadU64 d.ix 1))) := by
  obtain ⟨formed, lives, due, _⟩ := (new.1.2 d).1 ok
  have byte := formed.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have same : payout d.c d.pool.key d.receipt.key d.mkt.key (byteArrayReadU64 d.ix 1) = UInt64.ofNat d.payout := by
    rw [← payout_eq d byte lives.2 due, UInt64.ofNat_toNat]
  rw [same]
  refine ⟨lives.2, ?_⟩
  have asks := new.2.2.1 d ok
  unfold Percolator.Insurance.Audit.Withdraw.request at asks
  cases kind
  all_goals exact asks

/-- `tx_insWithdraw_refines_insPoolStep`, also for a buffer pool (`compiled_buffer_pool_withdraw_cpi_op25`): cash,
lent money, shares and whether the market is resolved make one step, and a share of those who stay is worth no less. -/
theorem is_a_pool_step (new : Percolator.Insurance.Audit.Withdraw.Promises) (ok : d.ok) (deployed : d.CoreIsDeployed)
    (some_stay : d.shares < d.total) (bps : Nat) :
    let state (m : Percolator.Rec.Market) (shares : UInt64) :=
      (cashIn kind m, m.insFronted.toNat, shares.toNat, decide (m.status = STATUS_RESOLVED))
    let old := state d.mkt.before d.pool.before.totalShares
    let now := state (marketAt d.committed d.mkt.key) d.pool.after.totalShares
    Percolator.Insurance.Old.Withdraw.InsPoolStep bps old now ∧ old.1 * now.2.2.1 ≤ now.1 * old.2.2.1 ∧
      (old.1 + old.2.1) * now.2.2.1 ≤ (now.1 + now.2.1) * old.2.2.1 := by
  obtain ⟨_, less, only, _⟩ := new.2.2.2.2.2.2.2.2.1 d ok deployed
  have shares := (new.2.2.2.1 d ok).2.1
  have stay := (new.2.2.2.2.2.1 d ok).2
  have cashNow : cashIn kind (marketAt d.committed d.mkt.key) = d.cash - d.payout := by
    omega
  have sharesNow : d.pool.after.totalShares.toNat = d.pool.before.totalShares.toNat - d.shares := by
    change _ = d.pool.before.totalShares.toNat at shares
    omega
  have same : (marketAt d.committed d.mkt.key).insFronted = d.mkt.before.insFronted ∧
      (marketAt d.committed d.mkt.key).status = d.mkt.before.status := by
    cases kind
    all_goals
      have field {β : Type} (f : Percolator.Rec.Market → β) := congrArg f only
      exact ⟨field (·.insFronted), field (·.status)⟩
  have step : d.payout ≤ d.shares * d.cash / d.total := by
    unfold Percolator.Insurance.Audit.Withdraw.payout
    dsimp only
    split
    · exact Nat.min_le_left _ _
    · exact Nat.le_refl _
  have kept : d.cash * d.pool.after.totalShares.toNat ≤
      cashIn kind (marketAt d.committed d.mkt.key) * d.pool.before.totalShares.toNat := by
    rw [sharesNow, cashNow]
    exact stay
  have fewer : d.pool.after.totalShares.toNat ≤ d.pool.before.totalShares.toNat := by omega
  dsimp only
  rw [same.1, same.2]
  refine ⟨?_, kept, ?_⟩
  · rw [cashNow, sharesNow]
    exact .withdraw _ _ _ _ _ _ some_stay step
  · change (d.cash + _) * _ ≤ (_ + _) * _
    rw [Nat.add_mul, Nat.add_mul]
    exact Nat.add_le_add kept (Nat.mul_le_mul_left _ fewer)

/-- `TAG_BUF_POOL ≠ TAG_INS_POOL` -/
theorem kinds_differ : PoolKind.buffer.tag ≠ PoolKind.insurance.tag := by decide
end Percolator.Insurance.Derive.DeriveWithdraw

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Insurance.Derive.DeriveWithdraw."
