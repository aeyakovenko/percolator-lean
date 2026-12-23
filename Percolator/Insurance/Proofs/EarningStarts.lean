import Percolator.Insurance.Proofs.DepositFrame
import Percolator.Insurance.Proofs.ExitFrames
import Percolator.Insurance.Proofs.InsuranceCoreDistinct

/-!
# Percolator.Insurance.Proofs.EarningStarts

`EarningStartsNow`, one operation after the other.
-/
set_option autoImplicit false

namespace Percolator.Insurance.Proofs.EarningStarts

open LeanSVM LeanSVM.Verify LeanSVM.Verify.ConstructiveChainAuto LeanSVM.Verify.HandlerContract
open Percolator Percolator.InsuranceModule Percolator.Insurance.Audit

variable {c c' : Chain} {pid k : Pubkey}

/-- The promise about one address. -/
def Good (c c' : Chain) (pid k : Pubkey) : Prop := ∀ new, receiptIn c' pid k = some new →
  (new.startSlot = c.slot ∨
    ∃ old, receiptIn c pid k = some old ∧ new.startSlot = old.startSlot ∧ new.earning ≤ old.earning) ∧
  ∀ old, receiptIn c pid k = some old → new.pool = old.pool

theorem receiptIn_some {r : InsReceiptView} : receiptIn c pid k = some r ↔ ∃ a, c.accts k = some a ∧
    a.owner = pid ∧ a.data.size = InsRecOff.size.toNat ∧ r = InsReceiptView.readBytes a.data ∧
    r.magic = MAGIC_INS_RECPT := by
  unfold receiptIn
  cases get : c.accts k with
  | none => simp
  | some a =>
    simp only [Option.bind_eq_bind, Option.bind_some, Option.some.injEq]
    constructor
    · intro h
      split at h
      · next is =>
        cases h
        exact ⟨a, rfl, is.1, is.2.1, rfl, is.2.2⟩
      · cases h
    · rintro ⟨_, rfl, own, size, rfl, tag⟩
      exact ite_eq_left ⟨own, size, tag⟩

theorem good_of_eq (same : receiptIn c' pid k = receiptIn c pid k) : Good c c' pid k := by
  intro new is
  rw [same] at is
  refine ⟨.inr ⟨new, is, rfl, Nat.le_refl _⟩, fun old was => ?_⟩
  cases is.symm.trans was
  rfl

theorem good_of_accts (same : c'.accts k = c.accts k) : Good c c' pid k :=
  good_of_eq (by simp only [receiptIn, same])

/-- An account of the program that keeps its data. -/
theorem good_of_data {a a' : ChainAcct} (get : c.accts k = some a) (now : c'.accts k = some a')
    (own : a.owner = pid) (own' : a'.owner = pid) (data : a'.data = a.data) : Good c c' pid k :=
  good_of_eq (by simp only [receiptIn, get, now, Option.bind_eq_bind, Option.bind_some, own, own', data])

/-- An account that is no receipt afterwards. -/
theorem good_of_not {a' : ChainAcct} (now : c'.accts k = some a')
    (not_ : a'.owner = pid → (InsReceiptView.readBytes a'.data).magic ≠ MAGIC_INS_RECPT) : Good c c' pid k := by
  intro new is
  obtain ⟨_, get, own, _, rfl, tag⟩ := receiptIn_some.mp is
  cases now.symm.trans get
  exact absurd tag (not_ own)

/-- The receipt that an operation writes. -/
theorem good_of_view {a' : ChainAcct} (now : c'.accts k = some a')
    (pool : (InsReceiptView.readBytes (c.acctOrEmpty k).data).magic = MAGIC_INS_RECPT →
      (InsReceiptView.readBytes a'.data).pool = (InsReceiptView.readBytes (c.acctOrEmpty k).data).pool)
    (start : (InsReceiptView.readBytes a'.data).startSlot = c.slot ∨
      ∃ old, receiptIn c pid k = some old ∧ (InsReceiptView.readBytes a'.data).startSlot = old.startSlot ∧
        (InsReceiptView.readBytes a'.data).earning ≤ old.earning) : Good c c' pid k := by
  intro new is
  obtain ⟨_, get, _, _, rfl, _⟩ := receiptIn_some.mp is
  cases now.symm.trans get
  refine ⟨start, fun old was => ?_⟩
  obtain ⟨a, before, _, _, rfl, tag⟩ := receiptIn_some.mp was
  rw [ExitFrames.of_empty before] at pool
  exact pool tag

private theorem readOnly_same {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {cpi : VerifyCpiHandler}
    (fixed : metaIsWritable ms k = false) : (runInsCpi c pid ms sg ix cpi).accts k = c.accts k := by
  unfold runInsCpi executeChainTxnWithCpi
  dsimp only
  cases run : InsuranceModule.dispatch ACC_MEM_LO (serializeTxWithCpi c ms sg ix pid cpi) with
  | err _ _ => rfl
  | ok _ post => exact commitTx_readOnly_eq c ms sg post fixed

/-- An account that a call into Core could change, but which is not the pool or the receipt of the operation. -/
private theorem good_of_frame {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {cpi : VerifyCpiHandler}
    (live : InsLive c ms)
    (ours : ∀ a, c.accts k = some a → a.owner = pid → a.lamports ≠ 0 →
      ∃ a', (runInsCpi c pid ms sg ix cpi).accts k = some a' ∧ a'.owner = pid ∧ a'.data = a.data)
    (others : (∀ a, c.accts k = some a → a.owner ≠ pid) →
      ∀ a', (runInsCpi c pid ms sg ix cpi).accts k = some a' → a'.owner ≠ pid) :
    Good c (runInsCpi c pid ms sg ix cpi) pid k := by
  cases wr : metaIsWritable ms k with
  | false => exact good_of_accts (readOnly_same wr)
  | true =>
    by_cases mine : ∃ a, c.accts k = some a ∧ a.owner = pid
    · obtain ⟨a, get, own⟩ := mine
      obtain ⟨a', now, own', data⟩ := ours a get own (live k wr a get)
      exact good_of_data get now own own' data
    · intro new is
      obtain ⟨a', now, own', _⟩ := receiptIn_some.mp is
      exact absurd own' (others (fun a get own => mine ⟨a, get, own⟩) a' now)

private theorem pool_no_receipt : MAGIC_INS_POOL ≠ MAGIC_INS_RECPT := by decide

theorem good_exit {sg : List Pubkey} (did : ExitFrames.Exit c c' pid sg) : Good c c' pid k := by
  obtain ⟨j, r, r', R, how⟩ := did
  by_cases here : k = j
  · subst here
    have old : receiptIn c pid k = some (InsReceiptView.readBytes r.data) :=
      receiptIn_some.mpr ⟨r, R.old, R.owned, R.size, rfl, R.tag⟩
    refine good_of_view R.new (fun _ => ?_) (R.start'.imp_right fun ⟨same, less⟩ => ⟨_, old, same, less⟩)
    rw [ExitFrames.of_empty R.old]
    exact R.pool'
  rcases how with ⟨_, rest⟩ | ⟨p, p', P, _, rest⟩
  · exact good_of_accts (rest k here)
  · by_cases pool : k = (InsReceiptView.readBytes r.data).pool
    · subst pool
      refine good_of_not P.new fun _ tag => pool_no_receipt (Eq.trans ?_ tag)
      have kept := congrArg InsPoolView.magic P.view'
      exact (kept.trans P.tag).symm
    · exact good_of_accts (rest k here pool)

theorem earning_starts_now : EarningStartsNow := by
  intro c pid ms sg ix cpi k new S live nz apart noForge plain
  suffices good : Good c (runInsCpi c pid ms sg ix cpi) pid k from good new
  by_cases ok : insCpiOk c pid ms sg ix cpi = true
  case neg =>
    refine good_of_accts (congrFun ?_ k)
    unfold runInsCpi executeChainTxnWithCpi
    dsimp only
    cases run : InsuranceModule.dispatch ACC_MEM_LO (serializeTxWithCpi c ms sg ix pid cpi) with
    | err _ _ => rfl
    | ok _ _ => exact absurd (by simp [insCpiOk, Contract.succeeded, run]) ok
  have long : 0 < ix.size := Nat.pos_of_ne_zero fun none_ => by
    rw [dispatch_rejects_unknown_opcode c pid ms sg ix cpi S (.inl none_)] at ok
    cases ok
  rcases RecordRun.opcode_of_ok (pid := pid) (cpi := cpi) (linked := []) S.bounds long ok with
    op | op | op | op | op
  · -- `InitPool`
    cases plain long op
    obtain ⟨pool, payer, _, _, _, _, _, _, p', accounts, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
      now, _, _, _, view, rest⟩ := initPoolCreatesBoundPool_proved c pid ms sg ix S live long op ok
    obtain ⟨pool₂, payer₂, _, accounts₂, _, paid, foreign⟩ := op0_payer_frame S live nz long op ok
    rw [accounts] at accounts₂
    obtain ⟨rfl, tail⟩ := List.cons.inj accounts₂
    obtain ⟨rfl, _⟩ := List.cons.inj tail
    change Good c (runIns c pid ms sg ix) pid k
    by_cases isPool : k = pool.key
    · subst isPool
      refine good_of_not now fun _ tag => pool_no_receipt (Eq.trans ?_ tag)
      exact (congrArg InsPoolView.magic view).symm
    by_cases isPayer : k = payer.key
    · subst isPayer
      intro new is
      obtain ⟨a', get', own', _⟩ := receiptIn_some.mp is
      by_cases mine : ∃ a, c.accts payer.key = some a ∧ a.owner = pid
      · obtain ⟨a, get, own⟩ := mine
        exact good_of_data get get' own own' (paid a a' get get').2 new is
      · exact absurd own' (foreign (fun a get own => mine ⟨a, get, own⟩) a' get')
    · exact good_of_accts (rest k isPool isPayer)
  · -- `Deposit`
    obtain ⟨pool, receipt, owner, dex, mkt, src, mint, vault, tok, core, rest, minted, total, accounts, _, _, _, _,
      _, _, _, _, _, first, _, _, _, _, _, _, _, ⟨_, view⟩, other, _⟩ := deposited_unlinked S.bounds long op ok
    obtain ⟨pool₂, receipt₂, _, _, _, _, _, _, _, core₂, _, p', r', accounts₂, getP, getR, _, _, tagP, _, _, _, _,
      _, _, frame⟩ := op1_slot_frame S nz long op ok
    have both := accounts.symm.trans accounts₂
    simp only [List.cons.injEq] at both
    obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := both
    rw [ExitFrames.of_empty getR] at view
    by_cases isPool : k = pool.key
    · subst isPool
      exact good_of_not getP fun _ tag => pool_no_receipt (Eq.trans tagP.symm tag)
    by_cases isReceipt : k = receipt.key
    · subst isReceipt
      refine good_of_view getR (fun tag => ?_) (.inl (by rw [view]))
      rw [ite_eq_right (by rw [tag]; decide)] at first
      rw [view]
      exact first.2.2.2.1.symm
    · obtain ⟨ours, others⟩ := frame other.symm k isPool isReceipt
      exact good_of_frame live ours (others (noForge long (by rw [op]; decide)))
  · -- `Withdraw`
    obtain ⟨pool, receipt, owner, dex, mkt, dest, mint, vault, tok, core, rest, p', r', accounts, _, _, boundP,
      boundR, _, most, _, _, queue, _, _, _, _, _, getP, getR, viewP, viewR, _⟩ :=
      withdraw_cash_only_and_bounds c pid ms sg ix cpi S live long op ok
    obtain ⟨pool₂, receipt₂, _, _, _, _, _, _, _, core₂, _, _, _, accounts₂, _, _, frame⟩ :=
      op2_slot_frame S live nz long op ok
    have both := accounts.symm.trans accounts₂
    simp only [List.cons.injEq] at both
    obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := both
    have other : pid ≠ core.key := by
      obtain ⟨p, get, same⟩ := acct_some_of_owner_ne_zero nz boundP.1
      have ne := apart pool.key p get (same ▸ boundP.1) (same ▸ boundP.2.1) (same ▸ boundP.2.2.1)
      rw [← same, boundP.2.2.2.1] at ne
      exact ne.symm
    by_cases isPool : k = pool.key
    · subst isPool
      refine good_of_not getP fun _ tag => pool_no_receipt (Eq.trans ?_ tag)
      exact ((congrArg InsPoolView.magic viewP).trans boundP.2.2.1).symm
    by_cases isReceipt : k = receipt.key
    · subst isReceipt
      obtain ⟨r, get, same⟩ := acct_some_of_owner_ne_zero nz boundR.1
      have old : receiptIn c pid receipt.key = some (InsReceiptView.readBytes (c.acctOrEmpty receipt.key).data) :=
        receiptIn_some.mpr ⟨r, get, same ▸ boundR.1, same ▸ boundR.2.1, by rw [same], boundR.2.2.1⟩
      refine good_of_view getR (fun _ => by rw [viewR]; rfl) (.inr ⟨_, old, by rw [viewR]; rfl, ?_⟩)
      rw [viewR]
      generalize InsReceiptView.readBytes (c.acctOrEmpty receipt.key).data = old at most queue
      generalize InsPoolView.readBytes (c.acctOrEmpty pool.key).data = p at queue
      generalize byteArrayReadU64 ix 1 = burn at most queue
      have shares := UInt64.toNat_sub_of_le _ _ most
      unfold withdrawnReceipt InsReceiptView.earning
      dsimp only
      rw [shares]
      split
      · next waits =>
        have pending := UInt64.toNat_sub_of_le _ _ (queue waits).2.1
        have fits := UInt64.le_iff_toNat_le.mp (queue waits).2.1
        rw [pending]
        omega
      · omega
    · obtain ⟨ours, others⟩ := (frame other).2.2.2.2 k isPool isReceipt
      exact good_of_frame live ours (others (noForge long (by rw [op]; decide)))
  · -- `CloseReceipt`
    obtain ⟨okSame, after⟩ := op3_cpi_agnostic (cpi := cpi) S long op
    have ok₃ := okSame.symm.trans ok
    obtain ⟨receipt, owner, rest, accounts, _, _, ownR, _, _, _, _, gone, credit, others⟩ :=
      closeReceiptReapsEmptyAndRefundsRent_proved.2 c pid ms sg ix S live long op ok₃
    obtain ⟨noWrap, writable⟩ := op3_lamports_no_wrap S long op ok₃ accounts
    obtain ⟨r, get, same⟩ := acct_some_of_owner_ne_zero nz ownR
    have some_ : (c.acctOrEmpty owner.key).lamports + (c.acctOrEmpty receipt.key).lamports ≠ 0 := by
      intro zero
      have sum := u64_add_toNat_noWrap noWrap
      rw [zero, UInt64.toNat_zero, same] at sum
      exact live receipt.key writable r get (UInt64.toNat_inj.mp (by
        change r.lamports.toNat = 0
        omega))
    by_cases isReceipt : k = receipt.key
    · subst isReceipt
      intro new is
      obtain ⟨_, now, _⟩ := receiptIn_some.mp is
      rw [after, gone] at now
      cases now
    by_cases isOwner : k = owner.key
    · subst isOwner
      intro new is
      obtain ⟨a', now, own', _⟩ := receiptIn_some.mp is
      have paid := now
      rw [after, credit some_] at paid
      cases paid
      obtain ⟨a, was, eq⟩ := acct_some_of_owner_ne_zero nz own'
      exact good_of_data was now (eq ▸ own') own' (by rw [eq]) new is
    · exact good_of_accts (by rw [after, others k isReceipt isOwner])
  · -- `RequestWithdraw`, `CancelWithdraw`, `Forfeit`
    exact good_exit (ExitFrames.exit_of_ok (pid := pid) (cpi := cpi) (linked := []) live S.bounds long op ok)

end Percolator.Insurance.Proofs.EarningStarts

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Insurance.Proofs.EarningStarts."
