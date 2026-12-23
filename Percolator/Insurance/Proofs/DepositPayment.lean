import LeanSVM.Verify.DslAuto
import LeanSVM.Verify.TransactionDsl
import Percolator.Insurance.Proofs.DepositStages

/-!
# Percolator.Insurance.Proofs.DepositPayment

Op 1 `Deposit`: the one call a successful deposit makes (`DepositAsksCoreForPayment`), and what Core cannot touch.
-/
set_option autoImplicit false

namespace Percolator.Insurance.Proofs.DepositPayment

open LeanSVM LeanSVM.Input LeanSVM.Verify LeanSVM.Verify.VerifiedHandler LeanSVM.Verify.VerifiedCpiHandler
open LeanSVM.Verify.HandlerContract LeanSVM.Verify.MathSpecs LeanSVM.Verify.FrameAuto LeanSVM.Verify.TxCommitFrame
open LeanSVM.Verify.DslBoundCpiExt LeanSVM.Verify.DslCpiBind
open Percolator Percolator.InsuranceModule Percolator.InsuranceModule.Deposit
open DepositRun CallRecord DepositStages Percolator.Insurance.Audit

variable {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {pid : Pubkey}
  {cpi : VerifyCpiHandler} {post : SvmState} {hB : AgaveTxBounds c ms sg ix} {N : Named hB pid}
  {a : DepositRead} {b : DepositPlan} {mid t : SvmState}

/-- Address of named account `i`. -/
abbrev addr (hB : AgaveTxBounds c ms sg ix) (pid : Pubkey) (i : Fin 10) : Ptr := (slots hB pid).slotPtr i.val

theorem addr_facts (N : Named hB pid) (i : Fin 10) :
    ConstructiveChainAuto.SlotFacts (slots hB pid) i.val (Nat.lt_of_lt_of_le i.isLt N.len) :=
  ConstructiveChainAuto.slotFacts (slots hB pid) _ (N.full i)

theorem addr_lo (N : Named hB pid) (i : Fin 10) : ACC_MEM_LO.toNat ≤ (addr hB pid i).toNat :=
  ((slots hB pid).slot_info (N.full i)).1

theorem addr_fits (N : Named hB pid) (i : Fin 10) :
    (addr hB pid i).toNat + 88 + ((named N).acct i).data.size + ABI.maxPermittedDataIncrease.toNat < 2 ^ 64 :=
  (addr_facts N i).fits

/-- The full window of an account: header, data and room to grow. -/
def InWindow (N : Named hB pid) (i : Fin 10) (x : Ptr) : Prop :=
  (addr hB pid i).toNat ≤ x.toNat ∧ x.toNat < (addr hB pid i).toNat + 88 +
    ((named N).acct i).data.size + ABI.maxPermittedDataIncrease.toNat

theorem windows_disjoint {i j : Fin 10} (ne : i ≠ j) {x : Ptr} (hi : InWindow N i x) (hj : InWindow N j x) :
    False := by
  have h : (addr hB pid i).toNat + 88 + ((named N).acct i).data.size + ABI.maxPermittedDataIncrease.toNat ≤
        (addr hB pid j).toNat ∨
      (addr hB pid j).toNat + 88 + ((named N).acct j).data.size + ABI.maxPermittedDataIncrease.toNat ≤
        (addr hB pid i).toNat :=
    slotDisjoint (b := slots hB pid) (i := prefixIndex 10 N.len i) (j := prefixIndex 10 N.len j)
      (fun h => ne (Fin.ext (Fin.mk.inj h))) (N.full i) (N.full j)
  have hi1 := hi.1
  have hi2 := hi.2
  have hj1 := hj.1
  have hj2 := hj.2
  omega

theorem data_at (N : Named hB pid) (i : Fin 10) :
    ((slots hB pid).dataPtr i.val).toNat = (addr hB pid i).toNat + 88 :=
  dataPtr_toNat_of_lt (by
    have := addr_fits N i
    change (addr hB pid i).toNat + 88 < 2 ^ 64
    omega)

theorem room : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl

/-- Core is called with the accounts as the runtime laid them out: our writes stay inside our own data. -/
theorem mid_same (M : Mid N a b mid) {i : Fin 10} {x : Ptr} (hIn : InWindow N i x)
    (h : x.toNat < (addr hB pid i).toNat + 88 ∨ i ≠ pool ∧ i ≠ receipt) :
    mid.mem x = (slots hB pid).sPre.mem x := by
  have hRoom := room
  have hP := data_at N pool
  have hR := data_at N receipt
  have hFit := addr_fits N pool
  have hTot : ((slots hB pid).dataPtr 0 + InsPoolOff.totalShares).toNat = ((slots hB pid).dataPtr 0).toNat + 16 :=
    u64_add_toNat_noWrap (by
      change ((slots hB pid).dataPtr 0).toNat = _ at hP
      change _ + 16 < _
      omega)
  have hLo := addr_lo N i
  have hStack : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
  have hIn1 := hIn.1
  change ((slots hB pid).dataPtr 0).toNat = _ at hP
  change ((slots hB pid).dataPtr 1).toNat = _ at hR
  refine M.mem x (by omega) (fun hx => ?_) fun hx => ?_
  · have h1 := hx.1
    have h2 := hx.2
    have hOther : InWindow N pool x := ⟨by omega, by omega⟩
    by_cases hi : i = pool
    · subst hi
      rcases h with h | h
      · omega
      · exact h.1 rfl
    · exact windows_disjoint hi hIn hOther
  · have h1 := hx.1
    have h2 := hx.2
    have hSize : InsRecOff.size.toNat = 136 := rfl
    have hOther : InWindow N receipt x := ⟨by omega, by omega⟩
    by_cases hi : i = receipt
    · subst hi
      rcases h with h | h
      · omega
      · exact h.2 rfl
    · exact windows_disjoint hi hIn hOther

theorem key_at (N : Named hB pid) (i : Fin 10) :
    (AccountView.keyPtr (addr hB pid i)).toNat = (addr hB pid i).toNat + 8 :=
  keyPtr_toNat_of_lt (by
    have := addr_fits N i
    omega)

theorem mid_len (M : Mid N a b mid) (i : Fin 10) :
    (mid.readU64 (addr hB pid i + ABI.accDataLenOffset)).toNat = ((named N).acct i).data.size := by
  have hFit := addr_fits N i
  have h80 : (addr hB pid i + ABI.accDataLenOffset).toNat = (addr hB pid i).toNat + 80 :=
    u64_add_ofNat_toNat_noWrap (k := 80) (by omega)
  have hEq : mid.readU64 (addr hB pid i + ABI.accDataLenOffset) =
      (slots hB pid).sPre.readU64 (addr hB pid i + ABI.accDataLenOffset) :=
    readU64_eq_of_memEqRange (by omega) fun x hx => by
      have h1 := hx.1
      have h2 := hx.2
      have h8 : (8 : UInt64).toNat = 8 := rfl
      exact mid_same M (i := i) ⟨by omega, by omega⟩ (Or.inl (by omega))
  rw [hEq]
  refine (congrArg UInt64.toNat (addr_facts N i).dataLen).trans ?_
  change (UInt64.ofNat ((named N).acct i).data.size).toNat = _
  rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]

/-- Core cannot reach the front of an account's window (marker, flags, key), nor an account we did not pass. -/
theorem off_sent (M : Mid N a b mid) {slot : UInt64} {i : Fin 10} {x : Ptr} (hIn : InWindow N i x)
    (h : x.toNat < (addr hB pid i).toNat + 40 ∨ i ≠ dex ∧ i ≠ mkt ∧ i ≠ owner ∧ i ≠ src ∧ i ≠ mint ∧
      i ≠ vault ∧ i ≠ token) :
    OffAccounts mid (cursor N) (depositCpi.entries a slot b) x := by
  intro e he
  have hLen := mid_len M e.1
  have hMax : MAX_PERMITTED_DATA_INCREASE.toNat = ABI.maxPermittedDataIncrease.toNat := rfl
  change x.toNat < (addr hB pid e.1).toNat + 40 ∨ (addr hB pid e.1).toNat + 88 +
    (mid.readU64 (addr hB pid e.1 + ABI.accDataLenOffset)).toNat + _ ≤ x.toNat
  rw [hLen, hMax]
  by_cases hEq : i = e.1
  · subst hEq
    rcases h with h | h
    · exact Or.inl h
    · exfalso
      simp only [depositCpi, BoundCpiSpecExt.unsigned, BoundEntries.cons, BoundEntries.nil, List.mem_cons,
        List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals simp at h
  · by_cases hLt : x.toNat < (addr hB pid e.1).toNat + 40
    · exact Or.inl hLt
    · by_cases hGe : (addr hB pid e.1).toNat + 88 + ((named N).acct e.1).data.size +
          ABI.maxPermittedDataIncrease.toNat ≤ x.toNat
      · exact Or.inr hGe
      · exact (windows_disjoint hEq hIn ⟨by omega, by omega⟩).elim

/-- The program key Core's address is compared with is the one stored in the pool. -/
theorem mid_target (M : Mid N a b mid) (hSize : InsPoolOff.size.toNat ≤ ((named N).acct pool).data.size) :
    (LeanSVM.Verify.DslBoundCpiExt.TargetKey.field pool InsPoolOff.percolatorProg).read mid (cursor N) =
      (DepositMeaning.poolOf (named N)).core := by
  have hFit := addr_fits N pool
  have hRoom := room
  have hP : ((slots hB pid).dataPtr 0).toNat = (addr hB pid pool).toNat + 88 := data_at N pool
  have hR : ((slots hB pid).dataPtr 1).toNat = (addr hB pid receipt).toNat + 88 := data_at N receipt
  have hLo := addr_lo N pool
  have hStack : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
  have hSz : InsPoolOff.size.toNat = 168 := rfl
  have hAt : ((slots hB pid).dataPtr 0 + InsPoolOff.percolatorProg).toNat = ((slots hB pid).dataPtr 0).toNat + 24 :=
    u64_add_toNat_noWrap (by
      change _ + 24 < _
      omega)
  have hTot : ((slots hB pid).dataPtr 0 + InsPoolOff.totalShares).toNat = ((slots hB pid).dataPtr 0).toNat + 16 :=
    u64_add_toNat_noWrap (by
      change _ + 16 < _
      omega)
  have hOld : readPubkey (slots hB pid).sPre ((slots hB pid).dataPtr 0 + InsPoolOff.percolatorProg) =
      byteArrayReadPubkey ((named N).acct pool).data InsPoolOff.percolatorProg.toNat :=
    (addr_facts N pool).readPubkey _ (by
      change 24 + 32 ≤ ((named N).acct pool).data.size
      omega)
  refine Eq.trans ?_ hOld
  change readPubkey mid ((slots hB pid).dataPtr 0 + InsPoolOff.percolatorProg) = _
  refine readPubkey_eq_of_memEqRange (by omega) fun x hx => M.mem x ?_ (fun h => ?_) fun h => ?_
  all_goals
    have h1 : ((slots hB pid).dataPtr 0 + InsPoolOff.percolatorProg).toNat ≤ x.toNat := hx.1
    have h2 : x.toNat < ((slots hB pid).dataPtr 0 + InsPoolOff.percolatorProg).toNat + 32 := hx.2
  · omega
  · have := h.2
    omega
  · have h3 := h.1
    have h4 := h.2
    have hSize' : InsRecOff.size.toNat = 136 := rfl
    exact windows_disjoint (N := N) (i := pool) (j := receipt) (by decide) (x := x) ⟨by omega, by omega⟩
      ⟨by omega, by omega⟩

/-- The call as the handler makes it. -/
theorem core_invoked {slot : UInt64} (hCall : depositCpi.toAfter a slot b (cursor N) mid = .ok () t) :
    invokeBoundExt (.field pool InsPoolOff.percolatorProg) 544 72 (addr hB pid core) (depositCpi.data a slot b)
      (depositCpi.entries a slot b) none (cursor N) IErr.progMismatch mid = .ok () t := hCall

/-- What Core cannot touch, whatever it does. -/
theorem core_kept (M : Mid N a b mid) {slot : UInt64}
    (hCall : depositCpi.toAfter a slot b (cursor N) mid = .ok () t) (i : Fin 10) (x : Ptr) (hIn : InWindow N i x)
    (h : x.toNat < (addr hB pid i).toNat + 40 ∨ i ≠ dex ∧ i ≠ mkt ∧ i ≠ owner ∧ i ≠ src ∧ i ≠ mint ∧ i ≠ vault ∧
      i ≠ token) : t.mem x = mid.mem x := by
  have hStack : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
  have hCoreKey := key_at N core
  have hCoreLo := addr_lo N core
  have hCoreFit := addr_fits N core
  have hSp := M.sp
  have h1 := hIn.1
  have hLo := addr_lo N i
  have hTop : (STACK_MEM_HI - 40).toNat ≤ STACK_MEM_HI.toNat := by decide
  refine call_keeps (by decide) (by exact (show 9 ≤ 72 by decide)) (by decide)
    (by exact (show 40 + 72 * 7 ≤ 544 by decide)) (by
      rw [hSp]
      decide) (by
      intro e _
      have hLen := mid_len M e.1
      have hFit := addr_fits N e.1
      have hMax : MAX_PERMITTED_DATA_INCREASE.toNat = ABI.maxPermittedDataIncrease.toNat := rfl
      refine ⟨addr_lo N e.1, ?_⟩
      change (addr hB pid e.1).toNat + 88 + (mid.readU64 (addr hB pid e.1 + ABI.accDataLenOffset)).toNat + _ < _
      rw [hLen, hMax]
      exact hFit) (by
      rw [hSp]
      change _ ≤ (AccountView.keyPtr (addr hB pid core)).toNat ∧ (AccountView.keyPtr (addr hB pid core)).toNat + 32 ≤ _
      omega) (core_invoked hCall) (by
      rw [hSp]
      omega) (off_sent M hIn h)

/-- The called program is the one the pool names. -/
theorem core_key (M : Mid N a b mid) (hSize : InsPoolOff.size.toNat ≤ ((named N).acct pool).data.size)
    {slot : UInt64} (hCall : depositCpi.toAfter a slot b (cursor N) mid = .ok () t) :
    (DepositMeaning.poolOf (named N)).core = (named N).key core := by
  have hK := key_at N core
  have hFit := addr_fits N core
  refine (mid_target M hSize).symm.trans ((program_wanted (core_invoked hCall)).symm.trans ?_)
  refine Eq.trans ?_ (addr_facts N core).key
  refine readPubkey_eq_of_memEqRange (by omega) fun x hx => ?_
  have h1 : (AccountView.keyPtr (addr hB pid core)).toNat ≤ x.toNat := hx.1
  have h2 : x.toNat < (AccountView.keyPtr (addr hB pid core)).toNat + 32 := hx.2
  exact mid_same M (i := core) ⟨by omega, by omega⟩ (Or.inl (by omega))

theorem deposit_safe : deposit.toCpiUpdate2.Safe := by dsl_safe deposit

/-- The one call of a successful deposit, as it was when it was made. -/
theorem one_call {linked : List (List UInt8)} (hB : AgaveTxBounds c ms sg ix) (hPos : 0 < ix.size)
    (hOp : byteArrayRead ix 0 = 1) (hOk : dispatch ACC_MEM_LO (start c ms sg ix pid cpi linked) = .ok () post) :
    ∃ (N : Named hB pid) (a : DepositRead) (made : CpiCall), depositRead.eval (named N) = .ok a ∧
      post.cpiCalls = [made] ∧ made.Is ((named N).key core)
        [((named N).key dex, true, false), ((named N).key mkt, true, false), ((named N).key owner, false, true),
          ((named N).key src, true, false), ((named N).key mint, false, false), ((named N).key vault, true, false),
          ((named N).key token, false, false)] (a.op :: u64ToLeBytes a.amount) := by
  have hRun := (dispatch_eq_at (pid := pid) (st := start c ms sg ix pid cpi linked) hB rfl hPos hOp).symm.trans hOk
  rw [handleDeposit_eq] at hRun
  obtain ⟨_, hRun⟩ := CheckedDispatch.exactly_ok (pid := pid) hB (by exact rfl) hRun
  have N : Named hB pid := named_of_ok hB (by exact rfl) hRun
  obtain ⟨_, a, _, made, _, hRead, _, hOne, hIs⟩ := VerifiedCpiHandler2.call_of_entry deposit (spec := depositCpi)
    (rest := fun a _ b => log64 EVT_INS_DEPOSIT a.amount b.minted b.newTotal a.nav) (fun _ _ _ _ => rfl)
    (fun _ _ _ _ _ _ run => by
      cases run
      rfl) deposit_bounded deposit_safe (by decide) (fun _ _ _ => show 9 ≤ 72 by decide) (by decide)
    (fun _ _ _ => show 40 + 72 * 7 ≤ 544 by decide) (fun _ _ _ => show STACK_MEM_LO.toNat + (72 : UInt64).toNat +
      (0 : UInt64).toNat + (544 : UInt64).toNat ≤ (STACK_MEM_HI - 40).toNat by decide) PErr.aliasedAccounts hB
    (returns := (serializeTxWithCpi c ms sg ix pid cpi).cpiReturnDataHandler) hRun
  exact ⟨N, a, made, hRead, hOne, hIs⟩

theorem split_ten (h : 10 ≤ ms.length) : ∃ m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 rest,
    ms = m0 :: m1 :: m2 :: m3 :: m4 :: m5 :: m6 :: m7 :: m8 :: m9 :: rest := by
  match ms, h with
  | m0 :: m1 :: m2 :: m3 :: m4 :: m5 :: m6 :: m7 :: m8 :: m9 :: rest, _ =>
    exact ⟨m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, rest, rfl⟩

end Percolator.Insurance.Proofs.DepositPayment
