import Percolator.Governance.Proofs.Lock
import LeanSVM.Verify.TransactionHandlerWorks

/-!
# Proofs that Ops 1 and 2 work
-/
set_option autoImplicit false

namespace Percolator.Governance.Proofs.Lock
open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.VerifiedHandler LeanSVM.Verify.VerifiedCpiHandler
open LeanSVM.Verify.DslMultiWrite LeanSVM.Verify.CheckedDispatch LeanSVM.Verify.ConstructiveChainAuto
open Percolator.GovernanceModule Percolator.Governance.Audit

/-- The program runs the handler of the opcode. -/
theorem routed {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {data : ByteArray} {pid : Pubkey}
    {op : UInt8} {handler : Ptr → SolanaM Unit} {cpi : VerifyCpiHandler} {linked : List (List UInt8)}
    {returns : Handler.ReturnData} (bounds : AgaveTxBounds c metas signers data) (long : 0 < data.size)
    (tag : byteArrayRead data 0 = op) (member : (op, handler) ∈ rows) :
    dispatch ACC_MEM_LO (Handler.start c metas signers data pid cpi linked returns) =
      handler ACC_MEM_LO (Handler.start c metas signers data pid cpi linked returns) := by
  rw [dispatch_eq]
  exact Handler.dispatchRows_run bounds long (tag ▸ member)

/-- With exactly the accounts that it takes, an instruction runs its handler. -/
theorem alone {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {data : ByteArray} {pid : Pubkey} {n : Nat}
    {run : Ptr → SolanaM Unit} {tooMany : UInt64} {cpi : VerifyCpiHandler} {linked : List (List UInt8)}
    {returns : Handler.ReturnData} (bounds : AgaveTxBounds c metas signers data) (all : metas.length = n)
    (fits : n < 2 ^ 64) :
    exactly n run tooMany ACC_MEM_LO (Handler.start c metas signers data pid cpi linked returns) =
      run ACC_MEM_LO (Handler.start c metas signers data pid cpi linked returns) := by
  rw [exactly_run (st := Handler.start c metas signers data pid cpi linked returns) (pid := pid) bounds rfl fits,
    ite_eq_right (by omega), ite_eq_right (by omega)]

theorem accepted_of {pid : Pubkey} {op : UInt8} {signers : List Pubkey} {metas : List TxAccMeta} {data : ByteArray}
    {c : Chain} (runs : ∀ cpi linked returns, CpiPolicyNested pid cpi → PinnedUnlinked linked →
      ∃ post, dispatch ACC_MEM_LO (Handler.start c metas signers data pid cpi linked returns) = .ok () post) :
    Accepted pid op signers metas data c := by
  rintro ⟨_, _, _, _, _, cpi, linked, returns, _, _, _, policy, unlinked⟩ rfl rfl rfl rfl rfl
  exact runs cpi linked returns policy unlinked

/-- An accepted call is one instruction in the words of the other promises. -/
theorem did_of_accepted {pid : Pubkey} {op : UInt8} {accounts signers : List Pubkey} {metas : List TxAccMeta}
    {data : ByteArray} {c : Chain} (bounds : AgaveTxBounds c metas signers data)
    (names : metas.map (·.key) = accounts) (opcode : 0 < data.size ∧ byteArrayRead data 0 = op)
    (accepted : Accepted pid op signers metas data c) : ∃ c', Did pid op accounts signers data c c' := by
  obtain ⟨post, ok⟩ := accepted
    { c, pid, sg := signers, ix := data, metas, cpi := defaultCpiHandler, linked := [], returns := fun _ _ => none
      enough := Nat.zero_le _, fits := bounds, opcode, policy := defaultCpiHandler_satisfies_cpiPolicyNested _
      unlinked := unlinked_nil } rfl rfl rfl rfl rfl
  exact ⟨_, ⟨fun _ => False, fun _ => False, metas, post.cpiCalls,
    .ours (defaultCpiHandler_satisfies_cpiPolicyNested _) (fun _ _ => Or.inl ⟨trivial, id⟩) bounds unlinked_nil ok
      rfl, by
      rw [List.take_of_length_le (by simpa using Nat.le_of_eq (congrArg List.length names))]
      exact names⟩, opcode⟩

theorem realm_sat {n : Nat} {x : Inputs (Fin n)} {i : Fin n} {c : Chain} {realm : Pubkey}
    (at_ : x.acct i = c.acctOrEmpty realm) (is : IsRealm x.pid c realm) : realmSpec.Sat x i where
  writable := fun no => nomatch no
  signer := fun no => nomatch no
  owner := at_ ▸ is.2.1
  minSize := fun _ => by
    rw [at_, is.2.2.1]
    exact (by decide : GovRealm.size ≤ UInt64.ofNat GovRealm.size.toNat)
  magic := fun _ _ no => nomatch no
  tag := fun off word same => by
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj same)
    exact at_ ▸ is.2.2.2
  lamports := fun _ => at_ ▸ is.1
  exactSize := fun m same => by
    obtain rfl := Option.some.inj same
    rw [at_, is.2.2.1]
    rfl

/-- `tag` is `none` for a lock, which accepts an unused escrow, and the magic number for an unlock. -/
theorem escrow_sat {n : Nat} {x : Inputs (Fin n)} {i : Fin n} {a : ChainAcct} {tag : Option (UInt64 × UInt32)}
    {err : UInt64} (at_ : x.acct i = a) (writes : x.writable i = true) (live : a.lamports ≠ 0) (owner : a.owner = x.pid)
    (size : a.data.size = VoteEscrow.size.toNat)
    (magic : ∀ off word, tag = some (off, word) → byteArrayReadU32 a.data off.toNat = word) :
    ({ escrowSpec with tag := tag, errTag := err } : AccountSpec (Fin n)).Sat x i where
  writable := fun _ => writes
  signer := fun no => nomatch no
  owner := at_ ▸ owner
  minSize := fun _ => by
    rw [at_, size]
    exact (by decide : VoteEscrow.size ≤ UInt64.ofNat VoteEscrow.size.toNat)
  magic := fun _ _ no => nomatch no
  tag := at_ ▸ magic
  lamports := fun _ => at_ ▸ live
  exactSize := fun m same => by
    obtain rfl := Option.some.inj same
    rw [at_, size]
    rfl

theorem signer_sat {n : Nat} {x : Inputs (Fin n)} {i : Fin n} (signs : x.signer i = true) :
    ({ signer := true } : AccountSpec (Fin n)).Sat x i where
  writable := fun no => nomatch no
  signer := fun _ => signs
  owner := trivial
  minSize := fun no => absurd no (by decide : ¬ (0 : UInt64) > 0)
  magic := fun _ _ no => nomatch no
  tag := fun _ _ no => nomatch no
  lamports := fun no => nomatch no

theorem mint_sat {n : Nat} {x : Inputs (Fin n)} {i : Fin n} {a : ChainAcct} (at_ : x.acct i = a)
    (size : a.data.size = 82) :
    ({ minSize := 82 } : AccountSpec (Fin n)).Sat x i where
  writable := fun no => nomatch no
  signer := fun no => nomatch no
  owner := trivial
  minSize := fun _ => by
    rw [at_, size]
    exact (by decide : (82 : UInt64) ≤ UInt64.ofNat 82)
  magic := fun _ _ no => nomatch no
  tag := fun _ _ no => nomatch no
  lamports := fun no => nomatch no

/-- The mint and the vault are the realm's, and the amount is not zero. -/
theorem amount_ok {n : Nat} {x : Inputs (Fin n)} {realm mint vault : Fin n}
    (sameMint : (GovRealm.readBytes (x.acct realm).data).mint = x.key mint)
    (sameVault : (GovRealm.readBytes (x.acct realm).data).escrowVault = x.key vault)
    (positive : 0 < byteArrayReadU64 x.ix 1) : (amountOf realm mint vault).eval x = .ok (byteArrayReadU64 x.ix 1) := by
  dsl_unpack amountOf
  exact ⟨sameMint, sameVault, positive, rfl⟩

theorem unlockWorks : UnlockWorks := by
  intro pid signers metas data c realm escrow owner coins mint vault authority accounts amount old usual
    signed sized isRealm
    sameMint sameVault isEscrow sameRealm sameOwner over enough derived offCurve transfer
  refine accepted_of fun cpi linked returns policy unlinked => ?_
  have all : metas.length = 8 := by simpa [accounts] using congrArg List.length usual.names
  have count : 8 ≤ metas.length := Nat.le_of_eq all.symm
  have names : (metas.take 8).map (·.key) = accounts := by
    rw [List.take_of_length_le (Nat.le_of_eq all)]
    exact usual.names
  let d := governance pid (fun _ => False) (fun _ => False)
  let x := trailingInputs c metas signers data pid (prefixIndex 8 count) 8
  have named : ∀ i : Fin 8, (metas[i.val]'(by omega)).key = accounts[i.val]'(i.isLt) := by
    intro i
    have := congrArg (·[i.val]?) usual.names
    simpa [accounts, List.getElem?_eq_getElem, show i.val < metas.length by omega] using this
  have key0 : x.key 0 = realm := named 0
  have key1 : x.key 1 = escrow := named 1
  have key2 : x.key 2 = owner := named 2
  have key3 : x.key 3 = coins := named 3
  have key4 : x.key 4 = mint := named 4
  have key5 : x.key 5 = vault := named 5
  have key6 : x.key 6 = authority := named 6
  have key7 : x.key 7 = splTokenProgId := named 7
  have acct : ∀ i, x.acct i = c.acctOrEmpty (x.key i) := fun _ => rfl
  have writes : ∀ i, x.writable i = metaIsWritable metas (x.key i) := fun _ => rfl
  have signs : ∀ i, x.signer i = decide (x.key i ∈ signers) := fun _ => rfl
  have route := routed (pid := pid) (cpi := cpi) (linked := linked) (returns := returns) usual.bounds
    (Nat.lt_of_lt_of_le (by decide) usual.amount.1) usual.opcode
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  replace route := route.trans (unlock_eq ▸ alone (cpi := cpi) (linked := linked) (returns := returns) usual.bounds all
    (by decide))
  have run := Handler.works_transfer (c := c) (ms := metas) (sg := signers) (ix := data) unlockHandler (unlock_safe _)
    (unlock_bounded _) (spl := unlockTransfer) (when_ := fun _ _ _ => true) (fun _ _ _ _ => rfl)
    (dupErr := GErr.aliased) d (cpi := cpi) (linked := linked) (returns := returns)
    policy unlinked ?_ (fun _ _ => Or.inl ⟨trivial, id⟩) usual.bounds count
    (names ▸ usual.distinct) usual.amount.1
    (v := ⟨amount, byteArrayRead (c.acctOrEmpty mint).data 44, (realmAt c realm).escAuthBump, old.amount,
      old.unlockSlot⟩) (new := old.amount - amount) ?_ (fun _ member => nomatch member) ?_ ?_ (by decide)
    (fun _ => ⟨(by decide : (1 : Fin 8) ≠ 5), (by decide : (1 : Fin 8) ≠ 4),
      (by decide : (1 : Fin 8) ≠ 3)⟩) (fun _ => ?_)
  · obtain ⟨_, _, _, _, post, ok, -⟩ := run
    exact ⟨post, route.trans ok⟩
  · exact route
  · change ∀ p ∈ (unlockHandler c.slot).specs, p.2.Sat x p.1
    have writable : x.writable 1 = true := by
      rw [writes, key1]
      exact usual.writable escrow (by simp)
    have signer : x.signer 2 = true := by
      rw [signs, key2]
      exact decide_eq_true signed
    have at0 : x.acct 0 = c.acctOrEmpty realm := congrArg c.acctOrEmpty key0
    have at1 : x.acct 1 = c.acctOrEmpty escrow := congrArg c.acctOrEmpty key1
    have at4 : x.acct 4 = c.acctOrEmpty mint := congrArg c.acctOrEmpty key4
    dsl_each
      first
      | exact realm_sat at0 isRealm
      | exact escrow_sat at1 writable isEscrow.1 isEscrow.2.1 isEscrow.2.2.1 (fun off word same => by
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj same)
          exact isEscrow.2.2.2)
      | exact signer_sat signer
      | exact mint_sat at4 transfer.mintSize
  · change (unlockHandler c.slot).read.eval x = _
    dsl_unpack unlockHandler
    refine ⟨amount, amount_ok ?_ ?_ usual.amount.2, ?_, ?_, ?_⟩
    · rw [acct, key0, key4]
      exact sameMint.symm
    · rw [acct, key0, key5]
      exact sameVault.symm
    · rw [acct, key0, key1]
      exact sameRealm
    · rw [acct, key1, key2]
      exact sameOwner
    · rw [acct, acct, acct, key0, key1, key4]
      rfl
  · dsl_unpack unlockHandler
    exact ⟨over, enough⟩
  · change Handler.CanSend unlockTransfer x signers _ _
    refine ⟨key7, ?_, ?_, ?_, ?_, ?_⟩
    · change SplTransferFacts (x.acct 5) (x.acct 4) (x.acct 3) (x.key 4) (x.key 6) amount _
      rw [acct, acct, acct, key3, key4, key5, key6]
      exact transfer
    · change pdaDerive (pda3SeedsBytes TAG_GOV_ESCROW (x.key 0) _) (pubkeyToBytes pid) = pubkeyToBytes (x.key 6) ∧
        ConcreteIsOffCurvePda (x.key 6)
      rw [key0, key6]
      exact ⟨derived, offCurve⟩
    · change x.writable 5 = true
      rw [writes, key5]
      exact usual.writable vault (by simp)
    · change x.writable 3 = true
      rw [writes, key3]
      exact usual.writable coins (by simp)
    · change (x.acct 6).data.size ≤ _
      rw [acct, key6]
      exact sized

theorem lockWorks : LockWorks := by
  intro pid signers metas data c realm escrow voter coins mint vault accounts amount old usual signed sized isRealm
    sameMint sameVault live owned size theirs transfer
  refine accepted_of fun cpi linked returns policy unlinked => ?_
  have all : metas.length = 7 := by simpa [accounts] using congrArg List.length usual.names
  have count : 7 ≤ metas.length := Nat.le_of_eq all.symm
  have names : (metas.take 7).map (·.key) = accounts := by
    rw [List.take_of_length_le (Nat.le_of_eq all)]
    exact usual.names
  let d := governance pid (fun _ => False) (fun _ => False)
  let x := trailingInputs c metas signers data pid (prefixIndex 7 count) 7
  have named : ∀ i : Fin 7, (metas[i.val]'(by omega)).key = accounts[i.val]'(i.isLt) := by
    intro i
    have := congrArg (·[i.val]?) usual.names
    simpa [accounts, List.getElem?_eq_getElem, show i.val < metas.length by omega] using this
  have key0 : x.key 0 = realm := named 0
  have key1 : x.key 1 = escrow := named 1
  have key2 : x.key 2 = voter := named 2
  have key3 : x.key 3 = coins := named 3
  have key4 : x.key 4 = mint := named 4
  have key5 : x.key 5 = vault := named 5
  have key6 : x.key 6 = splTokenProgId := named 6
  have acct : ∀ i, x.acct i = c.acctOrEmpty (x.key i) := fun _ => rfl
  have writes : ∀ i, x.writable i = metaIsWritable metas (x.key i) := fun _ => rfl
  have signs : ∀ i, x.signer i = decide (x.key i ∈ signers) := fun _ => rfl
  have fits : (if old.magic == 0 then 0 else old.amount).toNat + amount.toNat < 2 ^ 64 := by
    by_cases fresh : old.magic = 0
    · simpa [fresh] using amount.toNat_lt
    · rw [ite_eq_right fresh] at theirs
      simpa [fresh] using theirs.2.2.2
  have route := routed (pid := pid) (cpi := cpi) (linked := linked) (returns := returns) usual.bounds
    (Nat.lt_of_lt_of_le (by decide) usual.amount.1) usual.opcode
    (List.mem_cons_of_mem _ List.mem_cons_self)
  replace route := route.trans (lock_eq ▸ alone (cpi := cpi) (linked := linked) (returns := returns) usual.bounds all
    (by decide))
  have run := Handler.works_transfer (c := c) (ms := metas) (sg := signers) (ix := data) lockHandler (lock_safe _)
    (lock_bounded _) (spl := lockTransfer) (when_ := fun _ _ _ => true) (fun _ _ _ _ => rfl)
    (dupErr := GErr.aliased) d (cpi := cpi) (linked := linked) (returns := returns)
    policy unlinked ?_ (fun _ _ => Or.inl ⟨trivial, id⟩) usual.bounds count
    (names ▸ usual.distinct) usual.amount.1
    (v := ⟨amount, byteArrayRead (c.acctOrEmpty mint).data 44, realm, voter, old.magic == 0, old.amount,
      old.unlockSlot⟩) (new := (if old.magic == 0 then 0 else old.amount) + amount) ?_
    (fun _ member => nomatch member) ?_ ?_ (by decide)
    (fun _ => ⟨(by decide : (1 : Fin 7) ≠ 3), (by decide : (1 : Fin 7) ≠ 4),
      (by decide : (1 : Fin 7) ≠ 5)⟩) (fun _ => ?_)
  · obtain ⟨_, _, _, _, post, ok, -⟩ := run
    exact ⟨post, route.trans ok⟩
  · exact route
  · change ∀ p ∈ (lockHandler c.slot).specs, p.2.Sat x p.1
    have writable : x.writable 1 = true := by
      rw [writes, key1]
      exact usual.writable escrow (by simp)
    have signer : x.signer 2 = true := by
      rw [signs, key2]
      exact decide_eq_true signed
    have at0 : x.acct 0 = c.acctOrEmpty realm := congrArg c.acctOrEmpty key0
    have at1 : x.acct 1 = c.acctOrEmpty escrow := congrArg c.acctOrEmpty key1
    have at4 : x.acct 4 = c.acctOrEmpty mint := congrArg c.acctOrEmpty key4
    dsl_each
      first
      | exact realm_sat at0 isRealm
      | exact escrow_sat (tag := none) at1 writable live owned size (fun _ _ no => nomatch no)
      | exact signer_sat signer
      | exact mint_sat at4 transfer.mintSize
  · change (lockHandler c.slot).read.eval x = _
    dsl_unpack lockHandler
    refine ⟨amount, amount_ok ?_ ?_ usual.amount.2, ?_, ?_⟩
    · rw [acct, key0, key4]
      exact sameMint.symm
    · rw [acct, key0, key5]
      exact sameVault.symm
    · change (if byteArrayReadU32 (x.acct 1).data VoteEscrow.magicOff.toNat == 0 then Query.eval _ x
        else Query.eval _ x) = _
      by_cases fresh : old.magic = 0
      · rw [ite_eq_left fresh] at theirs
        have empty : byteArrayReadU32 (x.acct 1).data VoteEscrow.magicOff.toNat = 0 := by
          rw [acct, key1]
          exact fresh
        simp only [empty, beq_self_eq_true, ite_true]
        dsl_unpack Query.signer
        rw [signs, key1]
        exact decide_eq_true theirs
      · rw [ite_eq_right fresh] at theirs
        have used : byteArrayReadU32 (x.acct 1).data VoteEscrow.magicOff.toNat = GOV_ESCROW_MAGIC := by
          rw [acct, key1]
          exact theirs.1
        have notZero : (GOV_ESCROW_MAGIC == 0) = false := by decide
        simp only [used, notZero, Bool.false_eq_true, ite_false]
        dsl_unpack Query.signer
        refine ⟨trivial, ?_, ?_⟩
        · rw [acct, key0, key1]
          exact theirs.2.1
        · rw [acct, key1, key2]
          exact theirs.2.2.1
    · rw [acct, acct, key0, key1, key2, key4]
      rfl
  · change (if _ then Except.ok _ else Except.error _) = _
    exact ite_eq_left fits
  · change Handler.CanSend lockTransfer x signers _ _
    refine ⟨key6, ?_, ?_, ?_, ?_, ?_⟩
    · change SplTransferFacts (x.acct 3) (x.acct 4) (x.acct 5) (x.key 4) (x.key 2) amount _
      rw [acct, acct, acct, key2, key3, key4, key5]
      exact transfer
    · change x.key 2 ∈ signers
      rw [key2]
      exact signed
    · change x.writable 3 = true
      rw [writes, key3]
      exact usual.writable coins (by simp)
    · change x.writable 5 = true
      rw [writes, key5]
      exact usual.writable vault (by simp)
    · change (x.acct 2).data.size ≤ _
      rw [acct, key2]
      exact sized

end Percolator.Governance.Proofs.Lock
