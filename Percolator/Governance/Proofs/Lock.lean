import LeanSVM.Verify.DslAuto
import LeanSVM.Verify.HandlerMeets
import Percolator.Governance.Audit.Lock
import Percolator.Governance.Proofs.OldWords

/-!
# Proofs of `Governance/Audit/Lock.lean`
-/
set_option autoImplicit false

namespace Percolator.Governance.Proofs.Lock
open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.VerifiedHandler LeanSVM.Verify.VerifiedCpiHandler
open LeanSVM.Verify.DslMultiWrite LeanSVM.Verify.CheckedDispatch LeanSVM.Verify.HandlerContract
open Percolator.GovernanceModule Percolator.Governance.Audit

/-! ### For every opcode -/

theorem dispatch_eq : dispatch = dispatchRows rows GErr.badOp :=
  funext fun _ => DslEvent.verifiedBody_eq _ _

/-- A call that succeeds ran the row of its opcode. -/
theorem row_of_step {pid : Pubkey} {user pda : Pubkey → Prop} {ms : List TxAccMeta} {signers : List Pubkey}
    {data : ByteArray} {calls : List CpiCall} {c c' : Chain}
    (step : EntryStep (governance pid user pda) c (.ours ms signers data calls) c') :
    AgaveTxBounds c ms signers data ∧
      ∃ handler, (byteArrayRead data 0, handler) ∈ rows ∧ RanCalling handler c ms signers data pid c' calls := by
  obtain ⟨bounds, ran⟩ := step.ranCalling
  rw [show (governance pid _ _).entrypoint = dispatch from rfl, dispatch_eq] at ran
  obtain ⟨_, handler, member, done⟩ := ran.row bounds
  exact ⟨bounds, handler, member, done⟩

theorem ran_row {pid : Pubkey} {op : UInt8} {accounts signers : List Pubkey} {data : ByteArray} {c c' : Chain}
    (did : Did pid op accounts signers data c c') :
    ∃ ms calls handler, (ms.take accounts.length).map (·.key) = accounts ∧ AgaveTxBounds c ms signers data ∧
      (op, handler) ∈ rows ∧ RanCalling handler c ms signers data pid c' calls := by
  obtain ⟨⟨_, _, ms, calls, step, names⟩, _, tag⟩ := did
  obtain ⟨bounds, handler, member, done⟩ := row_of_step step
  exact ⟨ms, calls, handler, names, bounds, tag ▸ member, done⟩

/-- The declared exact size, as a number. -/
theorem size_exact {n : Nat} {x : Inputs (Fin n)} {c : Chain} {ms : List TxAccMeta} {signers : List Pubkey}
    {data : ByteArray} {pid : Pubkey} (saw : Saw x c ms signers data pid) (bounds : AgaveTxBounds c ms signers data)
    {i : Fin n} {spec : AccountSpec (Fin n)} {size : UInt64} (sat : spec.Sat x i)
    (declared : spec.exactSize = some size) : (c.acctOrEmpty (x.key i)).data.size = size.toNat := by
  have member : x.key i ∈ (ms.take n).map TxAccMeta.key := saw.keys ▸ List.mem_ofFn.mpr ⟨i, rfl⟩
  obtain ⟨m, listed, same⟩ := List.mem_map.mp member
  have small := bounds.2.1 m (List.mem_of_mem_take listed)
  rw [same] at small
  have size := congrArg UInt64.toNat (sat.exactSize size declared)
  rwa [saw.acct, UInt64.toNat_ofNat_of_lt' (by
    have : UInt64.size = 2 ^ 64 := rfl
    omega)] at size

/-- The first four bytes are the lower half of the first eight. -/
theorem u32_low (b : ByteArray) (off : Nat) : byteArrayReadU32 b off = (byteArrayReadU64 b off).toUInt32 :=
  (SvmState.u32_or_shl32_toUInt32 _ _).symm

/-- What the write of one account left there, if no call was passed that account. -/
theorem written_one {c c' : Chain} {pid k : Pubkey} {words : Contract.Words} {passed : List Pubkey} {a : ChainAcct}
    (wrote : WroteBut c c' pid [(k, words)] passed) (out : k ∉ passed) (get : c.accts k = some a) :
    c'.acctOrEmpty k = { c.acctOrEmpty k with data := afterWrites (c.acctOrEmpty k) words } := by
  have here : c.acctOrEmpty k = a := by simp [Chain.acctOrEmpty, get]
  have there := wrote.written _ List.mem_cons_self out a get
  rw [here]
  simp [Chain.acctOrEmpty, there]

/-- An account declared as the program's, with an exact size and a magic number, is a record of that kind. -/
theorem genuine {n : Nat} {x : Inputs (Fin n)} {c : Chain} {ms : List TxAccMeta} {signers : List Pubkey}
    {data : ByteArray} {pid : Pubkey} (saw : Saw x c ms signers data pid) (bounds : AgaveTxBounds c ms signers data)
    (i : Fin n) (spec : AccountSpec (Fin n)) {size off : UInt64} {magic : UInt32} (sat : spec.Sat x i)
    (program : spec.owner = .program) (exact_ : spec.exactSize = some size) (tag : spec.tag = some (off, magic)) :
    (c.acctOrEmpty (x.key i)).lamports ≠ 0 ∧ (c.acctOrEmpty (x.key i)).owner = pid ∧
      (c.acctOrEmpty (x.key i)).data.size = size.toNat ∧
      byteArrayReadU32 (c.acctOrEmpty (x.key i)).data off.toNat = magic := by
  obtain ⟨a, _, seen, owned, live⟩ := saw.account sat program
  exact ⟨saw.acct i ▸ seen ▸ live, saw.acct i ▸ seen ▸ owned, size_exact saw bounds sat exact_,
    (saw.held sat).2.2 _ _ tag⟩

theorem add_ok {a b r : UInt64} (sum : (Scalar.add a b).eval = .ok r) :
    r = a + b ∧ r.toNat = a.toNat + b.toNat := by
  change (if a.toNat + b.toNat < 2 ^ 64 then Except.ok (a + b) else .error Err.arithmeticOverflow) = .ok r at sum
  split at sum
  · next fits =>
    obtain rfl := Except.ok.inj sum
    exact ⟨rfl, MathAuto.toNat_add_eq fits⟩
  · cases sum

/-! ### Ops 1 and 2 -/

/-- A new amount in an escrow. -/
theorem escrow_amount (d : ByteArray) (size : d.size = 88) (v : UInt64) :
    VoteEscrow.readBytes (patch d 72 (u64ToLeBytes v)) = { VoteEscrow.readBytes d with amount := v } := by
  simp only [VoteEscrow.readBytes, u32_low, VoteEscrow.magicOff, VoteEscrow.realmOff, VoteEscrow.ownerOff,
    VoteEscrow.amountOff, VoteEscrow.unlockSlotOff, UInt64.reduceToNat]
  dsl_read_back

/-- The words that a lock writes. -/
abbrev escrowWords (realm owner : Pubkey) (amount until_ : UInt64) : Contract.Words :=
  (Writes.put VoteEscrow.magicOff GOV_ESCROW_MAGIC.toUInt64 <|
    DslPubkeyQuery.putPubkey VoteEscrow.realmOff realm <| DslPubkeyQuery.putPubkey VoteEscrow.ownerOff owner <|
    Writes.put VoteEscrow.amountOff amount <| Writes.put VoteEscrow.unlockSlotOff until_ Writes.nil).words

/-- They are all the fields of an escrow. -/
theorem escrow_all (a : ChainAcct) (size : a.data.size = 88) (realm owner : Pubkey) (amount until_ : UInt64) :
    VoteEscrow.readBytes (afterWrites a (escrowWords realm owner amount until_)) =
      ⟨GOV_ESCROW_MAGIC, realm, owner, amount, until_⟩ := by
  change VoteEscrow.readBytes (patch (patch (patch (patch (patch (patch (patch (patch (patch (patch (patch a.data
    0 _) 8 _) 16 _) 24 _) 32 _) 40 _) 48 _) 56 _) 64 _) 72 _) 80 _) = _
  simp only [VoteEscrow.readBytes, u32_low, VoteEscrow.magicOff, VoteEscrow.realmOff, VoteEscrow.ownerOff,
    VoteEscrow.amountOff, VoteEscrow.unlockSlotOff, UInt64.reduceToNat]
  dsl_read_back
  rfl

theorem escrow_size (a : ChainAcct) (realm owner : Pubkey) (amount until_ : UInt64) :
    (afterWrites a (escrowWords realm owner amount until_)).size = a.data.size := by
  change (patch (patch (patch (patch (patch (patch (patch (patch (patch (patch (patch a.data
    0 _) 8 _) 16 _) 24 _) 32 _) 40 _) 48 _) 56 _) 64 _) 72 _) 80 _).size = _
  simp only [patch_size]

/-- What the write of these words leaves of an escrow. -/
theorem escrow_written {c c' : Chain} {k : Pubkey} {realm owner : Pubkey} {amount until_ : UInt64}
    (size : (c.acctOrEmpty k).data.size = 88)
    (here : c'.acctOrEmpty k = { c.acctOrEmpty k with
      data := afterWrites (c.acctOrEmpty k) (escrowWords realm owner amount until_) }) :
    escrowAt c' k = ⟨GOV_ESCROW_MAGIC, realm, owner, amount, until_⟩ ∧ OnlyData c c' k := by
  have data := congrArg ChainAcct.data here
  dsimp only at data
  refine ⟨?_, ?_, ?_⟩
  · rw [escrowAt, data]
    exact escrow_all _ size _ _ _ _
  · rw [data]
    exact here
  · rw [data]
    exact escrow_size _ _ _ _ _

theorem lock_safe (now : UInt64) : (lockHandler now).toUpdateN.Safe := by dsl_safe lockHandler now
theorem lock_bounded (now : UInt64) : (lockHandler now).toUpdateN.Bounded := by dsl_bounded lockHandler now
theorem unlock_safe (now : UInt64) : (unlockHandler now).toUpdateN.Safe := by dsl_safe unlockHandler now
theorem unlock_bounded (now : UInt64) : (unlockHandler now).toUpdateN.Bounded := by dsl_bounded unlockHandler now

/-- A handler that succeeds had its whole data. -/
theorem ran_long {k n : Nat} {len : UInt64} {α β : Type} (h : UInt64 → Handler k (Fin n) len α β) {c c' : Chain}
    (safe : (h c.slot).toUpdateN.Safe) (bound : (h c.slot).toUpdateN.Bounded) {dupErr : UInt64}
    {ms : List TxAccMeta} {signers : List Pubkey} {data : ByteArray} {pid : Pubkey} {calls : List CpiCall}
    (bounds : AgaveTxBounds c ms signers data)
    (ran : RanCalling (Handler.entry h getClockSlot dupErr) c ms signers data pid c' calls)
    (fits : n < 2 ^ 64 := by decide) : len.toNat ≤ data.size := by
  obtain ⟨st, post, same, stack, now, _, none, _, _, _, _, _, _, run, _, _⟩ := ran
  obtain ⟨_, _, _, _, _, _, long, _⟩ := Handler.ran_from h safe bound bounds same stack now none run fits
  exact long

theorem lock_eq : handleLockVoteCoins =
    exactly 7 (Handler.entry lockHandler getClockSlot GErr.aliased) Err.invalidArgument :=
  funext fun _ => DslEvent.verifiedBody_eq _ _

theorem unlock_eq : handleUnlockVoteCoins =
    exactly 8 (Handler.entry unlockHandler getClockSlot GErr.aliased) Err.invalidArgument :=
  funext fun _ => DslEvent.verifiedBody_eq _ _

/-- The body of `UnlockPaysTheOwner`. -/
def UnlockDid (pid : Pubkey) (signers : List Pubkey) (data : ByteArray) (c c' : Chain)
    (realm escrow owner coins mint vault authority tokenProgram : Pubkey) : Prop :=
  let amount := byteArrayReadU64 data 1
  let old := escrowAt c escrow
  9 ≤ data.size ∧ 0 < amount ∧ owner ∈ signers ∧
  IsRealm pid c realm ∧ mint = (realmAt c realm).mint ∧ vault = (realmAt c realm).escrowVault ∧
  tokenProgram = splTokenProgId ∧ Transferred c c' mint vault coins authority amount ∧
  IsEscrow pid c escrow ∧ old.realm = realm ∧ old.owner = owner ∧ old.unlockSlot ≤ c.slot ∧ amount ≤ old.amount ∧
  escrowAt c' escrow = { old with amount := old.amount - amount } ∧
  OnlyData c c' escrow ∧ OnlyChanges c c' [escrow, coins, vault]

/-- An escrow is no token account: the sizes differ. -/
theorem escrow_apart {c c' : Chain} {mint src dst auth k : Pubkey} {amount : UInt64}
    (sent : Transferred c c' mint src dst auth amount) (size : (c.acctOrEmpty k).data.size = VoteEscrow.size.toNat) :
    k ∉ [src, dst] := by
  intro member
  have other : (c.acctOrEmpty k).data.size = 165 := by
    rcases List.mem_cons.mp member with rfl | member
    · exact sent.source.2.1
    · exact List.mem_singleton.mp member ▸ sent.destination.2.1
  rw [size] at other
  exact absurd other (by decide)

/-- The program signed with the address of this realm, unless the transaction brought that signature. -/
theorem unlock_all {pid : Pubkey} {signers : List Pubkey} {data : ByteArray} {c c' : Chain}
    {realm escrow owner coins mint vault authority tokenProgram : Pubkey}
    (did : Did pid 2 [realm, escrow, owner, coins, mint, vault, authority, tokenProgram] signers data c c') :
    UnlockDid pid signers data c c' realm escrow owner coins mint vault authority tokenProgram ∧
      (authority ∉ signers → pdaDerive (pda3SeedsBytes TAG_GOV_ESCROW realm (realmAt c realm).escAuthBump)
        (pubkeyToBytes pid) = pubkeyToBytes authority) := by
  obtain ⟨ms, calls, handler, names, bounds, member, done⟩ := ran_row did
  simp [rows] at member
  subst member
  rw [unlock_eq] at done
  replace done := (RanCalling.exactly bounds done).2
  have long := ran_long unlockHandler (unlock_safe _) (unlock_bounded _) bounds done
  obtain ⟨count, v, new, saw, sat, read, computed, _, moved⟩ := Handler.ran_transfer unlockHandler (unlock_safe _)
    (unlock_bounded _) (spl := unlockTransfer) (when_ := fun _ _ _ => true) (fun _ _ _ _ => rfl) bounds done
    (by decide) (fun _ => ⟨(by decide : (1 : Fin 8) ≠ 5), (by decide : (1 : Fin 8) ≠ 3)⟩)
  generalize trailingInputs c ms signers data _ (prefixIndex 8 count) 8 = x at *
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ : x.key 0 = realm ∧ x.key 1 = escrow ∧ x.key 2 = owner ∧
      x.key 3 = coins ∧ x.key 4 = mint ∧ x.key 5 = vault ∧ x.key 6 = authority ∧ x.key 7 = tokenProgram := by
    simpa [List.ofFn_succ] using saw.keys.symm.trans names
  dsl_unpack unlockHandler at read computed
  obtain ⟨classic, _, token⟩ := moved
  replace classic : x.key 7 = splTokenProgId := eq_of_beq classic
  obtain ⟨derived, sent, wrote⟩ := token classic
  obtain ⟨amount, asked, sameRealm, sameOwner, rfl⟩ := read
  dsl_unpack amountOf at asked
  obtain ⟨sameMint, sameVault, positive, rfl⟩ := asked
  obtain ⟨over, enough, rfl⟩ := computed
  have isRealm := genuine saw bounds 0 _ (sat (0, _) List.mem_cons_self) rfl rfl rfl
  have satEscrow := sat (1, _) (List.mem_cons_of_mem _ List.mem_cons_self)
  have isEscrow := genuine saw bounds 1 _ satEscrow rfl rfl rfl
  have satOwner := sat (2, { signer := true }) (by simp [unlockHandler])
  obtain ⟨a, get, _⟩ := saw.account satEscrow rfl
  have here := written_one wrote (escrow_apart sent isEscrow.2.2.1) get
  replace derived : x.key 6 ∉ signers → pdaDerive (pda3SeedsBytes TAG_GOV_ESCROW (x.key 0) (byteArrayRead
      (x.acct 0).data 5)) (pubkeyToBytes x.pid) = pubkeyToBytes (x.key 6) := derived
  rw [saw.program, saw.acct] at derived
  refine ⟨?_, derived⟩
  replace sent : Transferred c c' (x.key 4) (x.key 5) (x.key 3) (x.key 6) (byteArrayReadU64 x.ix 1) := sent
  replace here : c'.acctOrEmpty (x.key 1) = { c.acctOrEmpty (x.key 1) with
      data := patch (c.acctOrEmpty (x.key 1)).data 72 (u64ToLeBytes (byteArrayReadU64 (x.acct 1).data 72 -
        byteArrayReadU64 x.ix 1)) } := here
  simp only [saw.acct, saw.data] at sameRealm sameOwner sameMint sameVault positive over enough here sent
  refine ⟨long, positive, saw.signed satOwner rfl, isRealm, sameMint.symm, sameVault.symm, classic, sent, isEscrow,
    sameRealm, sameOwner, over, enough, ?_, ⟨?_, ?_⟩, fun k out => ?_⟩
  · rw [escrowAt, here]
    exact escrow_amount _ isEscrow.2.2.1 _
  · rw [here]
  · rw [here]
    exact patch_size _ _ _
  · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at out
    refine wrote.others k (fun member => out.1 ?_) (fun member => ?_)
    · exact List.mem_singleton.mp member
    · rcases List.mem_cons.mp member with same | member
      · exact out.2.2 same
      · exact out.2.1 (List.mem_singleton.mp member)

/-- 5. -/
theorem lockCallsOnlyToken : LockCallsOnlyToken := by
  intro pid user pda signers metas data calls c c' step op
  obtain ⟨bounds, handler, member, done⟩ := row_of_step step
  rcases op with op | op
  · simp [rows, op] at member
    subst member
    rw [lock_eq] at done
    replace done := (RanCalling.exactly bounds done).2
    obtain ⟨_, _, _, _, _, _, _, _, classic, ⟨made, one, is⟩, _⟩ := Handler.ran_transfer lockHandler (lock_safe _)
      (lock_bounded _) (spl := lockTransfer) (when_ := fun _ _ _ => true) (fun _ _ _ _ => rfl) bounds done
      (by decide) (fun _ => ⟨(by decide : (1 : Fin 7) ≠ 3), (by decide : (1 : Fin 7) ≠ 5)⟩)
    exact ⟨made, _, _, one, (eq_of_beq classic : _ = splTokenProgId) ▸ is.1, is.2.2⟩
  · simp [rows, op] at member
    subst member
    rw [unlock_eq] at done
    replace done := (RanCalling.exactly bounds done).2
    obtain ⟨_, _, _, _, _, _, _, _, classic, ⟨made, one, is⟩, _⟩ := Handler.ran_transfer unlockHandler
      (unlock_safe _) (unlock_bounded _) (spl := unlockTransfer) (when_ := fun _ _ _ => true) (fun _ _ _ _ => rfl)
      bounds done (by decide) (fun _ => ⟨(by decide : (1 : Fin 8) ≠ 5), (by decide : (1 : Fin 8) ≠ 3)⟩)
    exact ⟨made, _, _, one, (eq_of_beq classic : _ = splTokenProgId) ▸ is.1, is.2.2⟩

theorem unlockPaysTheOwner : UnlockPaysTheOwner :=
  fun _ _ _ _ _ _ _ _ _ _ _ _ _ did => (unlock_all did).1

theorem lockCountsEveryCoin : LockCountsEveryCoin := by
  intro pid signers data c c' realm escrow voter coins mint vault tokenProgram did
  obtain ⟨ms, calls, handler, names, bounds, member, done⟩ := ran_row did
  simp [rows] at member
  subst member
  rw [lock_eq] at done
  replace done := (RanCalling.exactly bounds done).2
  have long := ran_long lockHandler (lock_safe _) (lock_bounded _) bounds done
  obtain ⟨count, v, new, saw, sat, read, computed, _, moved⟩ := Handler.ran_transfer lockHandler (lock_safe _)
    (lock_bounded _) (spl := lockTransfer) (when_ := fun _ _ _ => true) (fun _ _ _ _ => rfl) bounds done
    (by decide) (fun _ => ⟨(by decide : (1 : Fin 7) ≠ 3), (by decide : (1 : Fin 7) ≠ 5)⟩)
  generalize trailingInputs c ms signers data _ (prefixIndex 7 count) 7 = x at *
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ : x.key 0 = realm ∧ x.key 1 = escrow ∧ x.key 2 = voter ∧
      x.key 3 = coins ∧ x.key 4 = mint ∧ x.key 5 = vault ∧ x.key 6 = tokenProgram := by
    simpa [List.ofFn_succ] using saw.keys.symm.trans names
  dsl_unpack lockHandler at read computed
  obtain ⟨classic, _, token⟩ := moved
  replace classic : x.key 6 = splTokenProgId := eq_of_beq classic
  obtain ⟨_, sent, wrote⟩ := token classic
  obtain ⟨amount, asked, theirs, rfl⟩ := read
  dsl_unpack amountOf at asked
  obtain ⟨sameMint, sameVault, positive, rfl⟩ := asked
  have isRealm := genuine saw bounds 0 _ (sat (0, _) List.mem_cons_self) rfl rfl rfl
  have satEscrow := sat (1, _) (List.mem_cons_of_mem _ List.mem_cons_self)
  have satVoter := sat (2, { signer := true }) (by simp [lockHandler])
  obtain ⟨a, get, seen, owned, live⟩ := saw.account satEscrow rfl
  have size := size_exact saw bounds satEscrow rfl
  replace owned : (c.acctOrEmpty (x.key 1)).owner = pid := saw.acct 1 ▸ seen ▸ owned
  replace live : (c.acctOrEmpty (x.key 1)).lamports ≠ 0 := saw.acct 1 ▸ seen ▸ live
  let until_ := if byteArrayReadU32 (x.acct 1).data 0 == 0 then 0 else byteArrayReadU64 (x.acct 1).data 80
  have here := written_one (k := x.key 1) (words := escrowWords (x.key 0) (x.key 2) new until_) wrote
    (escrow_apart sent size) get
  replace sent : Transferred c c' (x.key 4) (x.key 3) (x.key 5) (x.key 2) (byteArrayReadU64 x.ix 1) := sent
  obtain ⟨record, same, resized⟩ := escrow_written size here
  change (Scalar.add (if byteArrayReadU32 (x.acct 1).data 0 == 0 then 0 else byteArrayReadU64 (x.acct 1).data 72)
    (byteArrayReadU64 x.ix 1)).eval = .ok new at computed
  change (if byteArrayReadU32 (x.acct 1).data 0 == 0 then Query.eval _ x else Query.eval _ x) = _ at theirs
  subst until_
  simp only [saw.acct, saw.data] at sameMint sameVault positive computed theirs record sent
  refine ⟨long, positive, saw.signed satVoter rfl, isRealm, sameMint.symm, sameVault.symm, classic, sent,
    ⟨congrArg ChainAcct.lamports same ▸ live, (congrArg ChainAcct.owner same).trans owned, resized.trans size,
      by rw [record]⟩, by rw [record], by rw [record],
    ?_, ⟨same, resized⟩, fun k out => ?_⟩
  · change if byteArrayReadU32 (c.acctOrEmpty (x.key 1)).data 0 = 0 then _ else _
    split
    · next fresh =>
      simp only [fresh, beq_self_eq_true, ite_true] at theirs computed record
      dsl_unpack Query.signer at theirs
      obtain ⟨sum, _⟩ := add_ok computed
      rw [record]
      refine ⟨?_, ?_, rfl⟩
      · rw [saw.signer] at theirs
        exact of_decide_eq_true theirs
      · exact sum.trans (UInt64.zero_add _)
    · next used =>
      simp only [used, beq_iff_eq, ite_false] at theirs computed record
      dsl_unpack Query.signer at theirs
      obtain ⟨magic, sameRealm, sameOwner⟩ := theirs
      rw [saw.acct] at sameRealm sameOwner
      rw [record]
      exact ⟨⟨live, owned, size, magic⟩, sameRealm, sameOwner, rfl, (add_ok computed).2⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at out
    refine wrote.others k (fun member => out.1 ?_) (fun member => ?_)
    · exact List.mem_singleton.mp member
    · rcases List.mem_cons.mp member with same | member
      · exact out.2.1 same
      · exact out.2.2 (List.mem_singleton.mp member)

end Percolator.Governance.Proofs.Lock
