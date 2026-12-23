import LeanSVM.Verify.CalleeLinkDepth
import LeanSVM.Verify.Specs
import LeanSVM.Verify.DslPdaSeedTable
import LeanSVM.Verify.DslCalleeCompCommit
import LeanSVM.Verify.CpiCommitAuto
import LeanSVM.Verify.TransactionHandlerAccepted
import LeanSVM.Verify.CpiPolicyNested

/-! Draft, for lean-svm: what a call to a program with a known entrypoint did. -/
set_option autoImplicit false
namespace LeanSVM.Verify.CalleeDraft
open LeanSVM

/-- The accounts of the call, as the accounts of an instruction. -/
def metasOf (accounts : List (Pubkey × Bool × Bool)) : List TxAccMeta :=
  accounts.map fun a => { key := a.1, isWritable := a.2.1 }

/-- `Presents`, and the rest of what a called program sees: the clock, the rent and which accounts are programs. -/
structure Shown (mem : UInt64 → UInt8) (inv : CpiInvocation) (program : Pubkey) (data : List UInt8)
    (accounts : List (Pubkey × Bool × Bool)) (c₁ : Chain) : Prop extends
    Presents mem inv program data accounts c₁ where
  slot : c₁.slot = inv.slot
  time : c₁.unixTimestamp = inv.unixTimestamp
  epoch : c₁.epoch = inv.epoch
  epochStart : c₁.epochStartTimestamp = inv.epochStartTimestamp
  leader : c₁.leaderScheduleEpoch = inv.leaderScheduleEpoch
  rent : c₁.rent = inv.rent
  /-- An account is a program on `c₁` exactly if the called program is told so. -/
  programs : ∀ (i : Nat) a info, accounts[i]? = some a → inv.infos[i]? = some info →
    (c₁.acctOrEmpty a.1).executable = ((cpiCalleeAccSpec mem inv info).isExecutable != 0)

/-- The memory `mem'` that the call returns holds what `c'` holds, for every writable account that the call did not
    resize, whoever owns it. `Answered` is this for the accounts that the called program owns. -/
def Holds (mem' : UInt64 → UInt8) (inv : CpiInvocation) (accounts : List (Pubkey × Bool × Bool)) (c' : Chain) :
    Prop :=
  ∀ (i : Nat) a info, accounts[i]? = some a → inv.infos[i]? = some info → a.2.1 = true →
    memReadU64 mem' (info.lamportsPtr + 8) = info.dataLen →
    CpiAccountSnapshot.of (c'.acctOrEmpty a.1) = { cpiSnapshot mem' info with key := pubkeyToBytes a.1 }

/-- One successful instruction of `entry` at `program`, on the chain `c₁`, with these accounts and data, leaving `c'`.
    What it calls obeys the rules of a step (`CpiPolicyNested`, `PinnedUnlinked`). -/
def Ran (program : Pubkey) (entry : Ptr → SolanaM Unit) (data : List UInt8)
    (accounts : List (Pubkey × Bool × Bool)) (c₁ c' : Chain) : Prop :=
  ∃ inner linked returns signers ix post,
    CpiPolicyNested program inner ∧ PinnedUnlinked linked ∧ ix.data.toList = data ∧
    (∀ k, k ∈ signers ↔ ∃ w, (k, w, true) ∈ accounts) ∧
    AgaveTxBounds c₁ (metasOf accounts) signers ix ∧
    entry ACC_MEM_LO { serializeTxWithCpi c₁ (metasOf accounts) signers ix program inner with
      linkedCalleeProgs := linked, cpiReturnDataHandler := returns } = .ok () post ∧
    c' = commitIx c₁ (metasOf accounts) signers post

/-- ASSUMED about Solana and about what is deployed: `program` runs `entry`, and the calls go to it as calls do there.
    `linked` is the list of programs whose changes to accounts of other owners come back to the caller (a token
    account that the called program moved). The rest says: a call that `cpi` answers with success is a successful
    instruction of `entry` on the chain at the call, and the caller gets that instruction's result. -/
def Deployed (program : Pubkey) (entry : Ptr → SolanaM Unit) (cpi : VerifyCpiHandler)
    (linked : List (List UInt8)) : Prop :=
  pubkeyToBytes program ∈ linked ∧
  ∀ mem inv mem' data accounts c₁, Shown mem inv program data accounts c₁ → cpi mem inv = (0, mem') →
    ∃ c', Ran program entry data accounts c₁ c' ∧ Holds mem' inv accounts c' ∧
      -- the length that the caller gets back is the length that the account has
      ∀ (i : Nat) a info, accounts[i]? = some a → inv.infos[i]? = some info → a.2.1 = true →
        (memReadU64 mem' (info.lamportsPtr + 8)).toNat = (c'.acctOrEmpty a.1).data.size

/-- `AfterCall`, but it also speaks of the accounts that the called program does not own. A second definition beside
    `AfterCall`, which follows from it. -/
def AfterCallAll (cpi : VerifyCpiHandler) (program : Pubkey) (data : List UInt8)
    (accounts : List (Pubkey × Bool × Bool)) (c₁ c₂ : Chain) : Prop :=
  ∃ mem inv mem', Shown mem inv program data accounts c₁ ∧ cpi mem inv = (0, mem') ∧
    (∀ key, (∀ signer, (key, true, signer) ∉ accounts) → c₂.acctOrEmpty key = c₁.acctOrEmpty key) ∧
    Holds mem' inv accounts c₂

/-- The lemma. `c₂` is the chain that our instruction continues on; `c'` is what the called program left. They agree on
    every writable account that the called program did not resize. -/
theorem AfterCallAll.ran {program : Pubkey} {entry : Ptr → SolanaM Unit} {cpi : VerifyCpiHandler}
    {linked : List (List UInt8)} {data : List UInt8} {accounts : List (Pubkey × Bool × Bool)} {c₁ c₂ : Chain}
    (deployed : Deployed program entry cpi linked) (call : AfterCallAll cpi program data accounts c₁ c₂) :
    ∃ c', Ran program entry data accounts c₁ c' ∧
      ∀ k signer, (k, true, signer) ∈ accounts → (c'.acctOrEmpty k).data.size = (c₁.acctOrEmpty k).data.size →
        CpiAccountSnapshot.of (c₂.acctOrEmpty k) = CpiAccountSnapshot.of (c'.acctOrEmpty k) := by
  obtain ⟨mem, inv, mem', shown, answered, -, held⟩ := call
  obtain ⟨c', run, held', lengths⟩ := deployed.2 mem inv mem' data accounts c₁ shown answered
  refine ⟨c', run, fun k signer declared same => ?_⟩
  obtain ⟨i, at_⟩ := List.getElem?_of_mem declared
  have each := congrArg (fun l => l[i]?) shown.infos
  simp only [List.getElem?_map, at_, Option.map_some, Option.map_eq_some_iff] at each
  obtain ⟨info, here, snapshot⟩ := each
  have length := congrArg (fun a => a.data.length) snapshot
  simp only [cpiSnapshot, CpiAccountSnapshot.of, Array.length_toList] at length
  have read : ∀ (n : Nat) (p : UInt64), (memReadBytes mem p n).length = n := by
    intro n
    induction n with
    | zero => exact fun _ => rfl
    | succ n ih => exact fun p => congrArg Nat.succ (ih (p + 1))
  have size : (c₁.acctOrEmpty k).data.size = info.dataLen.toNat := length.symm.trans (read _ _)
  have word : memReadU64 mem' (info.lamportsPtr + 8) = info.dataLen :=
    UInt64.toNat_inj.mp ((lengths i _ info at_ here rfl).trans (same.trans size))
  exact (held i _ info at_ here rfl word).trans (held' i _ info at_ here rfl word).symm

/-- TO PROVE, in place of `AcceptedCall` in `accepted_call` and `accepted_signed`, when the called program is in
    `linked`: after the handler's writes (`c₁`) the call was shown `c₁`, `cpi` accepted it, and `c'` holds what it left
    in every writable account that was not resized. -/
def AcceptedAll (cpi : VerifyCpiHandler) (program : Pubkey) (data : List UInt8)
    (accounts : List (Pubkey × Bool × Bool)) (pid : Pubkey)
    (writes : List (Pubkey × HandlerContract.Contract.Words)) (c c' : Chain) : Prop :=
  ∃ c₁ mem inv mem', Wrote c c₁ pid writes ∧ Shown mem inv program data accounts c₁ ∧ cpi mem inv = (0, mem') ∧
    Holds mem' inv accounts c'

/-! ### A witness: one real entry for which `Deployed` holds -/
namespace Witness
open LeanSVM.Verify.CalleeLinkDepth

/-- One account of 8 data bytes and 8 bytes of instruction data, which it stores in the account. -/
def entry (input : Ptr) : SolanaM Unit := do
  let n ← rawLoadU64 input
  SolanaM.require (n == 1) 1
  -- it signs, it is writable, it is no program
  let signs ← rawLoadU8 (input + 9)
  SolanaM.require (signs == 1) 1
  let writes ← rawLoadU8 (input + 10)
  SolanaM.require (writes == 1) 1
  let exec ← rawLoadU8 (input + 11)
  SolanaM.require (exec == 0) 1
  let len ← rawLoadU64 (input + 88)
  SolanaM.require (len == 8) 1
  let ixLen ← rawLoadU64 (input + 10352)
  SolanaM.require (ixLen == 8) 1
  let v ← rawLoadU64 (input + 10360)
  rawStoreU64 (input + 96) v

theorem entry_ok (input : Ptr) (s s' : SvmState) : entry input s = .ok () s' ↔
    s.readU64 input = 1 ∧ s.readU8 (input + 9) = 1 ∧ s.readU8 (input + 10) = 1 ∧ s.readU8 (input + 11) = 0 ∧
      s.readU64 (input + 88) = 8 ∧ s.readU64 (input + 10352) = 8 ∧
      s' = s.writeU64 (input + 96) (s.readU64 (input + 10360)) := by
  unfold entry
  simp only [bind_ok_iff, rawLoadU64_ok_iff, rawLoadU8_ok_iff, require_ok_iff, rawStoreU64_ok_iff, beq_iff_eq,
    and_assoc, exists_and_left, exists_eq_left, exists_const]

/-- The call handler that runs `entry` at `program`, as `depthCpiHandler` does. -/
def handler (program : Pubkey) : VerifyCpiHandler :=
  depthCpiHandler (fun k => if k = program then some entry else none) 1

private theorem same_bytes {m₁ m₂ : UInt64 → UInt8} : ∀ (n : Nat) (p q : UInt64),
    (∀ k < n, m₁ (p + UInt64.ofNat k) = m₂ (q + UInt64.ofNat k)) → memReadBytes m₁ p n = memReadBytes m₂ q n
  | 0, _, _, _ => rfl
  | n + 1, p, q, same => by
    have first : m₁ p = m₂ q := by simpa using same 0 (Nat.zero_lt_succ n)
    have shift : ∀ (x : UInt64) (k : Nat), x + 1 + UInt64.ofNat k = x + UInt64.ofNat (k + 1) := fun x k => by
      rw [UInt64.add_assoc, UInt64.add_comm 1, ← UInt64.ofNat_one, ← UInt64.ofNat_add]
    have rest := same_bytes (m₁ := m₁) (m₂ := m₂) n (p + 1) (q + 1) fun k hk => by
      rw [shift, shift]
      exact same (k + 1) (Nat.succ_lt_succ hk)
    simp only [memReadBytes, first, rest]

private theorem stride8 (spec : SerializedAccSpec) (first : spec.isDup = false) (len : spec.dataLen = 8) :
    totalAccsBytes [spec] = 10344 := by
  change spec.stride.toNat + 0 = 10344
  unfold SerializedAccSpec.stride
  rw [first, len]
  rfl

theorem deployed (program : Pubkey) :
    Deployed program entry (handler program) [pubkeyToBytes program] := by
  refine ⟨List.mem_singleton.mpr rfl, fun mem inv mem' data accounts c₁ shown run => ?_⟩
  have callee : memReadPubkey mem inv.progKeyPtr = program :=
    pubkeyToBytes_injective ((memReadBytes_32_eq_pubkeyToBytes_mem _ _).symm.trans shown.program)
  -- what the successful call did
  obtain ⟨cs, cs', marshal, ran, same⟩ : ∃ cs cs',
      (∃ inner linked ret, marshalCpiCalleeStateWith program mem inv inner linked ret = some cs) ∧
      entry ACC_MEM_LO cs = .ok () cs' ∧ mem' = commitCpiCalleeWritable mem inv cs' := by
    simp only [handler, depthCpiHandler, depthCpiFullHandler, callee, ↓reduceIte] at run
    split at run
    · simp at run
    split at run
    · simp at run
    split at run
    · simp at run
    next cs marshal =>
      split at run
      next cs' ran =>
        split at run
        · exact ⟨cs, cs', ⟨_, _, _, marshal⟩, ran, (congrArg Prod.snd run).symm⟩
        · simp at run
      next => simp at run
  obtain ⟨inner, linked, ret, marshal⟩ := marshal
  obtain ⟨one, signs, writes, exec, size8, ixLen8, post⟩ := (entry_ok _ _ _).mp ran
  have valid := marshalCpiCalleeState_valid_input marshal
  -- one account
  have bounds := (marshalCpiCalleeStateWith_elim marshal).1
  unfold CpiCalleeMarshalBounds at bounds
  cases resolved : resolveCpiInfos mem inv with
  | none => rw [resolved] at bounds; exact bounds.elim
  | some found =>
    rw [resolved] at bounds
    have count : (cpiCalleeAccSpecs mem inv).length = 1 := by
      have h := valid.numAccsEq.symm.trans one
      have small : (cpiCalleeAccSpecs mem inv).length < 2 ^ 64 := valid.lenLt64
      have := congrArg UInt64.toNat h
      rwa [UInt64.toNat_ofNat_of_lt' small] at this
    have foundLen : found.length = 1 := (cpiCalleeAccSpecs_length resolved).symm.trans count
    have metasLen : (decodeCpiMetas mem inv.metasPtr inv.metasLen.toNat).length = 1 := by
      rw [decodeCpiMetas_length, ← resolveCpiInfos_length resolved, foundLen]
    have accountsLen : accounts.length = 1 := by
      have := congrArg List.length shown.metas
      rw [List.length_map, List.length_map, metasLen] at this
      exact this.symm
    obtain ⟨a, rfl⟩ := List.length_eq_one_iff.mp accountsLen
    obtain ⟨info, infos⟩ : ∃ info, inv.infos = [info] := by
      have := congrArg List.length shown.infos
      rw [List.length_map, List.length_map] at this
      exact List.length_eq_one_iff.mp this
    have snapshot : cpiSnapshot mem info = CpiAccountSnapshot.of (c₁.acctOrEmpty a.1) := by
      have := shown.infos
      rw [infos] at this
      exact (List.cons.inj this).1
    have member : info ∈ inv.infos := infos ▸ List.mem_singleton_self _
    have slot := shown.slots info member
    obtain ⟨m, metas⟩ := List.length_eq_one_iff.mp metasLen
    have metaKey : memReadPubkey mem info.keyPtr = memReadPubkey mem m.pubkeyPtr := by
      have metaBytes : memReadBytes mem m.pubkeyPtr 32 = pubkeyToBytes a.1 := by
        have := shown.metas
        rw [metas] at this
        exact congrArg Prod.fst (List.cons.inj this).1
      have infoBytes := congrArg CpiAccountSnapshot.key snapshot
      have key : (c₁.acctOrEmpty a.1).key = a.1 := by
        unfold Chain.acctOrEmpty
        cases h : c₁.accts a.1 with
        | none => rfl
        | some x => exact c₁.keysConsistent _ x h
      simp only [cpiSnapshot, CpiAccountSnapshot.of, key] at infoBytes
      rw [memReadBytes_32_eq_pubkeyToBytes_mem] at infoBytes metaBytes
      exact pubkeyToBytes_injective (infoBytes.trans metaBytes.symm)
    have foundEq : found = [info] := by
      have first : resolveCpiInfos mem inv = some [info] := by
        have matched : resolveKey (cpiInfoKey mem) (cpiInfoPool inv) (cpiMetaKey mem m) = some info := by
          unfold resolveKey cpiInfoPool
          rw [infos, List.singleton_append, List.find?_cons_of_pos]
          exact decide_eq_true metaKey
        unfold resolveCpiInfos
        rw [metas]
        simp only [List.map_cons, List.map_nil, resolveKeys, matched]
      exact Option.some.inj (resolved.symm.trans first)
    subst foundEq
    have specs : cpiCalleeAccSpecs mem inv = [cpiCalleeAccSpec mem inv info] := by
      simp [cpiCalleeAccSpecs, resolved, cpiCalleeAccSpecsOf, cpiCalleeAccSpecsAux, cpiCalleeAccSpec, findKeyIdx]
    rw [specs] at valid
    have p0 : accPtr ACC_MEM_LO [cpiCalleeAccSpec mem inv info] 0 = ACC_MEM_LO + 8 := by
      simp [accPtr, accOffsetNat]
    have head := valid.slotsValid 0 Nat.zero_lt_one
    rw [p0] at head
    simp only [ValidAccSlot, List.getElem_cons_zero, show (cpiCalleeAccSpec mem inv info).isDup = false from rfl,
      Bool.false_eq_true, ↓reduceIte] at head
    obtain ⟨-, signerIn, writableIn, execIn, -, ownerIn, lamportsIn, lenIn, -⟩ := head
    -- what the callee was shown about the account
    have shownSigner : cpiMetaAllowsSign mem inv info = true := by
      have := signerIn
      rw [show ACC_MEM_LO + 8 + ABI.accIsSignerOffset = ACC_MEM_LO + 9 by decide, signs] at this
      change 1 = (if cpiMetaAllowsSign mem inv info then 1 else 0 : UInt8) at this
      cases h : cpiMetaAllowsSign mem inv info
      · simp [h] at this
      · rfl
    have signer : a.2.2 = true := by
      unfold cpiMetaAllowsSign at shownSigner
      split at shownSigner
      · cases shownSigner
      dsimp only at shownSigner
      rw [Bool.and_eq_true, metas, List.any_cons, List.any_nil, Bool.or_false, Bool.and_eq_true] at shownSigner
      have listed := shown.metas
      rw [metas] at listed
      exact (congrArg (fun x => x.2.2) (List.cons.inj listed).1).symm.trans shownSigner.2.1
    have shownWritable : a.2.1 = true := by
      have allowed : cpiMetaAllowsWrite mem inv info = true := by
        have := writableIn
        rw [show ACC_MEM_LO + 8 + ABI.accIsWritableOffset = ACC_MEM_LO + 10 by decide, writes] at this
        change 1 = (if cpiMetaAllowsWrite mem inv info then 1 else 0 : UInt8) at this
        cases h : cpiMetaAllowsWrite mem inv info
        · simp [h] at this
        · rfl
      unfold cpiMetaAllowsWrite at allowed
      split at allowed
      · cases allowed
      rw [metas, List.any_cons, List.any_nil, Bool.or_false, Bool.and_eq_true] at allowed
      have listed := shown.metas
      rw [metas] at listed
      exact (congrArg (fun x => x.2.1) (List.cons.inj listed).1).symm.trans allowed.1
    have shownExec : (c₁.acctOrEmpty a.1).executable = false := by
      have := execIn
      rw [show ACC_MEM_LO + 8 + ABI.accIsExecutableOffset = ACC_MEM_LO + 11 by decide, exec] at this
      rw [shown.programs 0 a info rfl (by rw [infos]; rfl), ← this]
      rfl
    have len8 : info.dataLen = 8 := by
      have := lenIn
      rw [show ACC_MEM_LO + 8 + ABI.accDataLenOffset = ACC_MEM_LO + 88 by decide] at this
      exact this.symm.trans size8
    have stride : totalAccsBytes [cpiCalleeAccSpec mem inv info] = 10344 := stride8 _ rfl len8
    have after : afterAccsPtr ACC_MEM_LO [cpiCalleeAccSpec mem inv info] = ACC_MEM_LO + 10352 := by
      unfold afterAccsPtr accPtr
      change ACC_MEM_LO + 8 + UInt64.ofNat (totalAccsBytes [cpiCalleeAccSpec mem inv info]) = _
      rw [stride]
      decide
    have dataLen8 : inv.dataLen = 8 := by
      have := valid.ixLenEq
      rw [after] at this
      exact this.symm.trans ixLen8
    have bytes : data = memReadBytes mem inv.dataPtr 8 := by
      rw [← shown.data, dataLen8]
      rfl
    have dataSize : data.length = 8 := by rw [bytes]; rfl
    have old := snapshot
    simp only [cpiSnapshot, CpiAccountSnapshot.of, CpiAccountSnapshot.mk.injEq, len8] at old
    obtain ⟨-, oldLamports, oldOwner, oldData⟩ := old
    have oldSize : (c₁.acctOrEmpty a.1).data.size = 8 := by
      have := congrArg List.length oldData
      simpa [memReadBytes, Array.length_toList] using this.symm
    -- the same instruction on the chain
    let ms : List TxAccMeta := metasOf [a]
    let sg : List Pubkey := if a.2.2 then [a.1] else []
    let ix : ByteArray := ByteArray.mk data.toArray
    have ixSize : ix.size = 8 := by
      change data.toArray.size = 8
      rw [List.size_toArray, dataSize]
    obtain ⟨spec, specs2, specData, specOwner, specLamports, notDup, specSigner, specWritable, specExec⟩ :
        ∃ spec, txAccSpecs c₁ ms sg = [spec] ∧
        spec.dataLen = 8 ∧ spec.owner = (c₁.acctOrEmpty a.1).owner ∧
        spec.lamports = (c₁.acctOrEmpty a.1).lamports ∧ spec.isDup = false ∧
        spec.isSigner = 1 ∧ spec.isWritable = 1 ∧ spec.isExecutable = 0 := by
      refine ⟨_, rfl, ?_, rfl, rfl, rfl, ?_, ?_, ?_⟩
      · change UInt64.ofNat (c₁.acctOrEmpty a.1).data.size = 8
        rw [oldSize]
        rfl
      · simp [findKeyIdx, sg, signer]
      · simp [findKeyIdx, ms, metasOf, metaIsWritable, shownWritable]
      · simp [findKeyIdx, shownExec]
    have stride2 : totalAccsBytes [spec] = 10344 := stride8 spec notDup specData
    have bounds2 : AgaveTxBounds c₁ ms sg ix := by
      refine ⟨Nat.le_of_lt_succ (show 1 < 256 by omega), fun x member => ?_, ?_⟩
      · rw [List.mem_singleton.mp member, oldSize]
        decide
      · rw [specs2, stride2, ixSize]
        decide
    let s0 : SvmState := { serializeTxWithCpi c₁ ms sg ix program defaultCpiHandler with
      linkedCalleeProgs := [], cpiReturnDataHandler := fun _ _ => none }
    have valid2 := serializeTx_valid_input c₁ ms sg ix program bounds2.1 bounds2.2.1 bounds2.2.2
    rw [specs2, ixSize] at valid2
    have numAccs : s0.readU64 ACC_MEM_LO = 1 := valid2.numAccsEq
    have head2 := valid2.slotsValid 0 Nat.zero_lt_one
    have p1 : accPtr ACC_MEM_LO [spec] 0 = ACC_MEM_LO + 8 := by simp [accPtr, accOffsetNat]
    rw [p1] at head2
    simp only [ValidAccSlot, List.getElem_cons_zero, notDup, Bool.false_eq_true, ↓reduceIte] at head2
    obtain ⟨-, signer2, writable2, exec2, -, owner2, lamports2, len2, -⟩ := head2
    have flags : s0.readU8 (ACC_MEM_LO + 9) = 1 ∧ s0.readU8 (ACC_MEM_LO + 10) = 1 ∧
        s0.readU8 (ACC_MEM_LO + 11) = 0 := by
      rw [show ACC_MEM_LO + 9 = ACC_MEM_LO + 8 + ABI.accIsSignerOffset by decide,
        show ACC_MEM_LO + 10 = ACC_MEM_LO + 8 + ABI.accIsWritableOffset by decide,
        show ACC_MEM_LO + 11 = ACC_MEM_LO + 8 + ABI.accIsExecutableOffset by decide]
      exact ⟨signer2.trans specSigner, writable2.trans specWritable, exec2.trans specExec⟩
    change readPubkey (serializeTx c₁ ms sg ix program) _ = _ at owner2
    have ownerAt : readPubkey s0 (ACC_MEM_LO + 48) = (c₁.acctOrEmpty a.1).owner := by
      rw [show ACC_MEM_LO + 48 = AccountView.ownerPtr (ACC_MEM_LO + 8) by decide]
      exact owner2.trans specOwner
    have lamportsAt : s0.readU64 (ACC_MEM_LO + 80) = (c₁.acctOrEmpty a.1).lamports := by
      rw [show ACC_MEM_LO + 80 = ACC_MEM_LO + 8 + ABI.accLamportsOffset by decide]
      exact lamports2.trans specLamports
    have lenAt : s0.readU64 (ACC_MEM_LO + 88) = 8 := by
      rw [show ACC_MEM_LO + 88 = ACC_MEM_LO + 8 + ABI.accDataLenOffset by decide]
      exact len2.trans specData
    have ixLenAt : s0.readU64 (ACC_MEM_LO + 10352) = 8 := by
      have := valid2.ixLenEq
      have after2 : afterAccsPtr ACC_MEM_LO [spec] = ACC_MEM_LO + 10352 := by
        unfold afterAccsPtr accPtr
        change ACC_MEM_LO + 8 + UInt64.ofNat (totalAccsBytes [spec]) = _
        rw [stride2]
        decide
      rw [after2] at this
      exact this
    let post2 := s0.writeU64 (ACC_MEM_LO + 96) (s0.readU64 (ACC_MEM_LO + 10360))
    have ran2 : entry ACC_MEM_LO s0 = .ok () post2 :=
      (entry_ok _ _ _).mpr ⟨numAccs, flags.1, flags.2.1, flags.2.2, lenAt, ixLenAt, rfl⟩
    have both : ∀ (i : Nat) b info', [a][i]? = some b → inv.infos[i]? = some info' → b.2.1 = true →
        (memReadU64 mem' (info'.lamportsPtr + 8) = info'.dataLen →
          CpiAccountSnapshot.of ((commitIx c₁ ms sg post2).acctOrEmpty b.1) =
            { cpiSnapshot mem' info' with key := pubkeyToBytes b.1 }) ∧
        (memReadU64 mem' (info'.lamportsPtr + 8)).toNat = ((commitIx c₁ ms sg post2).acctOrEmpty b.1).data.size := by
      intro i b info' at_ here writable
      have i0 : i = 0 := by
        have := (List.getElem?_eq_some_iff.mp at_).1
        simpa using this
      subst i0
      rw [infos] at here
      obtain rfl := Option.some.inj here
      obtain rfl := Option.some.inj at_
      have allows : cpiMetaAllowsWrite mem inv info = true :=
        cpiCalleeIsWritable_implies_cpiMetaAllowsWrite _ _ _ _
          ((shown.privileges 0 a info rfl (by rw [infos]; rfl)).1 writable)
      -- the addresses
      have low := slot.low
      have high := slot.high
      have entryBelow := slot.entry
      have stackLow : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
      have accLow : ACC_MEM_LO.toNat = 17179869184 := by decide
      have small : ∀ (x : UInt64) (n k : Nat), x.toNat = n → n + k < 2 ^ 64 → (x + UInt64.ofNat k).toNat = n + k :=
        fun x n k hx h => by rw [u64_add_ofNat_toNat_noWrap (by omega), hx]
      rw [len8] at high
      have len8n : (8 : UInt64).toNat = 8 := rfl
      rw [len8n] at high
      let L := info.lamportsPtr
      have LL : L.toNat = info.lamportsPtr.toNat := rfl
      have ownerNat : info.ownerPtr.toNat = L.toNat - 32 := by
        rw [slot.owner]
        exact UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by change 32 ≤ L.toNat; omega))
      have dataNat : info.dataPtr.toNat = L.toNat + 16 := by
        rw [slot.data, show (16 : UInt64) = UInt64.ofNat 16 from rfl]
        exact small _ _ 16 rfl (by omega)
      have lenNat : (L + 8).toNat = L.toNat + 8 := by
        rw [show (8 : UInt64) = UInt64.ofNat 8 from rfl]
        exact small _ _ 8 rfl (by omega)
      have infoNat : (info.infoPtr + 16).toNat = info.infoPtr.toNat + 16 := by
        rw [show (16 : UInt64) = UInt64.ofNat 16 from rfl]
        exact small _ _ 16 rfl (by omega)
      -- the memory that the call returns
      have specsOf : cpiCalleeAccSpecsOf mem inv [info] = [cpiCalleeAccSpec mem inv info] := by
        rw [← specs]
        simp [cpiCalleeAccSpecs, resolved]
      have returned : mem' = commitOneCpiAccount mem inv cs' (ACC_MEM_LO + 8) info mem := by
        rw [same]
        unfold commitCpiCalleeWritable
        rw [resolved]
        simp only [specsOf, commitCpiCalleeWritableGo,
          show (cpiCalleeAccSpec mem inv info).isDup = false from rfl, Bool.false_eq_true, ↓reduceIte, p0]
      have lamportsFit : info.lamportsPtr.toNat + 8 ≤ 2 ^ 64 := by omega
      unfold commitOneCpiAccount at returned
      simp only [allows, Bool.not_true, Bool.false_eq_true, ↓reduceIte, lamportsFit, decide_true, len8, len8n]
        at returned
      have outside : ∀ x : UInt64, x.toNat < L.toNat ∨ L.toNat + 8 ≤ x.toNat → ∀ (m : UInt64 → UInt8) (v : UInt64),
          memWriteU64 m info.lamportsPtr v x = m x := fun x h m v =>
        memWriteU64_outside m info.lamportsPtr x v lamportsFit (by
          unfold inSpan
          rw [len8n]
          change ¬(L.toNat ≤ x.toNat ∧ x.toNat < L.toNat + 8)
          omega)
      have retOwner : ∀ k < 32, mem' (info.ownerPtr + UInt64.ofNat k) = cs'.mem (ACC_MEM_LO + 48 + UInt64.ofNat k) := by
        intro k hk
        have at_ : (info.ownerPtr + UInt64.ofNat k).toNat = L.toNat - 32 + k := small _ _ _ ownerNat (by omega)
        rw [returned, outside _ (by omega)]
        unfold memPatchRange
        rw [ite_eq_right (by omega), ite_eq_right (by rw [lenNat]; omega), ite_eq_right (by rw [infoNat]; omega),
          ite_eq_left (by omega), at_, ownerNat, Nat.add_sub_cancel_left,
          show ACC_MEM_LO + 8 + ABI.accOwnerOffset = ACC_MEM_LO + 48 by decide]
      have retData : ∀ k < 8, mem' (info.dataPtr + UInt64.ofNat k) = cs'.mem (ACC_MEM_LO + 96 + UInt64.ofNat k) := by
        intro k hk
        have at_ : (info.dataPtr + UInt64.ofNat k).toNat = L.toNat + 16 + k := small _ _ _ dataNat (by omega)
        rw [returned, outside _ (by omega)]
        unfold memPatchRange
        rw [ite_eq_left (by omega), at_, dataNat, Nat.add_sub_cancel_left,
          show AccountView.dataPtr (ACC_MEM_LO + 8) = ACC_MEM_LO + 96 by decide]
      have retLamports : memReadU64 mem' info.lamportsPtr = cs'.readU64 (ACC_MEM_LO + 80) := by
        rw [returned, memReadU64_writeU64_same,
          show ACC_MEM_LO + 8 + ABI.accLamportsOffset = ACC_MEM_LO + 80 by decide]
      -- the callee's own memory after the store
      have inAcc : ∀ (o k : Nat), o + k < 20000 →
          (ACC_MEM_LO + UInt64.ofNat o + UInt64.ofNat k).toNat = ACC_MEM_LO.toNat + o + k := fun o k h => by
        have first : (ACC_MEM_LO + UInt64.ofNat o).toNat = ACC_MEM_LO.toNat + o := small _ _ _ rfl (by omega)
        exact small _ _ _ first (by omega)
      have at96 : (ACC_MEM_LO + 96).toNat = ACC_MEM_LO.toNat + 96 := by decide
      have keep : ∀ (s : SvmState) (v : UInt64) (x : UInt64),
          x.toNat < ACC_MEM_LO.toNat + 96 ∨ ACC_MEM_LO.toNat + 104 ≤ x.toNat →
          (s.writeU64 (ACC_MEM_LO + 96) v).mem x = s.mem x := fun s v x h =>
        MemBytes.writeU64_mem_outside s _ x v (by omega) (by omega)
      have copied : ∀ (s : SvmState), ∀ k < 8,
          (s.writeU64 (ACC_MEM_LO + 96) (s.readU64 (ACC_MEM_LO + 10360))).mem (ACC_MEM_LO + 96 + UInt64.ofNat k) =
            s.mem (ACC_MEM_LO + 10360 + UInt64.ofNat k) := fun s k hk =>
        DslCalleeCompCommit.mem_eq_of_readU64 (SvmState.readU64_writeU64_same _ _ _) hk
      have keptWord : ∀ (s : SvmState) (v : UInt64),
          (s.writeU64 (ACC_MEM_LO + 96) v).readU64 (ACC_MEM_LO + 80) = s.readU64 (ACC_MEM_LO + 80) := fun s v =>
        MemBytes.readU64_writeU64_disj s _ _ v (by omega) (by decide) (by decide)
      -- the instruction bytes on both sides
      have ixBytes : ∀ k < 8, cs.mem (ACC_MEM_LO + 10360 + UInt64.ofNat k) = mem (inv.dataPtr + UInt64.ofNat k) := by
        intro k hk
        have := marshalCpiCalleeState_ix_byte marshal (off := k) (by rw [dataLen8]; exact hk)
        rwa [specs, after, show ACC_MEM_LO + 10352 + 8 = ACC_MEM_LO + 10360 by decide] at this
      have ixByte2 : ∀ k < 8, s0.mem (ACC_MEM_LO + 10360 + UInt64.ofNat k) = byteArrayRead ix k := by
        intro k hk
        have := serializeTx_ix_byte c₁ ms sg ix program bounds2.2.2 (i := k) (by omega)
        have after2 : afterAccsPtr ACC_MEM_LO [spec] = ACC_MEM_LO + 10352 := by
          unfold afterAccsPtr accPtr
          change ACC_MEM_LO + 8 + UInt64.ofNat (totalAccsBytes [spec]) = _
          rw [stride2]
          decide
        rwa [specs2, after2, show ACC_MEM_LO + 10352 + 8 = ACC_MEM_LO + 10360 by decide] at this
      -- the account on the chain
      have written : (commitIx c₁ ms sg post2).acctOrEmpty a.1 =
          readChainAcctFromSlot post2 a.1 (ACC_MEM_LO + 8) (c₁.acctOrEmpty a.1).executable := by
        have := commitIx_single_writable c₁ { key := a.1, isWritable := a.2.1 } sg post2 writable
        dsimp only at this
        rw [show txAccSpecs c₁ [{ key := a.1, isWritable := a.2.1 }] sg = [spec] from specs2, p1] at this
        unfold Chain.acctOrEmpty
        change (match (commitIx c₁ [{ key := a.1, isWritable := a.2.1 }] sg post2).accts a.1 with
          | some x => x | none => _) = _
        rw [this]
        rfl
      have owner' : readPubkey post2 (ACC_MEM_LO + 48) = (c₁.acctOrEmpty a.1).owner := by
        rw [← ownerAt]
        exact MemBytes.readPubkey_writeU64_disj s0 _ _ _ (by omega) (by decide) (by decide)
      have lamports' : post2.readU64 (ACC_MEM_LO + 80) = (c₁.acctOrEmpty a.1).lamports :=
        (keptWord s0 _).trans lamportsAt
      have len' : post2.readU64 (ACC_MEM_LO + 88) = 8 :=
        (MemBytes.readU64_writeU64_disj s0 _ _ _ (by omega) (by decide) (by decide)).trans lenAt
      have length' : (memReadU64 mem' (info.lamportsPtr + 8)).toNat = 8 := by
        have eight : ∀ k < 8, mem' (info.lamportsPtr + 8 + UInt64.ofNat k) =
            cs'.mem (ACC_MEM_LO + 88 + UInt64.ofNat k) := by
          intro k hk
          have at_ : (info.lamportsPtr + 8 + UInt64.ofNat k).toNat = L.toNat + 8 + k := small _ _ _ lenNat (by omega)
          rw [returned, outside _ (by omega)]
          unfold memPatchRange
          rw [ite_eq_right (by rw [dataNat]; omega), ite_eq_left (by rw [lenNat]; omega), at_, lenNat,
            Nat.add_sub_cancel_left, show ACC_MEM_LO + 8 + ABI.accDataLenOffset = ACC_MEM_LO + 88 by decide]
        have word : memReadU64 mem' (info.lamportsPtr + 8) = cs'.readU64 (ACC_MEM_LO + 88) :=
          (CpiCommitAuto.memReadU64_eq_of_8bytes_ptrs eight).trans (memReadU64_eq_readU64 _ _)
        rw [word, post, MemBytes.readU64_writeU64_disj cs _ _ _ (by omega) (by decide) (by decide), size8]
        rfl
      refine ⟨fun _ => ?_, ?_⟩
      rotate_left
      · rw [length', written]
        exact (show (readByteArray post2 (ACC_MEM_LO + 96) (post2.readU64 (ACC_MEM_LO + 88)).toNat).size = 8 by
          rw [len']
          simp [readByteArray, ByteArray.size]).symm
      rw [written]
      unfold readChainAcctFromSlot CpiAccountSnapshot.of cpiSnapshot
      simp only [CpiAccountSnapshot.mk.injEq, true_and]
      rw [show AccountView.ownerPtr (ACC_MEM_LO + 8) = ACC_MEM_LO + 48 by decide,
        show ACC_MEM_LO + 8 + ABI.accLamportsOffset = ACC_MEM_LO + 80 by decide,
        show ACC_MEM_LO + 8 + ABI.accDataLenOffset = ACC_MEM_LO + 88 by decide,
        show AccountView.dataPtr (ACC_MEM_LO + 8) = ACC_MEM_LO + 96 by decide, owner', lamports', len', len8]
      refine ⟨?_, ?_, ?_⟩
      · rw [retLamports, post, keptWord]
        refine (oldLamports.symm.trans ?_)
        rw [show ACC_MEM_LO + 80 = ACC_MEM_LO + 8 + ABI.accLamportsOffset by decide, lamportsIn]
        rfl
      · have back : memReadBytes mem' info.ownerPtr 32 = memReadBytes cs.mem (ACC_MEM_LO + 48) 32 := by
          refine same_bytes 32 _ _ fun k hk => ?_
          rw [retOwner k hk, post]
          refine keep cs _ _ (Or.inl ?_)
          have := inAcc 48 k (by omega)
          change (ACC_MEM_LO + 48 + UInt64.ofNat k).toNat = _ at this
          omega
        rw [back, memReadBytes_32_eq_pubkeyToBytes, ← oldOwner, memReadBytes_32_eq_pubkeyToBytes_mem]
        rw [show ACC_MEM_LO + 48 = AccountView.ownerPtr (ACC_MEM_LO + 8) by decide, ownerIn]
        rfl
      · change (readByteArray post2 (ACC_MEM_LO + 96) 8).data.toList = memReadBytes mem' info.dataPtr 8
        have chain : (readByteArray post2 (ACC_MEM_LO + 96) 8).data.toList = data := by
          unfold readByteArray
          rw [Array.toList_ofFn]
          refine List.ext_getElem (by rw [List.length_ofFn, dataSize]) fun k h₁ h₂ => ?_
          rw [List.length_ofFn] at h₁
          rw [List.getElem_ofFn]
          refine (copied s0 k h₁).trans ((ixByte2 k h₁).trans ?_)
          unfold byteArrayRead
          rw [dite_eq_left (show k < ix.size by omega)]
          exact List.getElem_toArray ..
        have back : memReadBytes mem' info.dataPtr 8 = memReadBytes mem inv.dataPtr 8 := by
          refine same_bytes 8 _ _ fun k hk => ?_
          rw [retData k hk, post]
          exact (copied cs k hk).trans (ixBytes k hk)
        rw [chain, back, bytes]
    refine ⟨commitIx c₁ ms sg post2, ⟨defaultCpiHandler, [], fun _ _ => none, sg, ix, post2,
      defaultCpiHandler_satisfies_cpiPolicyNested program, unlinked_nil, rfl, ?_, bounds2, ran2, rfl⟩,
      fun i b info' at_ here w => (both i b info' at_ here w).1,
      fun i b info' at_ here w => (both i b info' at_ here w).2⟩
    · intro k
      obtain ⟨key, writable, signer⟩ := a
      cases signer <;> simp [sg]

/-! `deployed` is not empty: one call that `handler` answers with success, and the account changes. -/
namespace Call

def program : Pubkey := ⟨7, 7, 7, 7⟩
def caller : Pubkey := ⟨8, 8, 8, 8⟩
def account : Pubkey := ⟨9, 9, 9, 9⟩
def data : List UInt8 := [1, 2, 3, 4, 5, 6, 7, 8]

def held : ChainAcct :=
  { key := account, owner := program, lamports := 1000, data := ByteArray.mk (List.replicate 8 0).toArray }

def chain : Chain :=
  { accts := fun k => if k = account then some held else none
    keysConsistent := fun k a h => by
      split at h
      · next same =>
        obtain rfl := Option.some.inj h
        exact same.symm
      · cases h }

/-- The caller's input region, with the account at `lamports - 72`, and the call on its stack. -/
def input : SvmState := serializeTx chain [{ key := account, isWritable := true }] [account] ByteArray.empty caller
def stack : UInt64 := 0x200000000
def lamports : UInt64 := ACC_MEM_LO + 80

def mem : UInt64 → UInt8 :=
  let m := memWritePubkey input.mem stack program
  let m := memWriteU64 m (stack + 64) (lamports - 64)
  let m := memWriteU64 m (stack + 72) 0x0101
  let m := memWriteU64 m (stack + 128) 0x0807060504030201
  memWriteU64 m (stack + 208) 8

def info : CpiAccountInfo :=
  { infoPtr := stack + 192, keyPtr := lamports - 64, lamportsPtr := lamports, dataLen := 8,
    dataPtr := lamports + 16, ownerPtr := lamports - 32, isSigner := false, isWritable := true }

def inv : CpiInvocation :=
  { progKeyPtr := stack, metasPtr := stack + 64, metasLen := 1, dataPtr := stack + 128, dataLen := 8,
    infos := [info], seedsPtr := 0, seedsLen := 0, callerProgramId := pubkeyToBytes caller,
    callerSlotPrivileges := input.callerSlotPrivileges, rent := chain.rent, slot := chain.slot,
    unixTimestamp := chain.unixTimestamp, epoch := chain.epoch,
    epochStartTimestamp := chain.epochStartTimestamp, leaderScheduleEpoch := chain.leaderScheduleEpoch }

theorem shown : Shown mem inv program data [(account, true, true)] chain := by
  constructor
  case toPresents =>
    constructor
    case program => decide +kernel
    case data => decide +kernel
    case metas => decide +kernel
    case infos =>
      refine congrArg (fun x => [x]) ?_
      simp only [cpiSnapshot, CpiAccountSnapshot.of, CpiAccountSnapshot.mk.injEq]
      decide +kernel
    case pinned => decide +kernel
    case lengths => decide +kernel
    case stored => decide +kernel
    case privileges =>
      intro i a i' h h'
      match i, h, h' with
      | 0, h, h' =>
        obtain rfl := Option.some.inj h
        obtain rfl := Option.some.inj h'
        decide +kernel
    case slots =>
      intro i' member
      obtain rfl := List.mem_singleton.mp member
      exact ⟨by decide, by decide, by decide, by decide, by decide, by decide⟩
    case executable =>
      intro i a i' h h' _
      match i, h, h' with
      | 0, _, h' =>
        obtain rfl := Option.some.inj h'
        decide +kernel
    case apart =>
      intro x hx y hy ne
      obtain rfl := List.mem_singleton.mp hx
      obtain rfl := List.mem_singleton.mp hy
      exact absurd rfl ne
  case programs =>
    intro i a i' h h'
    match i, h, h' with
    | 0, h, h' =>
      obtain rfl := Option.some.inj h
      obtain rfl := Option.some.inj h'
      decide +kernel
  all_goals rfl

theorem succeeds : (Witness.handler program mem inv).1 = 0 ∧
    memReadBytes (Witness.handler program mem inv).2 (lamports + 16) 8 = data ∧
    memReadBytes mem (lamports + 16) 8 ≠ data := by
  decide +kernel

end Call

end Witness

end LeanSVM.Verify.CalleeDraft
