import LeanSVM.Verify.CalleeLinkDepth
import LeanSVM.Verify.TransactionHandlerCall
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
  programs : ∀ (i : Nat) a info, accounts[i]? = some a → inv.infos[i]? = some info →
    (c₁.acctOrEmpty a.1).executable = cpiIsExecutableKey mem inv info.keyPtr

/-- The memory `mem'` that the call returns holds what `c'` holds, for every writable account that is in `c'` as long
    as it was, whoever owns it. -/
def Holds (mem' : UInt64 → UInt8) (inv : CpiInvocation) (accounts : List (Pubkey × Bool × Bool)) (c' : Chain) :
    Prop :=
  ∀ (i : Nat) a info, accounts[i]? = some a → inv.infos[i]? = some info → a.2.1 = true →
    (c'.acctOrEmpty a.1).data.size = info.dataLen.toNat →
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
    ∃ c', Ran program entry data accounts c₁ c' ∧ Holds mem' inv accounts c'

/-- `AfterCall`, but it also speaks of the accounts that the called program does not own. A second definition beside
    `AfterCall`, which follows from it. -/
def AfterCallAll (cpi : VerifyCpiHandler) (program : Pubkey) (data : List UInt8)
    (accounts : List (Pubkey × Bool × Bool)) (c₁ c₂ : Chain) : Prop :=
  ∃ mem inv mem', Shown mem inv program data accounts c₁ ∧ cpi mem inv = (0, mem') ∧
    (∀ key, (∀ signer, (key, true, signer) ∉ accounts) → c₂.acctOrEmpty key = c₁.acctOrEmpty key) ∧
    Holds mem' inv accounts c₂

/-- The lemma. `c₂` is the chain that our instruction continues on; `c'` is what the called program left. They agree on
    every writable account that was not resized. -/
theorem AfterCallAll.ran {program : Pubkey} {entry : Ptr → SolanaM Unit} {cpi : VerifyCpiHandler}
    {linked : List (List UInt8)} {data : List UInt8} {accounts : List (Pubkey × Bool × Bool)} {c₁ c₂ : Chain}
    (deployed : Deployed program entry cpi linked) (call : AfterCallAll cpi program data accounts c₁ c₂) :
    ∃ c', Ran program entry data accounts c₁ c' ∧
      ∀ k signer, (k, true, signer) ∈ accounts → (c₂.acctOrEmpty k).data.size = (c₁.acctOrEmpty k).data.size →
        (c'.acctOrEmpty k).data.size = (c₁.acctOrEmpty k).data.size →
        CpiAccountSnapshot.of (c₂.acctOrEmpty k) = CpiAccountSnapshot.of (c'.acctOrEmpty k) := by
  obtain ⟨mem, inv, mem', shown, answered, -, held⟩ := call
  obtain ⟨c', run, held'⟩ := deployed.2 mem inv mem' data accounts c₁ shown answered
  refine ⟨c', run, fun k signer declared same₂ same' => ?_⟩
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
  exact (held i _ info at_ here rfl (same₂.trans size)).trans (held' i _ info at_ here rfl (same'.trans size)).symm

end LeanSVM.Verify.CalleeDraft
