import Percolator.Core.Proofs.TradeOp11Chain
import Percolator.Core.Proofs.TradeWithMatcherRunsOk
import Percolator.Core.Proofs.KernelRecords
import LeanSVM.Verify.CalleeWrites

/-!
# Op 23: the chain of the example, the matcher, and the calculation

A taker trades in two markets with a maker who is priced by a matcher, and passes 15 markets. Each of the two holds
positions in eight places at the end or before.

- Market A (key 11): the taker is short 1, the maker long 1; the taker buys 2. Both close 1, both open 1.
- Market B (key 12): the taker is short 1, the maker has nothing; the taker buys 1 and only reduces.
- Market C (key 13): the taker has an unpaid gain of 20 that the market can pay. It is only passed.
- Markets 14 to 18: the taker is long 1. Markets 19 to 24: the maker is long 1. Nobody trades there.
- Market 25: neither holds anything.

The taker has 53 of cash and needs 60 of initial margin afterwards, so the credit is needed.

The kernel evaluates the whole calculation once, in `checked`.
-/
set_option autoImplicit false

namespace Percolator.Core.Audit.TradeOp23.Example
open LeanSVM LeanSVM.Verify Percolator Percolator.Core Percolator.Core.Audit Percolator.Core.Audit.Positions
open Percolator.Core.Audit.TradeOp11.Example (key u64 pk zeros dex market leg order)

def portfolio (k owner ctx capital locked mm im : UInt64) (legs : List UInt8) : ChainAcct :=
  ⟨key k, key 1, 1, ⟨⟨[0x50, 0x46, 0x4C, 0x4F, 0, 0, 0, 0] ++ pk 10 ++ pk owner ++ pk ctx ++ u64 capital ++
    u64 locked ++ u64 mm ++ u64 im ++ legs ++ zeros (768 - legs.length)⟩⟩, false⟩

/-- Long 1 in the market with number `id`, with a full lock. -/
def long (id : UInt64) : List UInt8 := leg SIDE_LONG id (10 + id) 1000000 0 5000000 10000000 5000000

def taker : ChainAcct := portfolio 50 30 0 20000000 33000000 35000000 70000000
  (leg SIDE_SHORT 1 11 1000000 0 5000000 10000000 5000000 ++
   leg SIDE_SHORT 2 12 1000000 0 5000000 10000000 3000000 ++
   leg SIDE_FLAT 3 13 0 20000000 0 0 0 ++ [4, 5, 6, 7, 8].flatMap long)

/-- The maker's portfolio names the matcher's account, key 41. -/
def maker : ChainAcct := portfolio 51 31 41 100000000 35000000 35000000 70000000
  ([1, 9, 10, 11, 12, 13, 14].flatMap long)

def matcher : ChainAcct := ⟨key 40, key 2, 1, ByteArray.empty, true⟩

/-- The matcher's account: `MRET`, status 0, the request's number, then price and quantity for each row. -/
def ctxWith (number : UInt64) (quotes : List UInt64) : List UInt8 :=
  let filled := [0x4D, 0x52, 0x45, 0x54, 0, 0, 0, 0] ++ u64 number ++ quotes.flatMap u64
  filled ++ zeros (144 - filled.length)

def ctx (data : List UInt8) : ChainAcct := ⟨key 41, key 40, 1, ⟨⟨data⟩⟩, false⟩

/-- Six requests were answered before. -/
def old : List UInt8 := ctxWith 6 []

/-- The answer to request 7: 2 of market A at 101, 1 of market B at 99. -/
def quotes : List UInt8 := ctxWith 7 [101000000, 2000000, 99000000, 1000000]

/-- The vault: a token account with 400. -/
def vault : ChainAcct := ⟨key 60, splTokenProgId, 1, ⟨⟨zeros 64 ++ u64 400000000 ++ zeros 93⟩⟩, false⟩

def marketKeys : List Pubkey := (List.range 15).map fun i => key (UInt64.ofNat (11 + i))

def accountsWith (answer : List UInt8) : List ChainAcct :=
  [dex, taker, maker, matcher, ctx answer, vault, market 11 1 1000000 1000000 2 0 0,
    market 12 2 1000000 1000000 2 0 0, market 13 3 0 0 1 20000000 20000000] ++
  (List.range 12).map fun i => market (UInt64.ofNat (14 + i)) (UInt64.ofNat (4 + i)) 1000000 1000000 2 0 0

def chain : Chain := WitnessAuto.mkChain 1 (accountsWith old)

/-- The chain that the matcher leaves. -/
def answered : Chain := WitnessAuto.mkChain 1 (accountsWith quotes)

/-- Buy 2 of A for at most 102, buy 1 of B for at most 99 and only reduce, look at the others. -/
def data : ByteArray := ⟨⟨[IxOp.tradeWithMatcher] ++ ([0, 1] ++ u64 2000000 ++ u64 102000000) ++
  ([1, 1] ++ u64 1000000 ++ u64 99000000) ++ (List.range 13).flatMap fun _ => order 0 0 0⟩⟩

def metas : List TxAccMeta :=
  [⟨key 10, false⟩, ⟨key 50, true⟩, ⟨key 30, false⟩, ⟨key 51, true⟩, ⟨key 40, false⟩, ⟨key 41, true⟩,
    ⟨DslIxSysvar.sysvarInstructionsId, false⟩] ++ marketKeys.map fun k => ⟨k, true⟩

def signers : List Pubkey := [key 30]

/-! ### The matcher -/

/-- What the matcher asks of a call: its own account, writable, of 144 bytes. -/
abbrev Asked (mem : UInt64 → UInt8) (inv : CpiInvocation) (account : CpiAccountInfo) : Prop :=
  cpiMetaAllowsWrite mem inv account = true ∧
    memReadBytes mem account.ownerPtr 32 = pubkeyToBytes (key 40) ∧ account.dataLen = 144

/-- It writes `quotes` into its account, whatever it is asked: it knows which request comes next. -/
def answer : CalleeAnswer := fun mem inv =>
  match inv.infos with
  | account :: _ => if Asked mem inv account then some (overwrite mem account.dataPtr quotes) else none
  | [] => none

theorem quotes_length : quotes.length = 144 := by decide +kernel

theorem own : OnlyOwnData (key 40) answer := by
  intro mem inv mem' done x free
  unfold answer at done
  split at done
  · next account rest is =>
    split at done
    · next asked =>
      cases done
      refine ite_eq_right fun inside => ?_
      rw [quotes_length] at inside
      refine free account (is ▸ List.mem_cons_self) asked.1 asked.2.1 ⟨inside.1, ?_⟩
      rw [asked.2.2]
      exact inside.2
    · cases done
  · cases done

/-- The accounts of the call. -/
def passed : List (Pubkey × Bool × Bool) :=
  [(key 41, true, false), (key 51, false, false), (DslIxSysvar.sysvarInstructionsId, false, false)]

theorem ctx_before : (chain.acctOrEmpty (key 41)).owner = key 40 ∧ (chain.acctOrEmpty (key 41)).lamports = 1 ∧
    (chain.acctOrEmpty (key 41)).data.size = 144 := by decide +kernel

theorem quotes_all {bytes : List UInt8} {mem : UInt64 → UInt8} {inv : CpiInvocation}
    (shown : Presents mem inv (key 40) bytes passed chain) : ∃ account rest, inv.infos = account :: rest ∧
      account.dataLen = 144 ∧ cpiSnapshot mem account = CpiAccountSnapshot.of (chain.acctOrEmpty (key 41)) ∧
      answer mem inv = some (overwrite mem account.dataPtr quotes) := by
  obtain ⟨owner, -, room⟩ := ctx_before
  have infos := shown.infos
  unfold passed at infos
  rw [List.map_cons] at infos
  obtain ⟨account, rest, one, is, -⟩ := List.map_eq_cons_iff.mp infos
  have size : account.dataLen = 144 := by
    have held := congrArg (fun s : CpiAccountSnapshot => s.data.length) is
    change (memReadBytes mem account.dataPtr account.dataLen.toNat).length =
      (chain.acctOrEmpty (key 41)).data.data.toList.length at held
    rw [Overwrite.length_bytes, Array.length_toList] at held
    exact UInt64.toNat_inj.mp (held.trans room)
  have writes : cpiMetaAllowsWrite mem inv account = true :=
    cpiCalleeIsWritable_implies_cpiMetaAllowsWrite mem inv 0 account
      ((shown.privileges 0 (key 41, true, false) account rfl (by
        rw [one]
        rfl)).1 rfl)
  have mine : memReadBytes mem account.ownerPtr 32 = pubkeyToBytes (key 40) :=
    (congrArg CpiAccountSnapshot.owner is).trans (congrArg pubkeyToBytes owner)
  refine ⟨account, rest, one, size, is, ?_⟩
  unfold answer
  rw [one]
  simp only
  rw [ite_eq_left ⟨writes, mine, size⟩]

/-- Whatever chain the call leaves: the matcher's account holds `quotes`, and is otherwise as before. -/
theorem left {bytes : List UInt8} {c₂ : Chain}
    (after : AfterCall (calleeModel (key 40) answer) (key 40) bytes passed chain c₂) :
    (c₂.acctOrEmpty (key 41)).lamports = 1 ∧ (c₂.acctOrEmpty (key 41)).owner = key 40 ∧
      (c₂.acctOrEmpty (key 41)).data = ⟨⟨quotes⟩⟩ := by
  obtain ⟨mem, inv, mem', shown, ran, -, left⟩ := after
  obtain ⟨account, rest, one, size, is, sold⟩ := quotes_all shown
  have now : mem' = overwrite mem account.dataPtr quotes := by
    unfold calleeModel at ran
    rw [ite_eq_left shown.program, sold] at ran
    exact (congrArg Prod.snd ran).symm
  subst now
  obtain ⟨owner, lamports, -⟩ := ctx_before
  have := overwritten_account (i := 0) (a := (key 41, true, false)) shown left rfl (by
    rw [one]
    rfl) rfl owner (by
    rw [size, quotes_length]
    rfl) is
  exact ⟨this.1.trans lamports, this.2⟩

theorem accepts (bytes : List UInt8) : Accepts (calleeModel (key 40) answer) (key 40) bytes passed chain := by
  refine calleeModel_accepts own (by decide +kernel) fun mem inv shown => ?_
  obtain ⟨_, _, _, _, _, sold⟩ := quotes_all shown
  exact ⟨_, sold⟩

/-! ### The call, and what it gives -/

open LeanSVM.Verify.Query LeanSVM.Verify.OfferCall LeanSVM.Verify.VerifiedHandler
open Percolator.Core.Impl.TradeWithMatcher (call)
open Percolator.Core.Audit.TradeText (cash)
open LeanSVM.Verify.OfferCall.OfferCall Percolator.Core.Proofs.KernelRead Percolator.Core.Proofs.KernelRecords

def trade : Call where
  c := chain
  pid := key 1
  sg := signers
  ix := data
  metas := metas
  cpi := calleeModel (key 40) answer
  linked := []
  returns := fun _ _ => none
  enough := by decide
  fits := ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩
  opcode := by decide +kernel
  policy := calleeModel_policy own (by decide) (by decide) _
  unlinked := unlinked_nil

/-- What the program reads on the chain `c`. -/
def reading (c : Chain) : Inputs (Fin 7) :=
  trailingInputs c metas signers data (key 1) (prefixIndex 7 (by decide : 7 ≤ metas.length)) 7

/-- The first pass, with reads that the kernel can run. -/
def beforeFast : { f : Inputs (Fin 7) → UInt64 →
    Except UInt64 (OfferCall.Asked Impl.TradeRecords.Read Impl.TradeRecords.St) //
    ∀ x slot, OfferCall.before call x slot = f x slot } := by
  refine ⟨?f, fun x slot => ?is⟩
  case is =>
    kernel_call [call, Impl.TradeWithMatcher.reads, Impl.TradeRecords.marketAsk, Impl.TradeRecords.position,
      Impl.TradeWithMatcher.order]

/-- The second pass, likewise. -/
def afterFast : { f : Inputs (Fin 7) → Inputs (Fin 7) → OfferCall.Asked Impl.TradeRecords.Read Impl.TradeRecords.St →
    Except UInt64 (List (Pubkey × ByteArray)) // ∀ x y b, OfferCall.after call x y b () = f x y b } := by
  refine ⟨?f, fun x y b => ?is⟩
  case is =>
    kernel_call [call, Impl.TradeWithMatcher.reads, Impl.TradeWithMatcher.asks, Impl.TradeWithMatcher.perAnswer,
      Impl.TradeRecords.atEnd, Impl.TradeRecords.topUp, Impl.TradeRecords.market, Impl.TradeRecords.position,
      Impl.TradeWithMatcher.order]

/-- The new data of the written accounts, computed. -/
def written : Option (List (Pubkey × ByteArray)) :=
  match beforeFast.1 (reading chain) chain.slot with
  | .error _ => none
  | .ok b => if b.read.seq = 6 then (afterFast.1 (reading chain) (reading answered) b).toOption else none

/-- The chain with the new data. -/
def afterOf (o : List (Pubkey × ByteArray)) : Chain :=
  WitnessAuto.mkChain 1 ((accountsWith quotes).map fun a => { a with data := (o.lookup a.key).getD a.data })

def good (o : List (Pubkey × ByteArray)) : Bool :=
  o.map Prod.fst = [key 11, key 12, key 50, key 51] && shortFast.1 (afterOf o) (key 50)

theorem checkedB : written.any good = true := by decide +kernel

/-- The call succeeds as a calculation, writes these four accounts, and leaves the taker short of initial margin. -/
theorem checked : ∃ o b, OfferCall.before call (reading chain) chain.slot = .ok b ∧ b.read.seq = 6 ∧
    OfferCall.after call (reading chain) (reading answered) b () = .ok o ∧
    o.map Prod.fst = [key 11, key 12, key 50, key 51] ∧
    cash (afterOf o) (key 50) < TradeText.initialMargins (afterOf o) (key 50) := by
  obtain ⟨o, some, is⟩ : ∃ o, written = some o ∧ good o = true := by
    cases e : written with
    | none =>
      have := checkedB
      rw [e] at this
      cases this
    | some o =>
      have := checkedB
      rw [e] at this
      exact ⟨o, rfl, this⟩
  obtain ⟨keys, less⟩ := Bool.and_eq_true_iff.mp is
  have is := And.intro (of_decide_eq_true keys) (of_decide_eq_true ((shortFast.2 ..).trans less))
  unfold written at some
  cases first : beforeFast.1 (reading chain) chain.slot with
  | error _ => rw [first] at some; cases some
  | ok b =>
    rw [first] at some
    dsimp only at some
    split at some
    · next number =>
      cases last : afterFast.1 (reading chain) (reading answered) b with
      | error _ =>
        rw [last] at some
        cases some
      | ok out =>
        rw [last] at some
        cases some
        exact ⟨o, b, (beforeFast.2 ..).trans first, number, (afterFast.2 ..).trans last, is⟩
    · cases some

/-- Of the chain after the call the calculation reads only the data of the matcher's account. -/
theorem after_same {x y y' : Inputs (Fin 7)} (same : (y.acct 5).data = (y'.acct 5).data)
    (b : OfferCall.Asked Impl.TradeRecords.Read Impl.TradeRecords.St) :
    OfferCall.after call x y b () = OfferCall.after call x y' b () := by
  have step : OfferCall.stepOne call x y () = OfferCall.stepOne call x y' () := by
    funext d p
    unfold OfferCall.OfferCall.stepOne
    rw [show (y.acct call.asks.answers).data = (y'.acct call.asks.answers).data from same]
  unfold OfferCall.OfferCall.after
  rw [step]

theorem reads_ctx (c : Chain) : (reading c).acct 5 = c.acctOrEmpty (key 41) := rfl

theorem ctx_answered : (answered.acctOrEmpty (key 41)).data = ⟨⟨quotes⟩⟩ := rfl

theorem ctx_writable : (reading chain).writable 5 = true ∧ ((reading chain).acct 5).executable = false := by
  decide +kernel

theorem head_ok : byteArrayReadU64 ⟨⟨quotes⟩⟩ 0 = MAGIC_MRET.toUInt64 ∧ byteArrayReadU64 ⟨⟨quotes⟩⟩ 8 = 7 := by
  decide +kernel

/-- What the program does with the answer, whatever chain the matcher left. -/
theorem goes_on {bytes : List UInt8} {c₂ : Chain}
    (after : AfterCall (calleeModel (key 40) answer) (key 40) bytes passed chain c₂)
    {b : OfferCall.Asked Impl.TradeRecords.Read Impl.TradeRecords.St} (number : b.read.seq = 6) :
    (∀ p ∈ call.asks.answerSpecs, p.2.Sat (reading c₂) p.1) ∧ (call.asks.answer b.read).eval (reading c₂) = .ok () ∧
      OfferCall.after call (reading chain) (reading c₂) b () =
        OfferCall.after call (reading chain) (reading answered) b () := by
  obtain ⟨lamports, -, holds⟩ := left after
  have holds' : ((reading c₂).acct 5).data = ⟨⟨quotes⟩⟩ := holds
  refine ⟨fun p listed => ?_, ?_, after_same (holds'.trans ctx_answered.symm) b⟩
  · obtain rfl := List.mem_singleton.mp listed
    refine ⟨fun _ => ctx_writable.1, fun no => (nomatch no), trivial, fun _ => ?_, fun _ _ no => (nomatch no),
      fun _ _ no => (nomatch no), fun no => (nomatch no), fun _ no => (nomatch no)⟩
    rw [holds']
    decide +kernel
  · refine query_bind.mpr ⟨(), ?_, query_bind.mpr ⟨_, congrArg Except.ok (holds' ▸ head_ok.1), ?_⟩⟩
    · refine (requireLamports_eval_ok_iff ..).mpr ?_
      change (c₂.acctOrEmpty (key 41)).lamports ≠ 0
      rw [lamports]
      decide
    · refine query_bind.mpr ⟨(), rfl, ?_⟩
      refine query_bind.mpr ⟨_, congrArg Except.ok (holds' ▸ head_ok.2), ?_⟩
      rw [number]
      rfl

theorem ok : trade.ok := by
  obtain ⟨o, b, before, number, last, -⟩ := checked
  refine Percolator.Core.Proofs.TradeWithMatcherRuns.attempt_ok trade (by decide) (by decide +kernel) before
    (by decide) ?_ (accepts _) fun c₂ after => ?_
  · intro a listed writes
    simp only [call, Impl.TradeWithMatcher.asks, List.mem_cons, List.not_mem_nil, or_false] at listed
    rcases listed with rfl | rfl | rfl
    · exact ctx_writable
    · cases writes
    · cases writes
  · obtain ⟨sat, answers, same⟩ := goes_on after number
    exact ⟨sat, answers, o, same.trans last⟩

end Percolator.Core.Audit.TradeOp23.Example
