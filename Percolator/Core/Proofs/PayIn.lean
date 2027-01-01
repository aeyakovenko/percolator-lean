import Percolator.Core.Proofs.NewMoney
import Percolator.Core.Proofs.DexSol
import Percolator.Core.Proofs.SaneStep
import LeanSVM.Verify.HandlerMeets
import LeanSVM.Verify.DslArith
import LeanSVM.Verify.QueryUpdate
import LeanSVM.Verify.TransactionHandlerWorks
import LeanSVM.Verify.TransactionHandlerTransfer
import LeanSVM.Verify.ExactAccounts
import Percolator.Core.Proofs.Committed
import Percolator.Core.Proofs.Booked
import Percolator.Core.Proofs.Words
import Percolator.Core.Proofs.CleanWord
import Percolator.Core.Audit.PayIn
import Percolator.Core.Proofs.NewMoney
import Percolator.Core.Proofs.Settle
import Percolator.Core.Proofs.Records
import Percolator.Core.Proofs.Program

/-!
# Percolator.Core.Proofs.PayIn

Proofs of `Percolator.Core.Audit.PayIn`: Ops 6, 8 and 24.
-/
set_option autoImplicit false

namespace Percolator.Core.Audit.PayIn
open Percolator.Core.Proofs (MoneyBooked)
open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.CheckedDispatch
open LeanSVM.Verify.VerifiedHandler LeanSVM.Verify.DslMultiWrite LeanSVM.Verify.DslArith
open LeanSVM.Verify.VerifiedCpiHandler LeanSVM.Verify.ConstructiveChainAuto LeanSVM.Verify.HandlerContract
open Percolator Percolator.Core Percolator.Core.Audit Percolator.Core.Impl.Deposit
open Percolator.Core.Audit.Positions
open Percolator.Core.Audit.Payment

/-- What the handler of a goal reads besides the sum that grows. -/
abbrev Goal.More : Goal → Type
  | .crossMarginBuffer => Impl.NewMoney × UInt64
  | .portfolio => Unit
  | .bankruptcyBuffer => Unit

/-- The handler of a goal, at a clock. Only Op 8 reads the hour. -/
def Goal.handler : (kind : Goal) → Handler.ClockNow → Handler 1 (Fin Deposit.count) 9 (Seen kind.More) UInt64
  | .portfolio, clock => Impl.Deposit.collateral clock.slot
  | .crossMarginBuffer, clock => Impl.Deposit.crossMarginBuffer clock
  | .bankruptcyBuffer, clock => Impl.Deposit.bankruptcyBuffer clock.slot

/-- The handler of a goal, as a function of the slot, at one unix time. -/
abbrev Goal.at_ (kind : Goal) (time : UInt64) : UInt64 → Handler 1 (Fin Deposit.count) 9 (Seen kind.More) UInt64 :=
  fun slot => kind.handler ⟨slot, time⟩

/-- The entry of a goal behind the account count. -/
def Goal.run : Goal → Ptr → SolanaM Unit
  | .portfolio => Handler.entry Impl.Deposit.collateral LeanSVM.getClockSlot PErr.aliasedAccounts
  | .crossMarginBuffer =>
      Handler.entryTimed Impl.Deposit.crossMarginBuffer Handler.getClockNow PErr.aliasedAccounts
  | .bankruptcyBuffer => Handler.entry Impl.Deposit.bankruptcyBuffer LeanSVM.getClockSlot PErr.aliasedAccounts

private theorem collateralEntry_eq : collateralEntry =
    exactly Deposit.count (Goal.run .portfolio) Err.invalidArgument :=
  funext fun input => congrFun (congrArg (fun entry => exactly 7 entry Err.invalidArgument)
    (funext fun _ => DslEvent.verifiedBody_eq ..)) input

private theorem crossMarginBufferEntry_eq : crossMarginBufferEntry =
    exactly Deposit.count (Goal.run .crossMarginBuffer) Err.invalidArgument :=
  funext fun input => congrFun (congrArg (fun entry => exactly 7 entry Err.invalidArgument)
    (funext fun _ => DslEvent.verifiedBody_eq ..)) input

private theorem bankruptcyBufferEntry_eq : bankruptcyBufferEntry =
    exactly Deposit.count (Goal.run .bankruptcyBuffer) Err.invalidArgument :=
  funext fun input => congrFun (congrArg (fun entry => exactly 7 entry Err.invalidArgument)
    (funext fun _ => DslEvent.verifiedBody_eq ..)) input

/-- A call of this operation runs its handler. -/
theorem Goal.routed (kind : Goal) : Attempt.Routes Percolator.Core.program kind.op (
    exactly Deposit.count kind.run Err.invalidArgument) := by
  cases kind
  · exact collateralEntry_eq ▸ Percolator.Core.routes (by simp [Percolator.Core.rows, Goal.op])
  · exact crossMarginBufferEntry_eq ▸ Percolator.Core.routes (by simp [Percolator.Core.rows, Goal.op])
  · exact bankruptcyBufferEntry_eq ▸ Percolator.Core.routes (by simp [Percolator.Core.rows, Goal.op])

/-- A run on the state of a transaction is one of `entry`, at the unix time of the state. -/
theorem Goal.untimed (kind : Goal) {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray}
    {pid : Pubkey} (bounds : AgaveTxBounds c ms sg ix) {st post : SvmState} {time : UInt64}
    (same : st.mem = (serializeTx c ms sg ix pid).mem) (stack : st.stackSp = STACK_MEM_HI)
    (at_ : st.unixTimestamp = time) (run : kind.run ACC_MEM_LO st = .ok () post) :
    Handler.entry (kind.at_ time) LeanSVM.getClockSlot PErr.aliasedAccounts ACC_MEM_LO st = .ok () post := by
  cases kind
  · exact run
  · exact Handler.untimed_run Impl.Deposit.crossMarginBuffer bounds same stack at_ run
      (show 7 < 2 ^ 64 by decide)
  · exact run

/-- A successful call ran `entry` of the handler at the chain's time. -/
theorem Goal.ran (kind : Goal) (d : Call kind) (ok : d.ok) : d.metas.length = 7 ∧
    RanCalling (Handler.entry (kind.at_ d.c.unixTimestamp) getClockSlot PErr.aliasedAccounts) d.c d.metas d.sg d.ix
      d.pid d.committed d.calls := by
  obtain ⟨count, st, post, same, stack, now, time, none_, caller, privileges, lens, rent, policy, unlinked, run,
    done, recorded⟩ := RanCalling.exactly d.fits (d.ran_routed kind.routed ok) (show 7 < 2 ^ 64 by decide)
  exact ⟨count, st, post, same, stack, now, time, none_, caller, privileges, lens, rent, policy, unlinked,
    kind.untimed d.fits same stack time run, done, recorded⟩

/-! ### What differs between the three goals -/

/-- The length of the goal's account. -/
def Goal.size : Goal → UInt64
  | .portfolio => Rec.Portfolio.accountSize
  | _ => Rec.Market.size

def Goal.marker : Goal → UInt32
  | .portfolio => Rec.Portfolio.marker
  | _ => Rec.Market.marker

/-- The dex that the record names. -/
def Goal.dexOf (kind : Goal) (data : ByteArray) : Pubkey :=
  match kind with
  | .portfolio => (Rec.Portfolio.readBytes data).dex
  | _ => (Rec.Market.readBytes data).dex

/-- A market that is not resolved; a portfolio is always open. -/
def Goal.IsOpen (kind : Goal) (data : ByteArray) : Prop :=
  match kind with
  | .portfolio => True
  | _ => (Rec.Market.readBytes data).status = STATUS_ACTIVE ∨ (Rec.Market.readBytes data).status = STATUS_WINDDOWN

theorem takes_iff (kind : Goal) (a : ChainAcct) (pid dex : Pubkey) :
    kind.Takes a pid dex ↔ IsRecord a pid kind.size kind.marker ∧ kind.dexOf a.data = dex ∧ kind.IsOpen a.data := by
  cases kind
  · exact ⟨fun ⟨r, d⟩ => ⟨r, d, trivial⟩, fun ⟨r, d, _⟩ => ⟨r, d⟩⟩
  all_goals exact Iff.rfl

/-- The one word that a payment writes into the goal. -/
def written : (kind : Goal) → kind.More → UInt64 → UInt64 → LeanSVM.Writes
  | .portfolio, _, _, v => Rec.Portfolio.Put.writes (.capital v) (.put 0 Rec.Portfolio.cleanWord .nil)
  | .crossMarginBuffer, n, amount, v =>
      let m := (n.1.rolled n.2).add amount
      Rec.Market.set [.crossMarginBuffer v, .newMoney m.money, .newNow m.now, .newWindow m.window]
  | .bankruptcyBuffer, _, _, v => Rec.Market.set [.bankruptcyBuffer v]

/-- What the handler reads besides the sum, in a market with this data. -/
def more : (kind : Goal) → ByteArray → UInt64 → kind.More
  | .portfolio, _, _ => ()
  | .crossMarginBuffer, data, hour => (Proofs.NewMoney.of (Rec.Market.readBytes data), hour)
  | .bankruptcyBuffer, _, _ => ()

theorem safe (kind : Goal) (now : Handler.ClockNow) : (kind.handler now).toUpdateN.Safe := by
  cases kind
  · refine (Goal.handler .portfolio now).toVerifiedHandlerN.safe
      (tSpecs := fun _ => Rec.Portfolio.accountOf Rec.Portfolio.accountSize { writable := true })
      (fun i j ne => absurd (Subsingleton.elim (α := Fin 1) i j) ne) (fun _ => .tail _ (.tail _ (.head _)))
      (fun _ => rfl) (fun _ => rfl) (fun _ _ _ _ _ _ _ _ _ _ => ?_)
    intro f hf
    change f ∈ [(Rec.Portfolio.capitalOff, _), (0, Rec.Portfolio.cleanWord)] at hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl
    · change (104 : UInt64).toNat + 8 ≤ Rec.Portfolio.accountSize.toNat
      decide
    · change (0 : UInt64).toNat + 8 ≤ Rec.Portfolio.accountSize.toNat
      decide
  all_goals
    refine (Goal.handler _ now).toVerifiedHandlerN.safe
      (tSpecs := fun _ => Rec.Market.account { writable := true })
      (fun i j ne => absurd (Subsingleton.elim (α := Fin 1) i j) ne) (fun _ => .tail _ (.tail _ (.head _)))
      (fun _ => rfl) (fun _ => rfl) (fun _ _ _ _ _ _ _ _ _ _ => ?_)
    exact Rec.Market.set_fits _ _ (by decide)

theorem bounded (kind : Goal) (now : Handler.ClockNow) : (kind.handler now).toUpdateN.Bounded := by
  cases kind
  all_goals
    refine (Goal.handler _ now).toVerifiedHandlerN.bounded (fun p hp => ?_) (fun x _ sat _ => ?_)
    · simp only [Goal.handler, collateral, crossMarginBuffer, bankruptcyBuffer, pay, newMoneyNow, List.mem_cons, List.not_mem_nil,
        or_false] at hp
      rcases hp with rfl | rfl | rfl
      · exact ⟨trivial, trivial⟩
      · exact ⟨trivial, show 0 + 4 ≤ 80 by decide⟩
      · first
          | exact ⟨trivial, show 0 + 4 ≤ Rec.Portfolio.accountSize.toNat by decide⟩
          | exact ⟨trivial, show 0 + 4 ≤ Rec.Market.size.toNat by decide⟩
    · have dexSize : UInt64.ofNat (x.acct Deposit.dex).data.size = 80 :=
        (sat _ (.tail _ (.head _))).exactSize 80 rfl
      have goalSize := (sat _ (.tail _ (.tail _ (.head _)))).exactSize _ rfl
      simp only [Goal.handler, collateral, crossMarginBuffer, bankruptcyBuffer, pay, notResolved, newMoneyNow]
      repeat' first
        | exact trivial
        | apply And.intro
        | intro _ _
      all_goals
        first
          | (show (_ : Nat) ≤ (UInt64.ofNat (x.acct Deposit.goal).data.size).toNat
             rw [goalSize]
             decide)
          | (show (_ : Nat) ≤ (UInt64.ofNat (x.acct Deposit.dex).data.size).toNat
             rw [dexSize]
             decide)

/-! ### What the handler reads and computes -/

/-- What a successful read returns. -/
def seen (kind : Goal) (hour : UInt64) (x : Inputs (Fin Deposit.count)) : Seen kind.More :=
  ⟨byteArrayReadU64 x.ix 1, kind.holds (x.acct Deposit.goal).data,
    (Rec.Dex.readBytes (x.acct Deposit.dex).data).decimals, more kind (x.acct Deposit.goal).data hour⟩

/-- What Op 8 asks of the amount, as the program counts it. -/
def Goal.Room (kind : Goal) (data : ByteArray) (amount : UInt64) : Prop :=
  match kind with
  | .crossMarginBuffer =>
      amount ≤ Impl.Settle.excess (Impl.Settle.excess Impl.Settle.most (Rec.Market.readBytes data).crossMarginLent)
        (Rec.Market.readBytes data).crossMarginBuffer
  | .portfolio => True
  | .bankruptcyBuffer => True

theorem room_iff (data : ByteArray) {amount : UInt64} (some_ : 0 < amount) :
    Goal.Room .crossMarginBuffer data amount ↔
      (Rec.Market.readBytes data).crossMarginBuffer.toNat + (Rec.Market.readBytes data).crossMarginLent.toNat +
        amount.toNat ≤ most := by
  have := UInt64.lt_iff_toNat_lt.mp some_
  have top : Impl.Settle.most.toNat = most := rfl
  unfold Goal.Room
  rw [UInt64.le_iff_toNat_le, Percolator.Core.Proofs.Settle.excess_toNat,
    Percolator.Core.Proofs.Settle.excess_toNat, top]
  change 0 < amount.toNat at this
  omega

/-- What the program checks about the accounts, apart from the specs. -/
structure Linked (kind : Goal) (x : Inputs (Fin Deposit.count)) : Prop where
  dexIs : kind.dexOf (x.acct Deposit.goal).data = x.key Deposit.dex
  isOpen : kind.IsOpen (x.acct Deposit.goal).data
  mintIs : (Rec.Dex.readBytes (x.acct Deposit.dex).data).quoteMint = x.key Deposit.mint
  vaultIs : (Rec.Dex.readBytes (x.acct Deposit.dex).data).vaultPda = x.key Deposit.vault
  sourceLives : (x.acct Deposit.source).lamports ≠ 0
  vaultLives : (x.acct Deposit.vault).lamports ≠ 0
  amount : 0 < byteArrayReadU64 x.ix 1
  room : kind.Room (x.acct Deposit.goal).data (byteArrayReadU64 x.ix 1)

private theorem exists_unit {p : Unit → Prop} : (∃ a, p a) ↔ p () := ⟨fun ⟨(), h⟩ => h, fun h => ⟨(), h⟩⟩

theorem read_iff (kind : Goal) (now : Handler.ClockNow) (x : Inputs (Fin Deposit.count)) (v : Seen kind.More) :
    (kind.handler now).read.eval x = .ok v ↔ v = seen kind (now.unixTime / 3600) x ∧ Linked kind x := by
  have collect : (kind.handler now).read.eval x = .ok v ↔
      kind.dexOf (x.acct Deposit.goal).data = x.key Deposit.dex ∧ kind.IsOpen (x.acct Deposit.goal).data ∧
      (Rec.Dex.readBytes (x.acct Deposit.dex).data).quoteMint = x.key Deposit.mint ∧
      (Rec.Dex.readBytes (x.acct Deposit.dex).data).vaultPda = x.key Deposit.vault ∧
      (x.acct Deposit.source).lamports ≠ 0 ∧ (x.acct Deposit.vault).lamports ≠ 0 ∧
      0 < byteArrayReadU64 x.ix 1 ∧ kind.Room (x.acct Deposit.goal).data (byteArrayReadU64 x.ix 1) ∧
      seen kind (now.unixTime / 3600) x = v := by
    cases kind
    all_goals
      simp only [Goal.handler, collateral, crossMarginBuffer, bankruptcyBuffer, pay, notResolved, newMoneyNow, Query.query_bind,
          Query.query_pure,
        Query.check_ok, Query.same, Query.byte, Query.word, Query.arg, Query.lamports, Query.requireLamports,
        Query.key_account, Query.key_field, Rec.Market.q.dex, Rec.Market.q.status, Rec.Market.q.crossMarginBuffer,
        Rec.Market.q.bankruptcyBuffer, Rec.Portfolio.q.dex, Rec.Portfolio.q.capital, Rec.Dex.q.quoteMint,
            Rec.Dex.q.vaultPda,
        Rec.Dex.q.decimals, Rec.Market.q.crossMarginLent, Goal.Room, and_assoc, Rec.Market.q.newMoney, Rec.Market.q.newNow, Rec.Market.q.newWindow, Except.ok.injEq,
        exists_eq_left', exists_and_left, exists_unit, decide_eq_true_eq, Bool.or_eq_true, beq_iff_eq, bne_iff_ne,
        seen, more, Proofs.NewMoney.of, Goal.dexOf, Goal.IsOpen, Goal.holds, true_and]
      exact Iff.rfl
  rw [collect]
  constructor
  · rintro ⟨a, b, c, d, e, f, g, r, h⟩
    exact ⟨h.symm, a, b, c, d, e, f, g, r⟩
  · rintro ⟨rfl, ⟨a, b, c, d, e, f, g, r⟩⟩
    exact ⟨a, b, c, d, e, f, g, r, rfl⟩

theorem compute_iff (kind : Goal) (now : Handler.ClockNow) (slot : UInt64) (v : Seen kind.More) (sum : UInt64) :
    ((kind.handler now).compute v slot).eval = .ok sum ↔
      v.held.toNat + v.amount.toNat < 2 ^ 64 ∧ sum = v.held + v.amount := by
  cases kind
  all_goals
    change (Scalar.add v.held v.amount).eval = .ok sum ↔ _
    by_cases fits : v.held.toNat + v.amount.toNat < 2 ^ 64
    all_goals simp [Query.Scalar.add, fits, eq_comm]

/-! ### One successful call -/

/-- What a successful call did. -/
structure Did (kind : Goal) (d : Call kind) (x : Inputs (Fin Deposit.count)) : Prop where
  count : d.metas.length = Deposit.count
  distinct : d.Distinct
  long : 9 ≤ d.ix.size
  same : ∀ i, d.key i = x.key i
  saw : Saw x d.c d.metas d.sg d.ix d.pid
  specs : ∀ p ∈ (kind.handler ⟨d.c.slot, d.c.unixTimestamp⟩).specs, p.2.Sat x p.1
  linked : Linked kind x
  fits : (seen kind (hourOf d.c) x).held.toNat + (seen kind (hourOf d.c) x).amount.toNat < 2 ^ 64
  classic : x.key Deposit.token = splTokenProgId
  called : ∃ made, d.calls = [made] ∧ made.Is splTokenProgId
    [(x.key Deposit.source, true, false), (x.key Deposit.mint, false, false), (x.key Deposit.vault, true, false),
      (x.key Deposit.payer, false, true)]
    (CallRecord.transferCheckedData (seen kind (hourOf d.c) x).amount (seen kind (hourOf d.c) x).decimals)
  paid : Transferred d.c d.committed (x.key Deposit.mint) (x.key Deposit.source) (x.key Deposit.vault)
    (x.key Deposit.payer) (seen kind (hourOf d.c) x).amount
  wrote : WroteBut d.c d.committed d.pid
    [(x.key Deposit.goal, (written kind (seen kind (hourOf d.c) x).more (seen kind (hourOf d.c) x).amount
      ((seen kind (hourOf d.c) x).held + (seen kind (hourOf d.c) x).amount)).words)]
    [x.key Deposit.source, x.key Deposit.vault]

theorem did {kind : Goal} (d : Call kind) (ok : d.ok) : Did kind d d.inputs := by
  have success := ok
  obtain ⟨post, run, accepted⟩ := success
  have mem : d.start.mem = (serializeTx d.c d.metas d.sg d.ix d.pid).mem := rfl
  obtain ⟨count, routedRun⟩ := exactly_ok d.fits mem
    ((d.at_start kind.routed).symm.trans run) (by decide)
  have inner := kind.untimed d.fits mem rfl (show d.start.unixTimestamp = d.c.unixTimestamp from rfl) routedRun
  have long := (Handler.ran_from (kind.at_ d.c.unixTimestamp) (safe kind _) (bounded kind _) d.fits mem rfl rfl rfl
    inner).choose_spec
  obtain ⟨_, _, _, _, _, long, -⟩ := long
  obtain ⟨n, v, new, saw, sat, read, computed, _, done⟩ := Handler.ran_transfer
    (kind.at_ d.c.unixTimestamp) (safe kind _) (bounded kind _) (spl := payment) (when_ := fun _ _ _ => true)
    (fun _ _ _ _ => by cases kind <;> rfl) d.fits (kind.ran d ok).2
    (show (Deposit.source : Fin Deposit.count) ≠ Deposit.vault by decide)
    (fun i => by
      have apart : (Deposit.goal : Fin Deposit.count) ≠ Deposit.source ∧
          (Deposit.goal : Fin Deposit.count) ≠ Deposit.vault := by decide
      cases kind <;> exact apart)
  obtain ⟨rfl, linked⟩ := (read_iff kind _ _ _).mp read
  obtain ⟨fits, rfl⟩ := (compute_iff kind _ _ _ _).mp computed
  obtain ⟨allowed, ⟨made, one, is⟩, token⟩ := done
  have classic : TokenProgramAllowed (d.inputs.key Deposit.token) := beq_iff_eq.mp allowed
  obtain ⟨-, paid, wrote⟩ := token classic
  have distinct : d.Distinct := by
    have parsed := (HandlerContract.StrictInput.Prefix.of_ok PErr.aliasedAccounts d.fits mem
      (show 7 < 2 ^ 64 by decide) (by unfold Handler.entry at inner; exact inner)).choose_spec.unique
    rwa [List.take_of_length_le (Nat.le_of_eq count)] at parsed
  refine ⟨count, distinct, long, fun i => d.key_eq saw i, saw, sat, linked, fits, classic,
    ⟨made, one, classic ▸ is⟩, paid, ?_⟩
  cases kind
  all_goals exact wrote

/-! ### What a successful call leaves -/

private theorem readOnly {kind : Goal} (d : Call kind) (ok : d.ok) {k : Pubkey}
    (no : metaIsWritable d.metas k ≠ true) : d.committed.acctOrEmpty k = d.c.acctOrEmpty k := by
  obtain ⟨post, run, accepted⟩ := ok
  have committed : d.committed = commitIx d.c d.metas d.sg post := by
    unfold Attempt.committed
    rw [Attempt.result_of_run _ run accepted]
  unfold Chain.acctOrEmpty
  rw [committed, Proofs.Committed.readOnly no]

private theorem paidWritable {kind : Goal} {d : Call kind} (ok : d.ok) (p : Did kind d d.inputs) :
    metaIsWritable d.metas (d.inputs.key Deposit.source) = true ∧
      metaIsWritable d.metas (d.inputs.key Deposit.vault) = true := by
  have positive := UInt64.lt_iff_toNat_lt.mp p.linked.amount
  change 0 < d.amount.toNat at positive
  have left := p.paid.left
  have arrived := p.paid.arrived
  change _ + d.amount.toNat = _ at left
  change _ = _ + d.amount.toNat at arrived
  constructor
  · refine Decidable.byContradiction fun no => ?_
    rw [readOnly d ok no] at left
    omega
  · refine Decidable.byContradiction fun no => ?_
    rw [readOnly d ok no] at arrived
    omega

/-- The goal's account and the dex's pass their checks, and the payer signs. -/
private theorem records {kind : Goal} {d : Call kind} (p : Did kind d d.inputs) :
    (d.goal.writable ∧ IsRecord d.goal.old d.pid kind.size kind.marker) ∧
      IsRecord d.dex.old d.pid Rec.Dex.size Rec.Dex.marker ∧ d.payer.signed := by
  have specs := p.specs
  have all : d.payer.signed ∧ IsRecord d.dex.old d.pid Rec.Dex.size Rec.Dex.marker ∧
      d.goal.writable ∧ IsRecord d.goal.old d.pid kind.size kind.marker := by
    cases kind
    all_goals
      spec_facts [Goal.handler, collateral, crossMarginBuffer, bankruptcyBuffer, pay, Rec.Market.account,
          Rec.Market.accountOf,
        Rec.Portfolio.accountOf, Rec.Dex.account, Rec.Dex.accountOf] at specs
      exact specs
  exact ⟨all.2.2, all.2.1, all.1⟩

theorem exactCount : Call.ExactlyThisManyAccounts := fun kind =>
  Attempt.exactlyOf (tooMany := Err.invalidArgument) (fun d ok => d.ran_routed kind.routed ok)
    (by decide)

theorem allowedOfOk (kind : Goal) (d : Call kind) (ok : d.ok) : d.Allowed := by
  have p := did d ok
  obtain ⟨⟨writable, record⟩, dex, signed⟩ := records p
  obtain ⟨source, vault⟩ := paidWritable ok p
  rw [← p.same] at source vault
  have dexIs := p.linked.dexIs
  have vaultIs := p.linked.vaultIs
  have mintIs := p.linked.mintIs
  have token := p.classic
  rw [← p.same] at dexIs vaultIs mintIs token
  refine ⟨p.count, p.distinct, p.long, writable, source, vault, dex, ?_, signed, vaultIs.symm, mintIs.symm, token,
    p.linked.sourceLives, p.linked.vaultLives, p.linked.amount, p.fits, fun isPot => by
      subst isPot
      exact (room_iff _ p.linked.amount).mp p.linked.room⟩
  exact (takes_iff ..).mpr ⟨record, dexIs, p.linked.isOpen⟩

theorem onlyIf : OnlyIf := ⟨allowedOfOk, exactCount⟩

/-- The token accounts are no record. -/
private theorem tokenSizes {kind : Goal} {d : Call kind} (p : Did kind d d.inputs) :
    (d.c.acctOrEmpty (d.key Deposit.source)).data.size = 165 ∧
      (d.c.acctOrEmpty (d.key Deposit.vault)).data.size = 165 := by
  have s := p.paid.source.2.1
  have v := p.paid.destination.2.1
  rw [← p.same] at s v
  exact ⟨s, v⟩

private theorem goalFree {kind : Goal} {d : Call kind} (p : Did kind d d.inputs) :
    d.key Deposit.goal ∉ [d.inputs.key Deposit.source, d.inputs.key Deposit.vault] := by
  have size : (d.c.acctOrEmpty (d.key Deposit.goal)).data.size = kind.size.toNat := (records p).1.2.2.2.1
  have other : kind.size.toNat ≠ 165 := by cases kind <;> decide
  obtain ⟨s, v⟩ := tokenSizes p
  rw [← p.same, ← p.same]
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
  exact ⟨fun e => by rw [e, s] at size; exact other size.symm, fun e => by rw [e, v] at size; exact other size.symm⟩

private theorem put_eq (d : ByteArray) (ws : Contract.Words) :
    Proofs.Words.put d ws = DslLifecycle.applyWordsBytes d ws := by
  induction ws generalizing d with
  | nil => rfl
  | cons w ws ih => exact ih _

/-- The goal's account after the call: the same data but for the one word. -/
private theorem goalAfter {kind : Goal} {d : Call kind} (ok : d.ok) :
    d.goal.new.data = Proofs.Words.put d.goal.old.data
      (written kind (more kind d.goal.old.data (hourOf d.c)) d.amount
        (kind.holds d.goal.old.data + d.amount)).words ∧ d.goal.OnlyDataChanges := by
  have p := did d ok
  have record := (records p).1.2
  have listed := p.wrote
  rw [← p.same] at listed
  have free := goalFree p
  have there : (d.c.acctOrEmpty (d.key Deposit.goal)).lamports ≠ 0 := record.1
  have new := d.newData ok listed (i := Deposit.goal) (List.mem_singleton_self _) free there Rec.Market.readBytes
  have data := d.onlyData ok listed (i := Deposit.goal) (List.mem_singleton_self _) free there Rec.Market.readBytes
  refine ⟨?_, data⟩
  have new : d.goal.new = _ := new
  rw [new]
  exact Proofs.Words.afterWrites_eq _ _

/-- The program adds up the new money as the page says. -/
private theorem plus_eq (a b : UInt64) : Impl.Settle.plus a b = UInt64.ofNat (min (a.toNat + b.toNat) most) := by
  unfold Impl.Settle.plus Impl.Settle.least Impl.Settle.most most
  have ha := a.toNat_lt
  have hb := b.toNat_lt
  have top : (0xFFFFFFFFFFFFFFFF : UInt64).toNat = 2 ^ 64 - 1 := rfl
  have room : (0xFFFFFFFFFFFFFFFF - a : UInt64).toNat = 2 ^ 64 - 1 - a.toNat := by
    rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by rw [top]; omega)), top]
  refine UInt64.toNat_inj.mp ?_
  rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
  split <;> rename_i h <;> rw [UInt64.le_iff_toNat_le, room] at h <;>
    rw [UInt64.toNat_add, Nat.mod_eq_of_lt (by omega)] <;> omega

private theorem got (kind : Goal) (data : ByteArray) (amount hour : UInt64) (size : kind.size.toNat ≤ data.size)
    (marker : byteArrayReadU32 data 0 = kind.marker) :
    let new := Proofs.Words.put data (written kind (more kind data hour) amount (kind.holds data + amount)).words
    kind.Got data new amount hour ∧ byteArrayReadU32 new 0 = kind.marker ∧ kind.dexOf new = kind.dexOf data ∧
      (kind.IsOpen data → kind.IsOpen new) := by
  cases kind
  · have fit : 136 ≤ data.size := Nat.le_trans (by decide) size
    have clean := Percolator.Core.Proofs.CleanWord.clean fit ((Rec.Portfolio.readBytes data).capital + amount)
    rw [show Proofs.Words.put data (written .portfolio () amount (Goal.holds .portfolio data + amount)).words =
      Proofs.Words.put data [(104, (Rec.Portfolio.readBytes data).capital + amount), (0, Rec.Portfolio.cleanWord)] from
      rfl]
    exact ⟨clean.1, clean.2, congrArg (·.dex) clean.1, fun _ => trivial⟩
  · have fit : Rec.Market.size.toNat ≤ data.size := size
    have now : Rec.Market.readBytes (Proofs.Words.put data
        (written .crossMarginBuffer (more .crossMarginBuffer data hour) amount
          (Goal.holds .crossMarginBuffer data + amount)).words) =
        intoBuffer (rolled (Rec.Market.readBytes data) hour) amount := by
      refine (congrArg Rec.Market.readBytes (put_eq ..)).trans
        ((Rec.Market.readBytes_set data _ fit).trans ?_)
      rw [Proofs.NewMoney.rolled_eq]
      simp only [intoBuffer, Proofs.NewMoney.put, Impl.NewMoney.add, plus_eq]
      rfl
    refine ⟨now, put_eq .. ▸ Rec.Market.set_marker data _ fit marker, ?_, fun isOpen => ?_⟩
    · refine (congrArg (·.dex) now).trans ?_
      rw [Proofs.NewMoney.rolled_eq]
      rfl
    unfold Goal.IsOpen at isOpen ⊢
    rw [now, Proofs.NewMoney.rolled_eq]
    exact isOpen
  · have fit : Rec.Market.size.toNat ≤ data.size := size
    have now : Rec.Market.readBytes (Proofs.Words.put data
        (written .bankruptcyBuffer () amount (Goal.holds .bankruptcyBuffer data + amount)).words) =
        { Rec.Market.readBytes data with bankruptcyBuffer :=
            (Rec.Market.readBytes data).bankruptcyBuffer + amount } :=
      (congrArg Rec.Market.readBytes (put_eq ..)).trans (Rec.Market.readBytes_set data _ fit)
    refine ⟨now, put_eq .. ▸ Rec.Market.set_marker data _ fit marker, congrArg (·.dex) now, fun isOpen => ?_⟩
    unfold Goal.IsOpen at isOpen ⊢
    rw [now]
    exact isOpen

/-- Writing the free money of a portfolio moves no position. -/
private theorem legs_same (data : ByteArray) (amount v : UInt64) :
    positionIn (Proofs.Words.put data (written .portfolio () amount v).words) = positionIn data := by
  funext j
  have clear : Proofs.Words.Clear (written .portfolio () amount v).words (136 + j * 104) 104 := fun w hw => by
    change w ∈ [(Rec.Portfolio.capitalOff, v), (0, Rec.Portfolio.cleanWord)] at hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    · exact .inr (by change 104 + 8 ≤ _; omega)
    · exact .inr (by change 0 + 8 ≤ _; omega)
  rw [Proofs.Words.positionIn_eq, Proofs.Words.positionIn_eq]
  exact Proofs.Words.leg_other clear data

theorem goalGetsIt : GoalGetsIt := by
  intro kind d ok
  have p := did d ok
  have record := (records p).1.2
  obtain ⟨new, data⟩ := goalAfter ok
  have size : kind.size.toNat ≤ d.goal.old.data.size := Nat.le_of_eq record.2.2.1.symm
  obtain ⟨sum, marker, dex, isOpen⟩ := got kind d.goal.old.data d.amount (hourOf d.c) size record.2.2.2
  rw [← new] at sum marker dex isOpen
  have owner : d.goal.new.owner = d.goal.old.owner := congrArg (·.owner) data.2.1
  have lamports : d.goal.new.lamports = d.goal.old.lamports := congrArg (·.lamports) data.2.1
  have allowed := (allowedOfOk kind d ok)
  obtain ⟨_, _, _, _, _, _, _, takes, -⟩ := allowed
  obtain ⟨-, dexIs, was⟩ := (takes_iff ..).mp takes
  refine ⟨sum, data, (takes_iff ..).mpr ⟨⟨lamports ▸ record.1, owner.trans record.2.1, data.2.2.trans record.2.2.1,
    marker⟩, dex.trans dexIs, isOpen was⟩, fun here j _ => ?_⟩
  subst here
  rw [new, legs_same]

theorem nothingElseChanges : NothingElseChanges := by
  intro kind d ok
  have p := did d ok
  obtain ⟨made, one, is⟩ := p.called
  rw [← p.same, ← p.same, ← p.same, ← p.same] at is
  refine ⟨d.onlyChanges p.wrote (fun q hq => ?_) (fun k hk => ?_), made, one, is⟩
  · rw [List.mem_singleton.mp hq, ← p.same]
    exact .head _
  · rw [← p.same, ← p.same] at hk
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hk ⊢
    rcases hk with h | h
    · exact .inr (.inl h)
    · exact .inr (.inr h)

theorem tokensArrive : TokensArrive := by
  intro kind d ok
  have p := did d ok
  have paid := p.paid
  have mintIs := p.linked.mintIs
  rw [← p.same] at mintIs
  rw [← p.same, ← p.same, ← p.same, ← p.same, ← mintIs] at paid
  exact paid

/-! ### The money, and what stays true -/

private theorem unchanged {kind : Goal} {d : Call kind} (ok : d.ok) {k : Pubkey}
    (out : k ∉ [d.goal.key, d.source.key, d.vault.key]) : d.after.acctOrEmpty k = d.c.acctOrEmpty k :=
  d.after_of_onlyChanges ok (nothingElseChanges kind d ok).1 out

/-- The money stays complete, if the vault is still there after the transaction. The paying account may be gone. -/
theorem books (kind : Goal) (d : Call kind) (ok : d.ok)
    (stays : d.committed.acctOrEmpty d.vault.key = d.after.acctOrEmpty d.vault.key) :
    MoneyBooked d.pid d.dex.key d.vault.key [d.goal.key] d.c d.after ∧
    ∀ dex vault, dex ≠ d.dex.key → vault ≠ d.vault.key → Locked d.c d.pid d.sg vault →
      MoneyBooked d.pid dex vault [] d.c d.after := by
  have moved := tokensArrive kind d ok
  have vaultOld : (d.c.acctOrEmpty d.vault.key).data.size = 165 := moved.destination.2.1
  have vaultNow : (d.after.acctOrEmpty d.vault.key).data.size = 165 := by
    rw [← stays]
    exact moved.destinationBytes.2.1.trans vaultOld
  have sourceOld : (d.c.acctOrEmpty d.source.key).data.size = 165 := moved.source.2.1
  have sourceNow : (d.after.acctOrEmpty d.source.key).data.size ≠ Rec.Market.size.toNat ∧
      (d.after.acctOrEmpty d.source.key).data.size ≠ Rec.Portfolio.accountSize.toNat := by
    have token : (d.committed.acctOrEmpty d.source.key).data.size = 165 := moved.sourceBytes.2.1.trans sourceOld
    have sizes : (165 : Nat) ≠ Rec.Market.size.toNat ∧ (165 : Nat) ≠ Rec.Portfolio.accountSize.toNat ∧
        (0 : Nat) ≠ Rec.Market.size.toNat ∧ (0 : Nat) ≠ Rec.Portfolio.accountSize.toNat := by decide
    have either : (d.after.acctOrEmpty d.source.key).data.size = 165 ∨
        (d.after.acctOrEmpty d.source.key).data.size = 0 := by
      rw [d.after_eq ok]
      cases get : d.committed.accts d.source.key with
      | none =>
        have none_ : (removeEmptied d.c d.committed).acctOrEmpty d.source.key =
            d.committed.acctOrEmpty d.source.key := by
          simp [removeEmptied, Chain.acctOrEmpty, get]
        rw [none_]
        exact .inl token
      | some a =>
        by_cases gone : a.lamports = 0 ∧ ¬ SameAcct (d.committed.acctOrEmpty d.source.key)
            (d.c.acctOrEmpty d.source.key)
        · have empty : (removeEmptied d.c d.committed).accts d.source.key = none := by
            simp only [removeEmptied, get, ite_eq_left gone]
          exact .inr (by simp [Chain.acctOrEmpty, empty])
        · have kept : (removeEmptied d.c d.committed).accts d.source.key = some a := by
            simp only [removeEmptied, get, ite_eq_right gone]
          rw [show (removeEmptied d.c d.committed).acctOrEmpty d.source.key =
            d.committed.acctOrEmpty d.source.key by simp [Chain.acctOrEmpty, kept, get]]
          exact .inl token
    rcases either with size | size <;> rw [size]
    · exact ⟨sizes.1, sizes.2.1⟩
    · exact ⟨sizes.2.2.1, sizes.2.2.2⟩
  have allowed := allowedOfOk kind d ok
  obtain ⟨_, _, _, _, _, _, _, takes, signed, -, -, -, -, -, -, room, -⟩ := allowed
  obtain ⟨record, dexIs, isOpen⟩ := (takes_iff ..).mp takes
  obtain ⟨sum, -, taken, -⟩ := goalGetsIt kind d ok
  obtain ⟨now, -, -⟩ := (takes_iff ..).mp taken
  have others (dx k : Pubkey) (ne : k ≠ d.goal.key) : owedBy d.after d.pid dx k = owedBy d.c d.pid dx k := by
    have sized {c : Chain} (size : (c.acctOrEmpty k).data.size = 165) : owedBy c d.pid dx k = 0 :=
      Proofs.Booked.owedBy_size (by rw [size]; decide) (by rw [size]; decide)
    by_cases v : k = d.vault.key
    · subst v
      rw [sized vaultNow, sized vaultOld]
    by_cases t : k = d.source.key
    · subst t
      rw [sized sourceOld]
      exact Proofs.Booked.owedBy_size sourceNow.1 sourceNow.2
    exact Proofs.Booked.owedBy_same (unchanged ok (by simp [ne, v, t]))
  have goalNow : d.after.acctOrEmpty d.goal.key = d.goal.new := rfl
  have goalOld : d.c.acctOrEmpty d.goal.key = d.goal.old := rfl
  have mine : owedBy d.after d.pid d.dex.key d.goal.key =
      owedBy d.c d.pid d.dex.key d.goal.key + d.amount.toNat := by
    have added (a b : UInt64) (fits : a.toNat + b.toNat < 2 ^ 64) : (a + b).toNat = a.toNat + b.toNat := by
      rw [UInt64.toNat_add, Nat.mod_eq_of_lt fits]
    cases kind
    · have pfl (c : Chain) (a : ChainAcct) (is : c.acctOrEmpty d.goal.key = a)
          (r : IsRecord a d.pid Rec.Portfolio.accountSize Rec.Portfolio.marker)
          (dx : (Rec.Portfolio.readBytes a.data).dex = d.dex.key) :
          PortfolioOf c d.pid d.dex.key d.goal.key ∧
            portfolioAt c d.goal.key = Rec.Portfolio.readBytes a.data := by
        have view : portfolioAt c d.goal.key = Rec.Portfolio.readBytes a.data := by
          unfold portfolioAt
          rw [is]
        refine ⟨?_, view⟩
        unfold PortfolioOf
        rw [view, is]
        exact ⟨r.2.1, r.2.2.1, r.2.2.2, dx⟩
      have sameDex : (Rec.Portfolio.readBytes d.goal.new.data).dex = d.dex.key := by
        have := (takes_iff ..).mp taken
        exact this.2.1
      obtain ⟨isNew, viewNew⟩ := pfl d.after d.goal.new goalNow now sameDex
      obtain ⟨isOld, viewOld⟩ := pfl d.c d.goal.old goalOld record dexIs
      rw [Proofs.Booked.owedBy_portfolio isNew, Proofs.Booked.owedBy_portfolio isOld, ite_eq_left rfl,
        ite_eq_left rfl, viewNew, viewOld]
      change Rec.Portfolio.readBytes d.goal.new.data = _ at sum
      rw [sum]
      have more := added (Rec.Portfolio.readBytes d.goal.old.data).capital d.amount room
      dsimp only
      omega
    all_goals
      have mkt (c : Chain) (a : ChainAcct) (is : c.acctOrEmpty d.goal.key = a)
          (r : IsRecord a d.pid Rec.Market.size Rec.Market.marker)
          (dx : (Rec.Market.readBytes a.data).dex = d.dex.key) :
          MarketOf c d.pid d.dex.key d.goal.key ∧
            marketAt c d.goal.key = Rec.Market.readBytes a.data := by
        have view : marketAt c d.goal.key = Rec.Market.readBytes a.data := by
          unfold marketAt
          rw [is]
        refine ⟨?_, view⟩
        unfold MarketOf
        rw [view, is]
        exact ⟨r.2.1, r.2.2.1, r.2.2.2, dx⟩
      have sameDex : (Rec.Market.readBytes d.goal.new.data).dex = d.dex.key := by
        have := (takes_iff ..).mp taken
        exact this.2.1
      obtain ⟨isNew, viewNew⟩ := mkt d.after d.goal.new goalNow now sameDex
      obtain ⟨isOld, viewOld⟩ := mkt d.c d.goal.old goalOld record dexIs
      rw [Proofs.Booked.owedBy_market isNew, Proofs.Booked.owedBy_market isOld, ite_eq_left rfl,
        ite_eq_left rfl, viewNew, viewOld]
      change Rec.Market.readBytes d.goal.new.data = _ at sum
      rw [sum]
    · have more := added (Rec.Market.readBytes d.goal.old.data).crossMarginBuffer d.amount room
      try simp only [intoBuffer, Proofs.NewMoney.rolled_eq, Proofs.NewMoney.put]
      omega
    · have more := added (Rec.Market.readBytes d.goal.old.data).bankruptcyBuffer d.amount room
      dsimp only
      omega
  have vaultToken : tokens d.after d.vault.key = tokens d.c d.vault.key + d.amount.toNat := by
    have owner : (d.after.acctOrEmpty d.vault.key).owner = splTokenProgId := by
      rw [← stays]
      exact moved.destinationBytes.1.trans moved.destination.1
    rw [Proofs.Booked.tokens_eq (.inl owner), Proofs.Booked.tokens_eq (.inl moved.destination.1), ← stays]
    exact moved.arrived
  refine ⟨⟨?_, fun k out => others _ k (by simpa using out)⟩, fun dex vault otherDex otherVault locked => ?_⟩
  · simp only [owedByAll, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
    omega
  · have notSource : vault ≠ d.source.key := by
      rintro rfl
      rcases moved.allowed with own | ⟨delegate, -, -⟩
      · exact locked.2.2.2 (locked.2.1.symm.trans own ▸ signed)
      · exact absurd (locked.2.2.1.symm.trans delegate) (by decide)
    have notGoal : vault ≠ d.goal.key := by
      intro e
      have size : (d.c.acctOrEmpty d.goal.key).data.size = kind.size.toNat := record.2.2.1
      have owned : (d.c.acctOrEmpty d.goal.key).owner = d.pid := record.2.1
      exact locked.1 (e ▸ owned)
    have kept := unchanged ok (k := vault) (by simp [notGoal, notSource, otherVault])
    refine ⟨by simp only [owedByAll, List.map_nil, List.sum_nil, tokens, kept], fun k _ => ?_⟩
    by_cases here : k = d.goal.key
    · subst here
      have zero (c : Chain) (a : ChainAcct) (is : c.acctOrEmpty d.goal.key = a)
          (r : IsRecord a d.pid kind.size kind.marker) (dx : kind.dexOf a.data = d.dex.key) :
          owedBy c d.pid dex d.goal.key = 0 := by
        have notDex : ¬ d.dex.key = dex := fun e => otherDex e.symm
        cases kind
        all_goals
          have r' := r
          first
            | have view : portfolioAt c d.goal.key = Rec.Portfolio.readBytes a.data := by
                unfold portfolioAt
                rw [is]
              have isP : PortfolioOf c d.pid d.dex.key d.goal.key := by
                unfold PortfolioOf
                rw [view, is]
                exact ⟨r.2.1, r.2.2.1, r.2.2.2, dx⟩
              rw [Proofs.Booked.owedBy_portfolio isP, ite_eq_right notDex]
            | have view : marketAt c d.goal.key = Rec.Market.readBytes a.data := by
                unfold marketAt
                rw [is]
              have isM : MarketOf c d.pid d.dex.key d.goal.key := by
                unfold MarketOf
                rw [view, is]
                exact ⟨r.2.1, r.2.2.1, r.2.2.2, dx⟩
              rw [Proofs.Booked.owedBy_market isM, ite_eq_right notDex]
      obtain ⟨-, newDex, -⟩ := (takes_iff ..).mp taken
      rw [zero d.after d.goal.new goalNow now newDex, zero d.c d.goal.old goalOld record dexIs]
    · exact others dex k here

theorem theMoneyIsThere :
    ∀ (kind : Goal) (d : Call kind), d.ok →
    FundedTransfer d.source.old d.vault.old d.amount →
    MoneyBooked d.pid d.dex.key d.vault.key [d.goal.key] d.c d.after ∧
    ∀ dex vault, dex ≠ d.dex.key → vault ≠ d.vault.key → Locked d.c d.pid d.sg vault →
      MoneyBooked d.pid dex vault [] d.c d.after := by
  intro kind d ok funded
  have moved := tokensArrive kind d ok
  refine books kind d ok (d.after_acct ok (.inl ?_)).symm
  obtain ⟨-, has, -⟩ := funded
  by_cases native : (d.c.acctOrEmpty d.source.key).splIsNative = 0
  · rw [moved.unwrapped native]
    exact has
  · intro empty
    have arrived := (moved.wrapped native).2
    rw [empty] at arrived
    simp only [UInt64.toNat_zero] at arrived
    exact has (UInt64.toNat_inj.mp (by
      change (d.c.acctOrEmpty d.vault.key).lamports.toNat = 0
      omega))

theorem staysSane (kind : Goal) (d : Call kind) (dex : Pubkey) (ok : d.ok) (sane : Sane d.c d.pid dex) :
    Sane d.after d.pid dex := by
  obtain ⟨sums, legs, limits, live⟩ := sane
  obtain ⟨sum, data, taken, -⟩ := goalGetsIt kind d ok
  have p := did d ok
  have record := (records p).1.2
  obtain ⟨now, -, -⟩ := (takes_iff ..).mp taken
  have allowed := allowedOfOk kind d ok
  obtain ⟨_, _, _, _, _, _, _, takes, -⟩ := allowed
  have goalNow : d.after.acctOrEmpty d.goal.key = d.goal.new := rfl
  have goalOld : d.c.acctOrEmpty d.goal.key = d.goal.old := rfl
  have goalSize : (d.c.acctOrEmpty d.goal.key).data.size = kind.size.toNat := record.2.2.1
  have goalSizeNow : (d.after.acctOrEmpty d.goal.key).data.size = kind.size.toNat := now.2.2.1
  -- The token accounts are no market and no portfolio, before or after.
  have tokenSize : ∀ k ∈ [d.source.key, d.vault.key], (d.c.acctOrEmpty k).data.size = 165 ∧
      ((d.after.acctOrEmpty k).data.size = 165 ∨ (d.after.acctOrEmpty k).data.size = 0) := by
    have s := p.paid.source.2.1
    have v := p.paid.destination.2.1
    have s' := p.paid.sourceBytes.2.1.trans p.paid.source.2.1
    have v' := p.paid.destinationBytes.2.1.trans p.paid.destination.2.1
    rw [← p.same] at s v s' v'
    have either (k : Pubkey) (size : (d.committed.acctOrEmpty k).data.size = 165) :
        (d.after.acctOrEmpty k).data.size = 165 ∨ (d.after.acctOrEmpty k).data.size = 0 := by
      rw [d.after_eq ok]
      cases get : d.committed.accts k with
      | none => exact .inr (by simp [Chain.acctOrEmpty, removeEmptied, get])
      | some a =>
        have here : d.committed.acctOrEmpty k = a := by simp [Chain.acctOrEmpty, get]
        have : (removeEmptied d.c d.committed).accts k = none ∨
            (removeEmptied d.c d.committed).accts k = some a := by
          simp only [removeEmptied, get]
          split
          · exact .inl rfl
          · exact .inr rfl
        rcases this with gone | kept
        · exact .inr (by simp [Chain.acctOrEmpty, gone])
        · exact .inl (by simp only [Chain.acctOrEmpty, kept]; rw [← here]; exact size)
    intro k hk
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with rfl | rfl
    · exact ⟨s, either _ s'⟩
    · exact ⟨v, either _ v'⟩
  have noRecord (c : Chain) (k : Pubkey) (size : (c.acctOrEmpty k).data.size = 165 ∨
      (c.acctOrEmpty k).data.size = 0) : ¬ MarketOf c d.pid dex k ∧ ¬ PortfolioOf c d.pid dex k := by
    constructor
    · intro m
      rcases size with z | z <;> exact absurd (z.symm.trans m.2.1) (by decide)
    · intro m
      rcases size with z | z <;> exact absurd (z.symm.trans m.2.1) (by decide)
  have apart (k : Pubkey) (ne : k ≠ d.goal.key) (out : k ∉ [d.source.key, d.vault.key]) :
      d.after.acctOrEmpty k = d.c.acctOrEmpty k := by
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at out
    exact unchanged ok (by simp [ne, out.1, out.2])
  -- What the two kinds of record at the goal keep.
  have keeps : (MarketOf d.after d.pid dex d.goal.key ↔ MarketOf d.c d.pid dex d.goal.key) ∧
      (PortfolioOf d.after d.pid dex d.goal.key ↔ PortfolioOf d.c d.pid dex d.goal.key) ∧
      (MarketOf d.c d.pid dex d.goal.key → ∃ crossMarginBuffer bankruptcyBuffer newMoney newNow newWindow,
        marketAt d.after d.goal.key =
          { marketAt d.c d.goal.key with crossMarginBuffer := crossMarginBuffer, bankruptcyBuffer := bankruptcyBuffer,
                                         newMoney := newMoney, newNow := newNow, newWindow := newWindow }) ∧
      (PortfolioOf d.c d.pid dex d.goal.key → positions d.after d.goal.key = positions d.c d.goal.key ∧
        positionIn (d.after.acctOrEmpty d.goal.key).data = positionIn (d.c.acctOrEmpty d.goal.key).data ∧
        (SumsExact (d.c.acctOrEmpty d.goal.key).data →
          SumsExact (d.after.acctOrEmpty d.goal.key).data)) := by
    have owner : d.goal.new.owner = d.goal.old.owner := congrArg (·.owner) data.2.1
    have size : d.goal.new.data.size = d.goal.old.data.size := data.2.2
    have magic : byteArrayReadU32 d.goal.new.data 0 = byteArrayReadU32 d.goal.old.data 0 :=
      now.2.2.2.trans record.2.2.2.symm
    cases kind
    · have notMarket (c : Chain) (s : (c.acctOrEmpty d.goal.key).data.size = Rec.Portfolio.accountSize.toNat) :
          ¬ MarketOf c d.pid dex d.goal.key := fun m => absurd (s.symm.trans m.2.1) (by decide)
      change Rec.Portfolio.readBytes d.goal.new.data = _ at sum
      have words := (goalAfter ok).1
      have legsNow : positionIn d.goal.new.data = positionIn d.goal.old.data := by
        rw [words]
        exact legs_same _ _ _
      refine ⟨⟨fun m => absurd m (notMarket _ goalSizeNow), fun m => absurd m (notMarket _ goalSize)⟩, ?_,
        fun m => absurd m (notMarket _ goalSize), fun _ => ?_⟩
      · unfold PortfolioOf portfolioAt
        rw [goalNow, goalOld, sum, owner, size, magic]
      · refine ⟨?_, ?_, ?_⟩
        · unfold positions
          rw [goalNow, goalOld, legsNow]
        · rw [goalNow, goalOld, legsNow]
        · rw [goalNow, goalOld]
          unfold SumsExact sumOf
          rw [sum, legsNow]
          exact id
    all_goals
      have notPortfolio (c : Chain) (s : (c.acctOrEmpty d.goal.key).data.size = Rec.Market.size.toNat) :
          ¬ PortfolioOf c d.pid dex d.goal.key := fun m => absurd (s.symm.trans m.2.1) (by decide)
      change Rec.Market.readBytes d.goal.new.data = _ at sum
      refine ⟨?_, ⟨fun m => absurd m (notPortfolio _ goalSizeNow), fun m => absurd m (notPortfolio _ goalSize)⟩,
        fun _ => ?_, fun m => absurd m (notPortfolio _ goalSize)⟩
      · unfold MarketOf marketAt
        rw [goalNow, goalOld, sum, owner, size, magic]
        try rw [Proofs.NewMoney.rolled_eq]
        try exact Iff.rfl
      · unfold marketAt
        rw [goalNow, goalOld, sum]
        try rw [Proofs.NewMoney.rolled_eq]
        exact ⟨_, _, _, _, _, rfl⟩
  have isMarket (k : Pubkey) : MarketOf d.after d.pid dex k ↔ MarketOf d.c d.pid dex k := by
    by_cases here : k = d.goal.key
    · subst here
      exact keeps.1
    by_cases token : k ∈ [d.source.key, d.vault.key]
    · obtain ⟨old, new⟩ := tokenSize k token
      exact ⟨fun m => absurd m (noRecord _ _ new).1, fun m => absurd m (noRecord _ _ (.inl old)).1⟩
    unfold MarketOf marketAt
    rw [apart k here token]
  have isPortfolio (k : Pubkey) : PortfolioOf d.after d.pid dex k ↔ PortfolioOf d.c d.pid dex k := by
    by_cases here : k = d.goal.key
    · subst here
      exact keeps.2.1
    by_cases token : k ∈ [d.source.key, d.vault.key]
    · obtain ⟨old, new⟩ := tokenSize k token
      exact ⟨fun m => absurd m (noRecord _ _ new).2, fun m => absurd m (noRecord _ _ (.inl old)).2⟩
    unfold PortfolioOf portfolioAt
    rw [apart k here token]
  have recs (k : Pubkey) (is : MarketOf d.c d.pid dex k) :
      ∃ crossMarginBuffer bankruptcyBuffer newMoney newNow newWindow, marketAt d.after k =
        { marketAt d.c k with crossMarginBuffer := crossMarginBuffer, bankruptcyBuffer := bankruptcyBuffer,
                              newMoney := newMoney, newNow := newNow, newWindow := newWindow } := by
    by_cases here : k = d.goal.key
    · subst here
      exact keeps.2.2.1 is
    have out : k ∉ [d.source.key, d.vault.key] := fun token => (noRecord _ _ (.inl (tokenSize k token).1)).1 is
    refine ⟨(marketAt d.c k).crossMarginBuffer, (marketAt d.c k).bankruptcyBuffer, (marketAt d.c k).newMoney,
      (marketAt d.c k).newNow, (marketAt d.c k).newWindow, ?_⟩
    unfold marketAt
    rw [apart k here out]
  have pfls (q : Pubkey) (is : PortfolioOf d.c d.pid dex q) : positions d.after q = positions d.c q ∧
      positionIn (d.after.acctOrEmpty q).data = positionIn (d.c.acctOrEmpty q).data ∧
      (SumsExact (d.c.acctOrEmpty q).data → SumsExact (d.after.acctOrEmpty q).data) := by
    by_cases here : q = d.goal.key
    · subst here
      exact keeps.2.2.2 is
    have out : q ∉ [d.source.key, d.vault.key] := fun token => (noRecord _ _ (.inl (tokenSize q token).1)).2 is
    have same := apart q here out
    unfold positions
    rw [same]
    exact ⟨rfl, rfl, id⟩
  refine ⟨fun ps once all k isK => ?_, fun q isQ => ?_, fun k isK => ?_, fun k is => ?_⟩
  · have allOld : ∀ q ∈ ps, PortfolioOf d.c d.pid dex q := fun q hq => (isPortfolio q).mp (all q hq)
    have old := (isMarket k).mp isK
    obtain ⟨_, _, _, _, _, eq⟩ := recs k old
    have held (f : Rec.Leg → Nat) : heldIn d.after ps k f = heldIn d.c ps k f := by
      unfold heldIn
      exact congrArg List.sum (List.map_congr_left fun q hq => by rw [(pfls q (allOld q hq)).1])
    have unheld : ∀ side, withoutHolder d.after ps k side = withoutHolder d.c ps k side := fun side =>
      Percolator.Core.Proofs.SaneStep.unheld_same side (fun q hq => (pfls q (allOld q hq)).1)
        (by rw [eq]; exact ⟨rfl, rfl, rfl, rfl⟩)
    simp only [eq, held, unheld]
    exact sums ps once allOld k old
  · have old := (isPortfolio q).mp isQ
    obtain ⟨exact_, zero, nodup, each⟩ := legs q old
    obtain ⟨places, legsSame, totals⟩ := pfls q old
    rw [places, legsSame]
    refine ⟨totals exact_, zero, nodup, fun l hl => ?_⟩
    obtain ⟨isL, id_, held, side, flat, open_⟩ := each l hl
    obtain ⟨_, _, _, _, _, eq⟩ := recs l.market isL
    refine ⟨(isMarket l.market).mpr isL, ?_, held, side, flat, ?_⟩
    · rw [eq]
      exact id_
    · rw [eq]
      exact open_
  · have old := (isMarket k).mp isK
    obtain ⟨_, _, _, _, _, eq⟩ := recs k old
    rw [eq]
    exact ⟨(limits k old).1, Nat.le_trans (limits k old).2 (Percolator.DexSol.later d ok)⟩
  · rcases is with ⟨eDex, isDex⟩ | is
    · have ne : k ≠ d.goal.key := ne_dex_size isDex goalSizeNow (by cases kind <;> decide)
      have out : k ∉ [d.source.key, d.vault.key] := fun token =>
        (tokenSize k token).2.elim (fun z => ne_dex_size isDex z (by decide) rfl)
          fun z => ne_dex_size isDex z (by decide) rfl
      exact dex_rich (live k) eDex isDex (apart k ne out)
    have old : MarketOf d.c d.pid dex k ∨ PortfolioOf d.c d.pid dex k :=
      is.imp (isMarket k).mp (isPortfolio k).mp
    by_cases here : k = d.goal.key
    · subst here
      have kept : (d.after.acctOrEmpty d.goal.key).lamports = (d.c.acctOrEmpty d.goal.key).lamports :=
        congrArg (·.lamports) data.2.1
      rw [kept]
      exact live _ (.inr old)
    have out : k ∉ [d.source.key, d.vault.key] := fun token =>
      old.elim (noRecord _ _ (.inl (tokenSize k token).1)).1 (noRecord _ _ (.inl (tokenSize k token).1)).2
    rw [apart k here out]
    exact live k (.inr old)

/-! ### It works -/

theorem works : Works := by
  intro kind d allowed ready S
  have facts := allowed
  obtain ⟨seven, distinct, long, goalW, sourceW, vaultW, dex, takes, signed, vaultIs, mintIs, token, sourceLives,
    vaultLives, positive, room, buffer⟩ := facts
  obtain ⟨record, dexIs, isOpen⟩ := (takes_iff ..).mp takes
  have seven' : d.metas.length = 7 := seven
  have count : 7 ≤ d.metas.length := Nat.le_of_eq seven'.symm
  have unique : ((d.metas.take 7).map TxAccMeta.key).Nodup := by
    rw [List.take_of_length_le (Nat.le_of_eq seven')]
    exact distinct
  have specs : ∀ p ∈ (kind.handler ⟨d.c.slot, d.c.unixTimestamp⟩).specs, p.2.Sat d.inputs p.1 := by
    have all : d.payer.signed ∧ IsRecord d.dex.old d.pid Rec.Dex.size Rec.Dex.marker ∧
        d.goal.writable ∧ IsRecord d.goal.old d.pid kind.size kind.marker := ⟨signed, dex, goalW, record⟩
    cases kind
    all_goals
      spec_facts [Goal.handler, collateral, crossMarginBuffer, bankruptcyBuffer, pay, Rec.Market.account,
          Rec.Market.accountOf,
        Rec.Portfolio.accountOf, Rec.Dex.account, Rec.Dex.accountOf]
      exact all
  have linked : Linked kind d.inputs :=
    ⟨dexIs, isOpen, mintIs.symm, vaultIs.symm, sourceLives, vaultLives, positive, by
      cases kind
      · trivial
      · exact (room_iff _ positive).mpr (buffer rfl)
      · trivial⟩
  have read := (read_iff kind ⟨d.c.slot, d.c.unixTimestamp⟩ d.inputs _).mpr ⟨rfl, linked⟩
  have computed := (compute_iff kind ⟨d.c.slot, d.c.unixTimestamp⟩ d.c.slot (seen kind (hourOf d.c) d.inputs) _).mpr
    ⟨room, rfl⟩
  obtain ⟨_, _, _, _, post, success, -, -, shown⟩ := Handler.works_transfer (kind.at_ d.c.unixTimestamp)
    (safe kind _) (bounded kind _)
    (spl := payment) (when_ := fun _ _ _ => true) (fun _ _ _ _ => by cases kind <;> rfl)
    (dupErr := PErr.aliasedAccounts)
    (Deployment.anyone d.pid (Handler.entry (kind.at_ d.c.unixTimestamp) getClockSlot PErr.aliasedAccounts)
      (fun _ => False)
      fun _ => False)
    (cpi := d.cpi) (linked := d.linked) (returns := d.returns)
    d.policy d.unlinked rfl (fun _ _ => .inl ⟨trivial, id⟩) d.fits count unique long specs
    (fun _ hp => by cases kind <;> nomatch hp)
    read computed (by change [Deposit.source, Deposit.mint, Deposit.vault, Deposit.payer].Nodup; decide)
    (fun _ => by cases kind <;> exact ⟨show Deposit.goal ≠ Deposit.source by decide,
      show Deposit.goal ≠ Deposit.mint by decide, show Deposit.goal ≠ Deposit.vault by decide⟩)
    (fun _ =>
      { token := token
        facts := ready
        signs := signed
        sourceWritable := sourceW
        destinationWritable := vaultW
        authoritySize := S.sizes _ (List.getElem_mem (show 2 < d.metas.length by omega)) })
  have entered : Percolator.Core.program ACC_MEM_LO d.start = .ok () post := by
    refine (d.at_start kind.routed).trans ?_
    rw [exactly_run d.fits (show d.start.mem = _ from rfl) (show 7 < 2 ^ 64 by decide),
      ite_eq_right (by omega), ite_eq_right (by omega)]
    cases kind
    · exact success
    · exact (Handler.entryTimed_start Impl.Deposit.crossMarginBuffer PErr.aliasedAccounts d.cpi d.linked d.returns
        d.fits count unique).trans success
    · exact success
  exact ⟨post, entered, shown.1.endAccepted⟩

theorem promises : Promises :=
  ⟨onlyIf, works, goalGetsIt, nothingElseChanges, tokensArrive⟩

/-- A payment into a cross-margin buffer moves only the buffer and the words for new money. -/
theorem into_only (m : Rec.Market) (hour amount : UInt64) : ∃ buffer newMoney newNow newWindow : UInt64,
    Audit.PayIn.intoBuffer (Audit.Positions.rolled m hour) amount = { m with
      crossMarginBuffer := buffer, newMoney := newMoney, newNow := newNow, newWindow := newWindow } := by
  rw [Percolator.Core.Proofs.NewMoney.rolled_eq]
  exact ⟨_, _, _, _, rfl⟩


end Percolator.Core.Audit.PayIn
