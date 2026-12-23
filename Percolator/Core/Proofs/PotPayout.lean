import LeanSVM.Verify.HandlerMeets
import LeanSVM.Verify.DslArith
import LeanSVM.Verify.QueryUpdate
import LeanSVM.Verify.TransactionHandlerWorks
import LeanSVM.Verify.TransactionHandlerTransfer
import LeanSVM.Verify.ExactAccounts
import LeanSVM.Verify.SplExitAuto
import LeanSVM.Verify.ConstructivePdaTransferAuto
import Percolator.Core.Proofs.Committed
import Percolator.Core.Proofs.Money
import Percolator.Core.Audit.PotPayout
import Percolator.Core.Proofs.Records

/-!
# Percolator.Core.Proofs.PotPayout

Proofs of `Percolator.Core.Audit.PotPayout`: Ops 9 and 25.
-/
set_option autoImplicit false

namespace Percolator.Core.Audit.PotPayout
open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.CheckedDispatch
open LeanSVM.Verify.VerifiedHandler LeanSVM.Verify.DslMultiWrite LeanSVM.Verify.DslArith
open Percolator Percolator.Core Percolator.Core.Audit Percolator.Core.Impl.PotPayout
open Percolator.Core.Audit.Positions

/-- The handler of a pot. -/
def Pot.handler : Pot → UInt64 → Handler 1 (Fin PotPayout.count) 9 Seen UInt64
  | .insurance => Impl.PotPayout.insurance
  | .buffer => Impl.PotPayout.buffer

theorem insuranceEntry_eq : insuranceEntry =
    exactly PotPayout.count (Handler.entry Impl.PotPayout.insurance LeanSVM.getClockSlot PErr.aliasedAccounts)
      Err.invalidArgument :=
  funext fun input => congrFun (congrArg (fun entry => exactly 7 entry Err.invalidArgument)
    (funext fun _ => DslEvent.verifiedBody_eq ..)) input

theorem bufferEntry_eq : bufferEntry =
    exactly PotPayout.count (Handler.entry Impl.PotPayout.buffer LeanSVM.getClockSlot PErr.aliasedAccounts)
      Err.invalidArgument :=
  funext fun input => congrFun (congrArg (fun entry => exactly 7 entry Err.invalidArgument)
    (funext fun _ => DslEvent.verifiedBody_eq ..)) input

theorem Pot.entry_eq (pot : Pot) : pot.entry =
    exactly PotPayout.count (Handler.entry pot.handler LeanSVM.getClockSlot PErr.aliasedAccounts)
      Err.invalidArgument := by
  cases pot
  · exact insuranceEntry_eq
  · exact bufferEntry_eq

theorem safe (pot : Pot) (now : UInt64) : (pot.handler now).toUpdateN.Safe := by
  cases pot
  all_goals
    refine (Pot.handler _ now).toVerifiedHandlerN.safe
      (tSpecs := fun _ => Rec.Market.account { writable := true })
      (fun i j ne => absurd (Subsingleton.elim (α := Fin 1) i j) ne) (fun _ => .tail _ (.tail _ (.head _)))
      (fun _ => rfl) (fun _ => rfl) (fun _ _ _ _ _ _ _ _ _ _ => ?_)
    exact Rec.Market.set_fits _ _ (by decide)

theorem bounded (pot : Pot) (now : UInt64) : (pot.handler now).toUpdateN.Bounded := by
  cases pot
  all_goals
    refine (Pot.handler _ now).toVerifiedHandlerN.bounded (fun p hp => ?_) (fun x _ sat _ => ?_)
    · simp only [Pot.handler, Impl.PotPayout.insurance, Impl.PotPayout.buffer, withdraw, List.mem_cons,
        List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl
      · exact ⟨trivial, trivial⟩
      · exact ⟨trivial, show 0 + 4 ≤ 88 by decide⟩
      · exact ⟨trivial, show 0 + 4 ≤ 464 by decide⟩
    · have dexSize : UInt64.ofNat (x.acct PotPayout.dex).data.size = 88 :=
        (sat _ (.tail _ (.head _))).exactSize 88 rfl
      have mktSize : UInt64.ofNat (x.acct PotPayout.mkt).data.size = 464 :=
        (sat _ (.tail _ (.tail _ (.head _)))).exactSize 464 rfl
      simp only [Pot.handler, Impl.PotPayout.insurance, Impl.PotPayout.buffer, withdraw]
      repeat' first
        | exact trivial
        | apply And.intro
        | intro _ _
      all_goals
        first
          | (show (_ : Nat) ≤ (UInt64.ofNat (x.acct PotPayout.mkt).data.size).toNat
             rw [mktSize]
             decide)
          | (show (_ : Nat) ≤ (UInt64.ofNat (x.acct PotPayout.dex).data.size).toNat
             rw [dexSize]
             decide)

/-! ### What the handler reads and computes -/

/-- What a successful read returns. -/
def seen (pot : Pot) (x : Inputs (Fin PotPayout.count)) : Seen :=
  ⟨byteArrayReadU64 x.ix 1, pot.held (Rec.Market.readBytes (x.acct PotPayout.mkt).data),
    (Rec.Dex.readBytes (x.acct PotPayout.dex).data).decimals,
    (Rec.Dex.readBytes (x.acct PotPayout.dex).data).vaultBump⟩

/-- What the program checks about the accounts, apart from the specs. -/
structure Linked (pot : Pot) (x : Inputs (Fin PotPayout.count)) : Prop where
  dexIs : (Rec.Market.readBytes (x.acct PotPayout.mkt).data).dex = x.key PotPayout.dex
  keyIs : pot.key (Rec.Market.readBytes (x.acct PotPayout.mkt).data) = x.key PotPayout.auth
  named : pot.key (Rec.Market.readBytes (x.acct PotPayout.mkt).data) ≠ Pubkey.zero
  mintIs : (Rec.Dex.readBytes (x.acct PotPayout.dex).data).quoteMint = x.key PotPayout.mint
  vaultIs : (Rec.Dex.readBytes (x.acct PotPayout.dex).data).vaultPda = x.key PotPayout.vault
  destLives : (x.acct PotPayout.dest).lamports ≠ 0
  vaultLives : (x.acct PotPayout.vault).lamports ≠ 0
  amount : 0 < byteArrayReadU64 x.ix 1

private theorem exists_unit_ok {p : Prop} : (∃ _ : Unit, p) ↔ p := ⟨fun ⟨_, h⟩ => h, fun h => ⟨(), h⟩⟩

theorem read_iff (pot : Pot) (now : UInt64) (x : Inputs (Fin PotPayout.count)) (v : Seen) :
    (pot.handler now).read.eval x = .ok v ↔ v = seen pot x ∧ Linked pot x := by
  have collect : (pot.handler now).read.eval x = .ok v ↔
      (Rec.Market.readBytes (x.acct PotPayout.mkt).data).dex = x.key PotPayout.dex ∧
      pot.key (Rec.Market.readBytes (x.acct PotPayout.mkt).data) = x.key PotPayout.auth ∧
      pot.key (Rec.Market.readBytes (x.acct PotPayout.mkt).data) ≠ Pubkey.zero ∧
      (Rec.Dex.readBytes (x.acct PotPayout.dex).data).quoteMint = x.key PotPayout.mint ∧
      (Rec.Dex.readBytes (x.acct PotPayout.dex).data).vaultPda = x.key PotPayout.vault ∧
      (x.acct PotPayout.dest).lamports ≠ 0 ∧ (x.acct PotPayout.vault).lamports ≠ 0 ∧
      0 < byteArrayReadU64 x.ix 1 ∧ seen pot x = v := by
    cases pot
    all_goals
      simp only [Pot.handler, Impl.PotPayout.insurance, Impl.PotPayout.buffer, withdraw, Query.query_bind,
        Query.query_pure, Query.check_ok, Query.same, Query.byte, Query.word, Query.arg, Query.lamports,
        Query.requireLamports, Query.key_account, Query.key_field, Rec.Market.q.dex, Rec.Market.q.insuranceAuth,
        Rec.Market.q.bufferAuth, Rec.Market.q.insurance, Rec.Market.q.buffer, Rec.Dex.q.quoteMint,
        Rec.Dex.q.vaultPda, Rec.Dex.q.decimals, Rec.Dex.q.vaultBump, DslPubkeyQuery.keyIsZero, Except.ok.injEq,
        exists_eq_left', exists_and_left, exists_unit_ok, decide_eq_true_eq,
        Bool.not_eq_true', decide_eq_false_iff_not, bne_iff_ne, seen, Pot.key, Pot.held]
      exact Iff.rfl
  rw [collect]
  constructor
  · rintro ⟨a, b, c, d, e, f, g, h, i⟩
    exact ⟨i.symm, a, b, c, d, e, f, g, h⟩
  · rintro ⟨rfl, ⟨a, b, c, d, e, f, g, h⟩⟩
    exact ⟨a, b, c, d, e, f, g, h, rfl⟩

theorem compute_iff (pot : Pot) (now slot : UInt64) (v : Seen) (rest : UInt64) :
    ((pot.handler now).compute v slot).eval = .ok rest ↔ v.amount ≤ v.held ∧ rest = v.held - v.amount := by
  cases pot
  all_goals
    change (Impl.PotPayout.left v).eval = .ok rest ↔ _
    have pay {a b r : UInt64} : (Scalar.sub a b).eval = .ok r ↔ b ≤ a ∧ a - b = r := succeeds_test
    have test {b : Bool} {e : UInt64} : (Scalar.require b e).eval = .ok () ↔ b = true :=
      succeeds_test.trans (and_iff_left rfl)
    have bind {α β : Type} {a : Scalar α} {f : α → Scalar β} {r : β} :
        (a >>= f).eval = .ok r ↔ ∃ u, a.eval = .ok u ∧ (f u).eval = .ok r := succeeds_bind
    unfold Impl.PotPayout.left
    simp only [bind, exists_unit_ok, pay, test, decide_eq_true_eq]
    exact ⟨fun ⟨a, _, c⟩ => ⟨a, c.symm⟩, fun ⟨a, c⟩ => ⟨a, a, c.symm⟩⟩

/-! ### One successful call -/

/-- The store that the pot's handler makes. -/
def written : Pot → UInt64 → LeanSVM.Writes
  | .insurance, v => Rec.Market.set [.insurance v]
  | .buffer, v => Rec.Market.set [.buffer v]

/-- What a successful call did. -/
structure Did (pot : Pot) (d : Call pot) (x : Inputs (Fin PotPayout.count)) : Prop where
  count : d.metas.length = PotPayout.count
  distinct : d.Distinct
  long : 9 ≤ d.ix.size
  same : ∀ i, d.key i = x.key i
  saw : Saw x d.c d.metas d.sg d.ix d.pid
  specs : ∀ p ∈ (pot.handler d.c.slot).specs, p.2.Sat x p.1
  linked : Linked pot x
  enough : (seen pot x).amount ≤ (seen pot x).held
  classic : x.key PotPayout.token = splTokenProgId
  called : ∃ made, d.calls = [made] ∧ made.Is splTokenProgId
    [(x.key PotPayout.vault, true, false), (x.key PotPayout.mint, false, false), (x.key PotPayout.dest, true, false),
      (x.key PotPayout.vault, false, true)]
    (CallRecord.transferCheckedData (seen pot x).amount (seen pot x).decimals)
  paid : Transferred d.c d.committed (x.key PotPayout.mint) (x.key PotPayout.vault) (x.key PotPayout.dest)
    (x.key PotPayout.vault) (seen pot x).amount
  wrote : WroteBut d.c d.committed d.pid
    [(x.key PotPayout.mkt, (written pot ((seen pot x).held - (seen pot x).amount)).words)]
    [x.key PotPayout.vault, x.key PotPayout.dest]

theorem did {pot : Pot} (d : Call pot) (ok : d.ok) : Did pot d d.inputs := by
  have success := ok
  obtain ⟨post, run⟩ := success
  have mem : d.start.mem = (serializeTx d.c d.metas d.sg d.ix d.pid).mem := rfl
  obtain ⟨count, inner⟩ := exactly_ok d.fits mem
    ((congrFun (congrFun pot.entry_eq ACC_MEM_LO) d.start).symm.trans run) (by decide)
  have long := (Handler.ran_from pot.handler (safe pot _) (bounded pot _) d.fits mem rfl rfl rfl inner).choose_spec
  obtain ⟨_, _, _, _, _, long, -⟩ := long
  have ran := (congrArg (fun e => RanCalling e d.c d.metas d.sg d.ix d.pid d.committed d.calls) pot.entry_eq).mp
    (d.ran ok)
  obtain ⟨n, v, new, saw, sat, read, computed, _, done⟩ := Handler.ran_transfer
    pot.handler (safe pot _) (bounded pot _) (spl := payment) (when_ := fun _ _ _ => true)
    (fun _ _ _ _ => by cases pot <;> rfl) d.fits (RanCalling.exactly d.fits ran (by decide)).2 (by decide)
    (fun i => by cases pot <;> exact ⟨show PotPayout.mkt ≠ PotPayout.vault by decide,
      show PotPayout.mkt ≠ PotPayout.dest by decide⟩)
  obtain ⟨rfl, linked⟩ := (read_iff pot _ _ _).mp read
  obtain ⟨enough, rfl⟩ := (compute_iff pot _ _ _ _).mp computed
  obtain ⟨allowed, ⟨made, one, is⟩, token⟩ := done
  have classic : TokenProgramAllowed (d.inputs.key PotPayout.token) := beq_iff_eq.mp allowed
  obtain ⟨-, paid, wrote⟩ := token classic
  have called : ∃ made, d.calls = [made] ∧ made.Is splTokenProgId
      [(d.inputs.key PotPayout.vault, true, false), (d.inputs.key PotPayout.mint, false, false),
        (d.inputs.key PotPayout.dest, true, false), (d.inputs.key PotPayout.vault, false, true)]
      (CallRecord.transferCheckedData (seen pot d.inputs).amount (seen pot d.inputs).decimals) :=
    ⟨made, one, classic ▸ is⟩
  have distinct : d.Distinct := by
    have parsed := (VerifiedHandler2.prefixTrailing_of_ok PErr.aliasedAccounts d.fits mem
      (show 7 < 2 ^ 64 by decide) (by unfold Handler.entry at inner; exact inner)).choose_spec.unique
    rwa [List.take_of_length_le (Nat.le_of_eq count)] at parsed
  refine ⟨count, distinct, long, fun i => d.key_eq saw i, saw, sat, linked, enough, classic, called, paid, ?_⟩
  cases pot
  all_goals exact wrote

/-! ### What a successful call leaves -/

private theorem readOnly {pot : Pot} (d : Call pot) (ok : d.ok) {k : Pubkey}
    (no : metaIsWritable d.metas k ≠ true) : d.committed.acctOrEmpty k = d.c.acctOrEmpty k := by
  obtain ⟨post, run⟩ := ok
  have committed : d.committed = commitIx d.c d.metas d.sg post := by
    unfold Attempt.committed
    rw [run]
  unfold Chain.acctOrEmpty
  rw [committed, Proofs.Committed.readOnly no]

private theorem vaultWritable {pot : Pot} {d : Call pot} (ok : d.ok) (p : Did pot d d.inputs) :
    metaIsWritable d.metas (d.inputs.key PotPayout.vault) = true ∧
      metaIsWritable d.metas (d.inputs.key PotPayout.dest) = true := by
  have positive := UInt64.lt_iff_toNat_lt.mp p.linked.amount
  change 0 < (byteArrayReadU64 d.ix 1).toNat at positive
  have left := p.paid.left
  have arrived := p.paid.arrived
  change _ + (byteArrayReadU64 d.ix 1).toNat = _ at left
  change _ = _ + (byteArrayReadU64 d.ix 1).toNat at arrived
  constructor
  · refine Decidable.byContradiction fun no => ?_
    rw [readOnly d ok no] at left
    omega
  · refine Decidable.byContradiction fun no => ?_
    rw [readOnly d ok no] at arrived
    omega

/-- The market's account and the dex's pass their checks. -/
private theorem records {pot : Pot} {d : Call pot} (p : Did pot d d.inputs) :
    (d.mkt.writable ∧ IsRecord d.mkt.old d.pid Rec.Market.size Rec.Market.marker) ∧
      IsRecord d.dex.old d.pid Rec.Dex.size Rec.Dex.marker ∧ d.auth.signed := by
  have specs := p.specs
  have all : d.auth.signed ∧ IsRecord d.dex.old d.pid Rec.Dex.size Rec.Dex.marker ∧
      d.mkt.writable ∧ IsRecord d.mkt.old d.pid Rec.Market.size Rec.Market.marker := by
    cases pot
    all_goals
      spec_facts [Pot.handler, Impl.PotPayout.insurance, Impl.PotPayout.buffer, withdraw, Rec.Market.account,
        Rec.Market.accountOf, Rec.Dex.account, Rec.Dex.accountOf] at specs
      exact specs
  exact ⟨all.2.2, all.2.1, all.1⟩

theorem exactCount : Call.ExactlyThisManyAccounts := fun pot =>
  Attempt.exactlyOf (tooMany := Err.invalidArgument) (fun d ok =>
    (congrArg (fun e => RanCalling e d.c d.metas d.sg d.ix d.pid d.committed d.calls) pot.entry_eq).mp (d.ran ok))
    (by decide)

theorem allowedOfOk (pot : Pot) (d : Call pot) (ok : d.ok) : d.Allowed := by
  have p := did d ok
  obtain ⟨⟨writable, market⟩, dex, signed⟩ := records p
  obtain ⟨vault, dest⟩ := vaultWritable ok p
  rw [← p.same] at vault dest
  have keyIs := p.linked.keyIs
  have vaultIs := p.linked.vaultIs
  have mintIs := p.linked.mintIs
  have dexIs := p.linked.dexIs
  have token := p.classic
  rw [← p.same] at keyIs vaultIs mintIs dexIs token
  exact ⟨p.count, p.distinct, p.long, writable, dest, vault, dex, market, dexIs, keyIs, signed, p.linked.named,
    vaultIs.symm, mintIs.symm, token, p.linked.destLives, p.linked.vaultLives, p.linked.amount, p.enough⟩

theorem onlyIf : OnlyIf := ⟨allowedOfOk, exactCount⟩

/-- The token accounts are no record. -/
private theorem tokenSizes {pot : Pot} {d : Call pot} (p : Did pot d d.inputs) :
    (d.c.acctOrEmpty (d.key PotPayout.vault)).data.size = 165 ∧
      (d.c.acctOrEmpty (d.key PotPayout.dest)).data.size = 165 := by
  have v := p.paid.source.2.1
  have t := p.paid.destination.2.1
  rw [← p.same] at v t
  exact ⟨v, t⟩

private theorem mktFree {pot : Pot} {d : Call pot} (p : Did pot d d.inputs) :
    d.key PotPayout.mkt ∉ [d.inputs.key PotPayout.vault, d.inputs.key PotPayout.dest] := by
  have size : (d.c.acctOrEmpty (d.key PotPayout.mkt)).data.size = 464 := (records p).1.2.2.2.1
  obtain ⟨v, t⟩ := tokenSizes p
  rw [← p.same, ← p.same]
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
  exact ⟨fun e => by rw [e, v] at size; exact absurd size (by decide),
    fun e => by rw [e, t] at size; exact absurd size (by decide)⟩

theorem onlyThisPotPays : OnlyThisPotPays := by
  intro pot d ok
  have p := did d ok
  have record := (records p).1.2
  have listed := p.wrote
  rw [← p.same] at listed
  have free := mktFree p
  have there : (d.c.acctOrEmpty (d.key PotPayout.mkt)).lamports ≠ 0 := record.1
  have new := d.newData ok listed (i := PotPayout.mkt) (List.mem_singleton_self _) free there Rec.Market.readBytes
  have data := d.onlyData ok listed (i := PotPayout.mkt) (List.mem_singleton_self _) free there Rec.Market.readBytes
  have size : Rec.Market.size.toNat ≤ d.mkt.old.data.size := Nat.le_of_eq record.2.2.1.symm
  have stored : d.mkt.new.data = DslLifecycle.applyWordsBytes d.mkt.old.data
      (written pot ((seen pot d.inputs).held - (seen pot d.inputs).amount)).words := by
    have new : d.mkt.new = _ := new
    rw [new]
    exact TypedRecord.afterWrites_eq _ _
  have after : d.mkt.after = pot.take d.mkt.before d.amount := by
    change Rec.Market.readBytes d.mkt.new.data = _
    rw [stored]
    cases pot
    all_goals exact Rec.Market.readBytes_set d.mkt.old.data _ size
  have marker : byteArrayReadU32 d.mkt.new.data 0 = Rec.Market.marker := by
    rw [stored]
    cases pot
    all_goals exact Rec.Market.set_marker d.mkt.old.data _ size record.2.2.2
  have owner : d.mkt.new.owner = d.mkt.old.owner := congrArg (·.owner) data.2.1
  have lamports : d.mkt.new.lamports = d.mkt.old.lamports := congrArg (·.lamports) data.2.1
  exact ⟨after, data, lamports ▸ record.1, owner.trans record.2.1, data.2.2.trans record.2.2.1, marker⟩

theorem nothingElseChanges : NothingElseChanges := by
  intro pot d ok
  have p := did d ok
  obtain ⟨made, one, is⟩ := p.called
  rw [← p.same, ← p.same, ← p.same] at is
  refine ⟨d.onlyChanges p.wrote (fun q hq => ?_) (fun k hk => ?_), made, one, is⟩
  · rw [List.mem_singleton.mp hq, ← p.same]
    exact .head _
  · rw [← p.same, ← p.same] at hk
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hk ⊢
    rcases hk with h | h
    · exact .inr (.inr h)
    · exact .inr (.inl h)

theorem tokensArrive : TokensArrive := by
  intro pot d ok funded
  have p := did d ok
  have paid := p.paid
  have mintIs := p.linked.mintIs
  rw [← p.same] at mintIs
  rw [← p.same, ← p.same, ← p.same, ← mintIs] at paid
  exact d.transferredFunded ok paid funded

/-! ### The money, and what stays true -/

/-- Every account that the call did not write or pay holds what it held. -/
private theorem unchanged {pot : Pot} {d : Call pot} (ok : d.ok) {k : Pubkey}
    (out : k ∉ [d.mkt.key, d.dest.key, d.vault.key]) : d.after.acctOrEmpty k = d.c.acctOrEmpty k :=
  d.after_of_onlyChanges ok (nothingElseChanges pot d ok).1 out

/-- The token accounts keep their size. -/
private theorem tokenSizesAfter {pot : Pot} {d : Call pot} (ok : d.ok)
    (funded : FundedTransfer d.vault.old d.dest.old d.amount) :
    (d.after.acctOrEmpty d.vault.key).data.size = 165 ∧ (d.after.acctOrEmpty d.dest.key).data.size = 165 ∧
    (d.c.acctOrEmpty d.vault.key).data.size = 165 ∧ (d.c.acctOrEmpty d.dest.key).data.size = 165 := by
  have moved := tokensArrive pot d ok funded
  exact ⟨moved.sourceBytes.2.1.trans moved.source.2.1, moved.destinationBytes.2.1.trans moved.destination.2.1,
    moved.source.2.1, moved.destination.2.1⟩

/-- The market after the call is the same market of the same dex. -/
private theorem marketAfter {pot : Pot} {d : Call pot} (ok : d.ok) :
    d.after.acctOrEmpty d.mkt.key = d.mkt.new ∧ marketRec d.after d.mkt.key =
      Rec.Market.toLayout Rec.Market.marker (pot.take d.mkt.before d.amount) ∧
    marketRec d.c d.mkt.key = Rec.Market.toLayout Rec.Market.marker d.mkt.before ∧
    (∀ dex, IsMarket d.after d.pid dex d.mkt.key ↔ IsMarket d.c d.pid dex d.mkt.key) ∧
    IsMarket d.c d.pid d.dex.key d.mkt.key := by
  obtain ⟨after, only, record⟩ := onlyThisPotPays pot d ok
  have old := (allowedOfOk pot d ok)
  obtain ⟨_, _, _, _, _, _, _, market, dexIs, -⟩ := old
  have now : marketRec d.after d.mkt.key =
      Rec.Market.toLayout Rec.Market.marker (pot.take d.mkt.before d.amount) := by
    change Percolator.Market.readBytes d.mkt.new.data = _
    rw [Rec.Market.layout_readBytes, record.2.2.2]
    exact congrArg (Rec.Market.toLayout Rec.Market.marker) after
  have before : marketRec d.c d.mkt.key = Rec.Market.toLayout Rec.Market.marker d.mkt.before := by
    change Percolator.Market.readBytes d.mkt.old.data = _
    rw [Rec.Market.layout_readBytes, market.2.2.2]
    rfl
  have sameDex : (pot.take d.mkt.before d.amount).dex = d.mkt.before.dex := by cases pot <;> rfl
  refine ⟨rfl, now, before, fun dex => ?_, ?_⟩
  · unfold IsMarket
    rw [now, before]
    change d.mkt.new.owner = d.pid ∧ d.mkt.new.data.size = _ ∧ _ ∧ (pot.take d.mkt.before d.amount).dex = dex ↔
      d.mkt.old.owner = d.pid ∧ d.mkt.old.data.size = _ ∧ _ ∧ d.mkt.before.dex = dex
    rw [sameDex, record.2.1, record.2.2.1, market.2.1, market.2.2.1]
    exact Iff.rfl
  · unfold IsMarket
    rw [before]
    exact ⟨market.2.1, market.2.2.1, rfl, dexIs⟩

theorem theMoneyIsThere : TheMoneyIsThere := by
  intro pot d ok funded
  have moved := tokensArrive pot d ok funded
  obtain ⟨vaultNow, destNow, vaultOld, destOld⟩ := tokenSizesAfter ok funded
  obtain ⟨_, now, before, same, market⟩ := marketAfter ok
  have enough : d.amount ≤ pot.held d.mkt.before := by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, enough⟩ := allowedOfOk pot d ok
    exact enough
  have others (dx k : Pubkey) (ne : k ≠ d.mkt.key) : recorded d.after d.pid dx k = recorded d.c d.pid dx k := by
    have sized {c : Chain} (size : (c.acctOrEmpty k).data.size = 165) : recorded c d.pid dx k = 0 :=
      Proofs.Money.recorded_size (by rw [size]; decide) (by rw [size]; decide)
    by_cases v : k = d.vault.key
    · subst v
      rw [sized vaultNow, sized vaultOld]
    by_cases t : k = d.dest.key
    · subst t
      rw [sized destNow, sized destOld]
    exact Proofs.Money.recorded_same (unchanged ok (by simp [ne, v, t]))
  have paid : d.amount.toNat ≤ (pot.held d.mkt.before).toNat := UInt64.le_iff_toNat_le.mp enough
  have mine : recorded d.after d.pid d.dex.key d.mkt.key + d.amount.toNat =
      recorded d.c d.pid d.dex.key d.mkt.key := by
    rw [Proofs.Money.recorded_market ((same _).mpr market), Proofs.Money.recorded_market market,
      ite_eq_left rfl, ite_eq_left rfl, now, before]
    cases pot
    all_goals
      have less := UInt64.toNat_sub_of_le _ _ enough
      simp only [Pot.take, Pot.held, Rec.Market.toLayout] at less paid ⊢
      omega
  have vaultToken : tokens d.after d.vault.key + d.amount.toNat = tokens d.c d.vault.key := by
    rw [Proofs.Money.tokens_eq (.inl (moved.sourceBytes.1.trans moved.source.1)),
      Proofs.Money.tokens_eq (.inl moved.source.1)]
    exact moved.left
  refine ⟨⟨?_, fun k out => others _ k (by simpa using out)⟩, fun dex vault otherDex otherVault locked notDest => ?_⟩
  · simp only [recordedIn, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
    omega
  · have notMarket : vault ≠ d.mkt.key := fun e => locked.1 (e ▸ market.1)
    have kept := unchanged ok (k := vault) (by simp [notMarket, notDest, otherVault])
    refine ⟨by
      simp only [recordedIn, List.map_nil, List.sum_nil, tokens, kept], fun k _ => ?_⟩
    by_cases here : k = d.mkt.key
    · subst here
      rw [Proofs.Money.recorded_market ((same _).mpr market), Proofs.Money.recorded_market market,
        ite_eq_right (Ne.symm otherDex), ite_eq_right (Ne.symm otherDex)]
    · exact others dex k here

theorem staysSane : StaysSane := by
  intro pot d dex ok sane
  obtain ⟨sums, legs, limits, live⟩ := sane
  obtain ⟨_, now, before, same, market⟩ := marketAfter ok
  have record := (onlyThisPotPays pot d ok)
  have mktSize : (d.c.acctOrEmpty d.mkt.key).data.size = 464 := market.2.1
  have mktSizeNow : (d.after.acctOrEmpty d.mkt.key).data.size = 464 := record.2.2.2.2.1
  -- The token accounts are no market and no portfolio, before or after.
  have tokenSize : ∀ k ∈ [d.dest.key, d.vault.key], (d.c.acctOrEmpty k).data.size = 165 ∧
      ((d.after.acctOrEmpty k).data.size = 165 ∨ (d.after.acctOrEmpty k).data.size = 0) := by
    have p := did d ok
    have v := p.paid.source.2.1
    have t := p.paid.destination.2.1
    have v' := p.paid.sourceBytes.2.1.trans p.paid.source.2.1
    have t' := p.paid.destinationBytes.2.1.trans p.paid.destination.2.1
    rw [← p.same] at v t v' t'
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
    · exact ⟨t, either _ t'⟩
    · exact ⟨v, either _ v'⟩
  have noRecord (c : Chain) (k : Pubkey) (size : (c.acctOrEmpty k).data.size = 165 ∨
      (c.acctOrEmpty k).data.size = 0) : ¬ IsMarket c d.pid dex k ∧ ¬ IsPortfolio c d.pid dex k := by
    constructor
    · intro m
      rcases size with z | z <;> exact absurd (z.symm.trans m.2.1) (by decide)
    · intro m
      rcases size with z | z <;> exact absurd (z.symm.trans m.2.1) (by decide)
  have apart (k : Pubkey) (ne : k ≠ d.mkt.key) (out : k ∉ [d.dest.key, d.vault.key]) :
      d.after.acctOrEmpty k = d.c.acctOrEmpty k := by
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at out
    exact unchanged ok (by simp [ne, out.1, out.2])
  have isMarket (k : Pubkey) : IsMarket d.after d.pid dex k ↔ IsMarket d.c d.pid dex k := by
    by_cases here : k = d.mkt.key
    · subst here
      exact same dex
    by_cases token : k ∈ [d.dest.key, d.vault.key]
    · obtain ⟨old, new⟩ := tokenSize k token
      exact ⟨fun m => absurd m (noRecord _ _ new).1, fun m => absurd m (noRecord _ _ (.inl old)).1⟩
    unfold IsMarket marketRec
    rw [apart k here token]
  have portfolio (k : Pubkey) (is : IsPortfolio d.after d.pid dex k ∨ IsPortfolio d.c d.pid dex k) :
      d.after.acctOrEmpty k = d.c.acctOrEmpty k := by
    have ne : k ≠ d.mkt.key := by
      rintro rfl
      rcases is with p | p
      · exact absurd (mktSizeNow.symm.trans p.2.1) (by decide)
      · exact absurd (mktSize.symm.trans p.2.1) (by decide)
    have out : k ∉ [d.dest.key, d.vault.key] := by
      intro token
      obtain ⟨old, new⟩ := tokenSize k token
      rcases is with p | p
      · exact (noRecord _ _ new).2 p
      · exact (noRecord _ _ (.inl old)).2 p
    exact apart k ne out
  have isPortfolio (k : Pubkey) : IsPortfolio d.after d.pid dex k ↔ IsPortfolio d.c d.pid dex k := by
    constructor <;> intro h
    · have e := portfolio k (.inl h)
      unfold IsPortfolio portfolioRec at h ⊢
      rwa [e] at h
    · have e := portfolio k (.inr h)
      unfold IsPortfolio portfolioRec at h ⊢
      rwa [e]
  -- Of a market only the pot changes, and no condition speaks of it.
  have recs (k : Pubkey) (is : IsMarket d.c d.pid dex k) : ∃ insurance buffer,
      marketRec d.after k = { marketRec d.c k with insurance := insurance, buffer := buffer } := by
    by_cases here : k = d.mkt.key
    · subst here
      rw [now, before]
      cases pot
      all_goals exact ⟨_, _, rfl⟩
    have out : k ∉ [d.dest.key, d.vault.key] := fun token =>
      (noRecord _ _ (.inl (tokenSize k token).1)).1 is
    refine ⟨(marketRec d.c k).insurance, (marketRec d.c k).buffer, ?_⟩
    unfold marketRec
    rw [apart k here out]
  have positionsSame (p : Pubkey) (is : IsPortfolio d.c d.pid dex p) : positions d.after p = positions d.c p := by
    unfold positions
    rw [portfolio p (.inr is)]
  refine ⟨fun ps once all k isK => ?_, fun p isP => ?_, fun k isK => ?_, fun k is => ?_⟩
  · have allOld : ∀ p ∈ ps, IsPortfolio d.c d.pid dex p := fun p hp => (isPortfolio p).mp (all p hp)
    have old := (isMarket k).mp isK
    obtain ⟨i, b, eq⟩ := recs k old
    have held (f : Leg → Nat) : heldIn d.after ps k f = heldIn d.c ps k f := by
      unfold heldIn
      exact congrArg List.sum (List.map_congr_left fun p hp => by rw [positionsSame p (allOld p hp)])
    simp only [eq, held]
    exact sums ps once allOld k old
  · have old := (isPortfolio p).mp isP
    obtain ⟨exact_, zero, nodup, each⟩ := legs p old
    rw [positionsSame p old, portfolio p (.inr old)]
    refine ⟨exact_, zero, nodup, fun l hl => ?_⟩
    obtain ⟨isL, id, held, side, flat, open_⟩ := each l hl
    obtain ⟨i, b, eq⟩ := recs l.market isL
    refine ⟨(isMarket l.market).mpr isL, ?_, held, side, flat, ?_⟩
    · rw [eq]
      exact id
    · rw [eq]
      exact open_
  · have old := (isMarket k).mp isK
    obtain ⟨i, b, eq⟩ := recs k old
    rw [eq]
    exact limits k old
  · rcases is with m | p
    · have old := (isMarket k).mp m
      by_cases here : k = d.mkt.key
      · subst here
        have kept : (d.after.acctOrEmpty d.mkt.key).lamports = (d.c.acctOrEmpty d.mkt.key).lamports :=
          congrArg (·.lamports) record.2.1.2.1
        rw [kept]
        exact live _ (.inl old)
      have out : k ∉ [d.dest.key, d.vault.key] := fun token =>
        (noRecord _ _ (.inl (tokenSize k token).1)).1 old
      rw [apart k here out]
      exact live k (.inl old)
    · have old := (isPortfolio k).mp p
      rw [portfolio k (.inr old)]
      exact live k (.inr old)

/-! ### It works -/

open LeanSVM.Verify.ConstructiveChainAuto LeanSVM.Verify.ConstructiveAuto LeanSVM.Verify.ConstructivePdaTransferAuto
open LeanSVM.Verify.TxForward LeanSVM.Verify.TxCommitFrame LeanSVM.Verify.SplExitAuto LeanSVM.Verify.HandlerContract
open LeanSVM.Verify.VerifiedCpiHandler

/-- The payment succeeds after the market was written. -/
private theorem pays {pot : Pot} {d : Call pot} (allowed : d.Allowed) (ready : d.TokensReady)
    (S : LocalTxSetup d.c d.metas d.sg d.ix d.pid) (seven : d.metas.length = 7) {s : SvmState}
    {writes : List (Pubkey × Contract.Words)} {linked : List (List UInt8)} (none : linked = []) 
    {returns : (UInt64 → UInt8) → CpiInvocation → Option (List UInt8 × List UInt8)}
    {targets : List (Fin d.metas.length)} (only : targets = [⟨1, by omega⟩])
    (at_ : Handler.AtCall (canonical d.fits d.pid) targets writes defaultCpiHandler linked returns s) :
    accKey s (S.slots.slotPtr 6) = splTokenProgId ∧ ∃ done, CPI.tokenTransferCheckedSigned
      (S.slots.slotPtr 6) (S.slots.slotPtr 5) (S.slots.slotPtr 4) (S.slots.slotPtr 3)
      (S.slots.slotPtr 5) d.amount d.dex.before.decimals
      TAG_DEX_VAULT (AccountView.keyPtr (S.slots.slotPtr 0)) d.dex.before.vaultBump s = .ok () done := by
  have long (i : Nat) (h : i < 7) : i < d.metas.length := by omega
  subst only
  let dirty : List (Fin d.metas.length) := [⟨1, long 1 (by decide)⟩]
  have memory : MemStackOr S.slots.sPre s (dirtyData S.slots dirty) := by
    refine fun a h => at_.memory a fun h' => h (h'.imp id ?_)
    rintro ⟨i, mem, -, within⟩
    exact ⟨i, mem, S.nonDup i, within⟩
  obtain ⟨_, _, _, _, destW, vaultW, _, _, _, _, _, _, _, _, token, _⟩ := allowed
  obtain ⟨transfer, curve, derived⟩ := ready
  have I := pdaTransferInputs S (tok := ⟨6, long 6 (by decide)⟩) (src := ⟨5, long 5 (by decide)⟩)
    (mint := ⟨4, long 4 (by decide)⟩) (dst := ⟨3, long 3 (by decide)⟩) (auth := ⟨5, long 5 (by decide)⟩)
    (by simp) vaultW destW transfer token
  have J := transferInputs_after S (t := { S.slots.sPre with mem := s.mem, stackSp := s.stackSp }) I
    transfer.srcNonExec transfer.dstNonExec rfl (dirty := dirty) memory (by simp [dirty])
  have meta_ : SplTransport.TailMeta { S.slots.sPre with mem := s.mem, stackSp := s.stackSp } s :=
    ⟨at_.handler, at_.caller, at_.allocated, at_.privileges, at_.baseline, at_.linked.trans none, at_.lens,
      fun _ _ h => callerSlotConsistent_of_above h at_.lens fun _ _ => rfl⟩
  have same (a : Ptr) (n : UInt64) : AccMemUnchanged s { S.slots.sPre with mem := s.mem, stackSp := s.stackSp } a n :=
    fun _ _ => rfl
  have K := SplTransport.transfer_transport_core J meta_ rfl (same _ _) (same _ _) (same _ _) (same _ _) (same _ _)
  have seed : readPubkey s (AccountView.keyPtr (S.slots.slotPtr 0)) = d.dex.key :=
    ((S.slots.hdr_unchanged_of_inDirtyDataSlots memory (S.nonDup ⟨0, long 0 (by decide)⟩)).readPubkey
      (AccountHeaderTactic.bundle_hdr_spanValid S.slots (S.nonDup ⟨0, long 0 (by decide)⟩)) (off := ABI.accKeyOffset)
      (by decide)).symm.trans (S.facts 0 (long 0 (by decide))).key
  have auth : accKey s (S.slots.slotPtr 5) = d.vault.key :=
    key_after S memory (i := ⟨5, long 5 (by decide)⟩) (by simp [dirty])
  have room : MathSpecs.StackRoom s 449 := by
    unfold MathSpecs.StackRoom
    rw [at_.stack]
    decide
  obtain ⟨⟨⟩, u, e, -, -⟩ := tokenTransferCheckedSigned_succeeds_general (tag := TAG_DEX_VAULT)
    (bump := d.dex.before.vaultBump) K room (S.facts 0 (long 0 (by decide))).keySpan
    (at_.caller ▸ (rfl : (pubkeyToBytes d.pid).length = 32))
    (by rw [seed, at_.caller, auth]
        exact derived) (auth.symm ▸ curve)
  exact ⟨(key_after S memory (i := ⟨6, long 6 (by decide)⟩) (by simp [dirty])).trans token, u, e.run⟩

theorem works : Works := by
  intro pot d real allowed ready S
  have facts := allowed
  obtain ⟨seven, distinct, long, mktW, destW, vaultW, dex, market, dexIs, keyIs, signed, named, vaultIs, mintIs,
    token, destLives, vaultLives, positive, enough⟩ := facts
  have seven' : d.metas.length = 7 := seven
  have count : 7 ≤ d.metas.length := Nat.le_of_eq seven'.symm
  have unique : ((d.metas.take 7).map TxAccMeta.key).Nodup := by
    rw [List.take_of_length_le (Nat.le_of_eq seven')]
    exact distinct
  have specs : ∀ p ∈ (pot.handler d.c.slot).specs, p.2.Sat d.inputs p.1 := by
    have all : d.auth.signed ∧ IsRecord d.dex.old d.pid Rec.Dex.size Rec.Dex.marker ∧
        d.mkt.writable ∧ IsRecord d.mkt.old d.pid Rec.Market.size Rec.Market.marker := ⟨signed, dex, mktW, market⟩
    cases pot
    all_goals
      spec_facts [Pot.handler, Impl.PotPayout.insurance, Impl.PotPayout.buffer, withdraw, Rec.Market.account,
        Rec.Market.accountOf, Rec.Dex.account, Rec.Dex.accountOf]
      exact all
  have linked : Linked pot d.inputs :=
    ⟨dexIs, keyIs, named, mintIs.symm, vaultIs.symm, destLives, vaultLives, positive⟩
  have read := (read_iff pot d.c.slot d.inputs _).mpr ⟨rfl, linked⟩
  have computed := (compute_iff pot d.c.slot d.c.slot (seen pot d.inputs) _).mpr ⟨enough, rfl⟩
  obtain ⟨-, -, -, post, -, -, -, run, -⟩ := Handler.works pot.handler (safe pot _) (bounded pot _)
    (dupErr := PErr.aliasedAccounts)
    (Deployment.anyone d.pid (Handler.entry pot.handler getClockSlot PErr.aliasedAccounts) (fun _ => False)
      fun _ => False)
    (cpi := d.cpi) (linked := d.linked) (returns := d.returns)
    d.policy d.unlinked rfl (fun _ _ => .inl ⟨trivial, id⟩) d.fits count unique long specs
    (fun p hp => by
      have only : p = (PotPayout.dest, PotPayout.vault) := by
        cases pot <;> exact List.mem_singleton.mp hp
      subst only
      exact d.apart_of_distinct seven' distinct (by decide))
    read computed
    (fun s at_ => by
      rw [real.1] at at_
      obtain ⟨key, done, sent⟩ := pays allowed ready S seven' real.2 (by cases pot <;> rfl) at_
      have slot (i : Fin 7) : (trailingCursor (canonical d.fits d.pid) (prefixIndex 7 count) 7).slot i =
          S.slots.slotPtr i.val := rfl
      have named' : accKey s ((trailingCursor (canonical d.fits d.pid) (prefixIndex 7 count) 7).slot
          payment.tokProg) = splTokenProgId :=
        (congrArg (accKey s) (slot PotPayout.token)).trans key
      refine ⟨done, ?_⟩
      have run : payment.run (seen pot d.inputs) ((seen pot d.inputs).held - (seen pot d.inputs).amount)
          (trailingCursor (canonical d.fits d.pid) (prefixIndex 7 count) 7) s = .ok () done := by
        refine (SplTransferCall.run_token _ named').trans ?_
        dsimp only [SplTransferCall.send, payment]
        simp only [slot]
        exact sent
      cases pot <;> exact run)
  have entered : pot.entry ACC_MEM_LO d.start = .ok () post := by
    refine (congrFun (congrFun pot.entry_eq ACC_MEM_LO) d.start).trans ?_
    rw [exactly_run d.fits (show d.start.mem = _ from rfl) (show 7 < 2 ^ 64 by decide),
      ite_eq_right (by omega), ite_eq_right (by omega)]
    exact run
  exact ⟨post, entered⟩

theorem promises : Promises :=
  ⟨onlyIf, works, onlyThisPotPays, nothingElseChanges, tokensArrive, theMoneyIsThere, staysSane⟩

end Percolator.Core.Audit.PotPayout
