import LeanSVM.Verify.HandlerMeets
import LeanSVM.Verify.DslArith
import LeanSVM.Verify.QueryUpdate
import LeanSVM.Verify.TransactionHandlerWorks
import LeanSVM.Verify.TransactionHandlerTransfer
import LeanSVM.Verify.ExactAccounts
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

theorem did {pot : Pot} (d : Call pot) (real : d.RealToken) (ok : d.ok) : Did pot d d.inputs := by
  obtain ⟨post, run⟩ := ok
  have run' := (congrFun (congrFun pot.entry_eq ACC_MEM_LO) d.start).symm.trans run
  have mem : d.start.mem = (serializeTx d.c d.metas d.sg d.ix d.pid).mem := rfl
  obtain ⟨count, inner⟩ := exactly_ok d.fits mem run' (by decide)
  have committed : d.committed = commitIx d.c d.metas d.sg post := by
    unfold Attempt.committed
    rw [run]
  have calls : d.calls = post.cpiCalls := by
    unfold Attempt.calls
    rw [run]
  have ran : RanWith defaultCpiHandler (Handler.entry pot.handler getClockSlot PErr.aliasedAccounts) d.c d.metas d.sg
      d.ix d.pid d.committed d.calls :=
    ⟨d.start, post, real, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, d.policy, d.unlinked, inner, committed,
      calls.symm⟩
  have long := (Handler.ran_from pot.handler (safe pot _) (bounded pot _) d.fits mem rfl rfl rfl inner).choose_spec
  obtain ⟨_, _, _, _, _, long, -⟩ := long
  obtain ⟨n, v, new, saw, sat, read, computed, _, done⟩ := Handler.ran_transfer_classic
    pot.handler (safe pot _) (bounded pot _) (spl := payment) (when_ := fun _ _ _ => true)
    (fun _ _ _ _ => by cases pot <;> rfl) d.fits ran (by decide)
    (fun i => by cases pot <;> exact ⟨show PotPayout.mkt ≠ PotPayout.vault by decide,
      show PotPayout.mkt ≠ PotPayout.dest by decide⟩)
  obtain ⟨rfl, linked⟩ := (read_iff pot _ _ _).mp read
  obtain ⟨enough, rfl⟩ := (compute_iff pot _ _ _ _).mp computed
  obtain ⟨classic, called, -, paid, wrote⟩ := done
  have distinct : d.Distinct := by
    have parsed := (VerifiedHandler2.prefixTrailing_of_ok PErr.aliasedAccounts d.fits mem (show 7 < 2 ^ 64 by decide)
      (by unfold Handler.entry at inner; exact inner)).choose_spec.unique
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

theorem onlyIf : OnlyIf := by
  intro pot d real ok
  have p := did d real ok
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
  intro pot d real ok
  have p := did d real ok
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
  intro pot d real ok
  have p := did d real ok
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
  intro pot d real ok funded
  have p := did d real ok
  have paid := p.paid
  have mintIs := p.linked.mintIs
  rw [← p.same] at mintIs
  rw [← p.same, ← p.same, ← p.same, ← mintIs] at paid
  exact d.transferredFunded ok paid funded

end Percolator.Core.Audit.PotPayout
