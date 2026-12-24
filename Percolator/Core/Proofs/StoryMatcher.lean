import Percolator.Core.Proofs.FixedMatcher
import Percolator.Core.Proofs.OwnerOps
import Percolator.Core.Proofs.StoryNever
import Percolator.Core.Proofs.StoryRows
import Percolator.Core.Proofs.TradeOp23Chain
import Percolator.Core.Proofs.TradeWithMatcherPage
import Percolator.Core.Proofs.TradeWithMatcherRun

/-!
# A matcher trades for Bob

Sentence 6 of the page `Never` in the case where the owner does not sign. This is another end of the history: it leaves
it where the first market has its first price (`priced`). Bob names the account of a matcher (Op 22). Then Ann buys 1000
coins from him at 1.00 (Op 23): she signs, he does not, and the matcher names the price.
-/
set_option autoImplicit false

namespace Percolator.Core.Proofs.StoryMatcher

open LeanSVM LeanSVM.Verify LeanSVM.Verify.ConstructiveChainAuto LeanSVM.Verify.Query LeanSVM.Verify.OfferCall
open LeanSVM.Verify.OfferCall.OfferCall LeanSVM.Verify.VerifiedHandler
open Percolator Percolator.Core Percolator.Core.Audit Percolator.Core.Audit.Positions Percolator.Core.Audit.Never
open Percolator.Core.Proofs Percolator.Core.Proofs.Story Percolator.Core.Audit.OwnerOps
open Percolator.Core.Audit.Headline (OnlyItSigns)
open Percolator.Core.Impl.TradeWithMatcher (call)

/-! ### The stages -/

/-- Op 22: Bob names the matcher's account. -/
def named : World := { priced with bob := portfolioOf 29 [(72, 41), (104, 610000000)] }

/-- What the matcher writes: `MRET`, the number 1, the price 1.00 and 1000 coins. -/
def answered : World := { named with
    quotes := ⟨matcher, 10000000, words 144 [(0, 1413829197), (8, 1), (16, 1000000), (24, 1000000000)]⟩ }

/-- Op 23: the same positions as after the trade that both sign. -/
def matched : World := { answered with
    market := traded.market
    ann := traded.ann
    bob := portfolioOf 29 [(72, 41),
      (104, 109000000), (112, 500000000), (120, 500000000), (128, 600000000), (136, 513), (144, 1), (152, 18),
      (184, 1000000000), (192, 4611686008427387904), (208, 500000000), (216, 600000000), (224, 500000000)] }

theorem small_priced : Small priced := small_of (by decide +kernel)
theorem small_named : Small named := small_of (by decide +kernel)

/-! ### Op 22 -/

section Name
variable {w : World}

def nameMetas (who : Who) (matcherAccount : Pubkey) : List TxAccMeta :=
  [⟨who.place, true⟩, ⟨who.key, false⟩, ⟨matcherAccount, false⟩]

def nameCall (small : Small w) (who : Who) : Matcher :=
  Story.call w (nameMetas who quotes) [who.key] ⟨⟨[IxOp.setPortfolioMatcher]⟩⟩ (Nat.le_refl 3)
    ⟨show 0 < 1 by decide, rfl⟩ (setup small (show 3 ≤ MAX_TX_ACCOUNTS by decide) (show 1 ≤ _ by decide) (by
      cases who
      all_goals decide +kernel))

theorem name_step (small : Small w) (who : Who) (b : Body)
    (will : IsBody b Rec.Portfolio.accountSize Rec.Portfolio.marker)
    (like : b.owner = (w.of who).owner ∧ b.lamports = (w.of who).lamports ∧ b.lamports ≠ 0)
    (allowed : (nameCall small who).Allowed)
    (result : { Rec.Portfolio.readBytes (w.of who).data with matcherCtx := quotes } = Rec.Portfolio.readBytes b.data)
    (places : ∀ j < 8, positionIn (w.of who).data j = positionIn b.data j) :
    Leads w (nameMetas who quotes) [who.key] ⟨⟨[IxOp.setPortfolioMatcher]⟩⟩ (w.set who b) := by
  have ok := matcher_works _ allowed
  obtain ⟨record, same, data, isP, others_⟩ := matcher_effect _ ok
  have was : (nameCall small who).c.acctOrEmpty who.place = (w.of who).at_ who.place := holds (of_in who)
  refine leads [b.at_ who.place] ok others_ ?_ ?_ ?_ (set_others who b) fun a member => ?_
  · cases who
    all_goals rfl
  · cases who
    all_goals decide +kernel
  · cases who
    all_goals decide +kernel
  obtain rfl := List.mem_singleton.mp member
  refine ⟨set_in who b, data_now (o := w.of who) ok was data.2.1 like (portfolio_is isP will (record.trans ?_)
    fun j small => (same j small).trans ?_)⟩
  · exact (congrArg (fun a : ChainAcct => { Rec.Portfolio.readBytes a.data with matcherCtx := quotes }) was).trans
      result
  · exact (congrArg (fun a : ChainAcct => positionIn a.data j) was).trans (places j small)
end Name

theorem name_allowed : (nameCall small_priced .two).Allowed := by
  refine ⟨rfl, ?_, rfl, ?_, ?_, ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  all_goals decided

theorem named_record : { Rec.Portfolio.readBytes priced.bob.data with matcherCtx := quotes } =
    Rec.Portfolio.readBytes named.bob.data := by
  simp only [named]
  looked_up

theorem named_places : ∀ j < 8, positionIn priced.bob.data j = positionIn named.bob.data j := by
  simp only [named]
  looked_up

theorem to_named : Leads priced (nameMetas .two quotes) [bobKey] ⟨⟨[IxOp.setPortfolioMatcher]⟩⟩ named :=
  name_step small_priced .two named.bob ⟨by decide +kernel, by decide +kernel⟩ ⟨rfl, rfl, by decide⟩ name_allowed
    named_record named_places

/-! ### Op 23, for any world -/

section Matched
variable {w w' : World} {answer : List UInt8}

/-- The taker trades with the maker in the first market. -/
def metas (taker maker : Who) : List TxAccMeta :=
  [⟨dex, false⟩, ⟨taker.place, true⟩, ⟨taker.key, false⟩, ⟨maker.place, true⟩, ⟨matcher, false⟩, ⟨quotes, true⟩,
    ⟨DslIxSysvar.sysvarInstructionsId, false⟩, ⟨market, true⟩]

/-- The taker buys `units` for at most `limit` each. -/
def order (units limit : UInt64) : ByteArray :=
  ⟨⟨[IxOp.tradeWithMatcher, 0, 1] ++ u64ToLeBytes units ++ u64ToLeBytes limit⟩⟩

theorem once {taker maker : Who} (two : taker.place ≠ maker.place) :
    ((metas taker maker).map TxAccMeta.key).Nodup := by
  cases taker
  all_goals
    cases maker
    all_goals first
      | decide +kernel
      | exact absurd rfl two

theorem known (taker maker : Who) : ∀ m ∈ metas taker maker, m.isWritable = true → m.key ∈ keys := by
  cases taker
  all_goals
    cases maker
    all_goals decide +kernel

/-- What the matcher is given: its own account to write, the maker's portfolio and the sysvar to read. -/
def given (maker : Who) : List (Pubkey × Bool × Bool) :=
  [(quotes, true, false), (maker.place, false, false), (DslIxSysvar.sysvarInstructionsId, false, false)]

theorem only_read (maker : Who) : ∀ a ∈ (given maker).tail, a.2.1 = false ∧ a.2.2 = false := by
  cases maker
  all_goals decide

def matchedCall (small : Small w) (long : answer.length = 144) (taker maker : Who) (two : taker.place ≠ maker.place)
    (units limit : UInt64) : TradeOp23.Call where
  c := chain w
  pid := Story.program
  sg := [taker.key]
  ix := order units limit
  metas := metas taker maker
  cpi := calleeModel matcher (FixedMatcher.answer matcher answer)
  linked := []
  returns := fun _ _ => none
  enough := show 7 ≤ 8 by decide
  fits := (setup (metas := metas taker maker) small (show 8 ≤ MAX_TX_ACCOUNTS by decide) (show 19 ≤ _ by decide)
    (once two)).bounds
  opcode := ⟨show 0 < 19 by decide, rfl⟩
  policy := calleeModel_policy (FixedMatcher.own long) (by decide) (by decide) _
  unlinked := unlinked_nil

/-- What Core reads in the world `w`. -/
def reading (w : World) (taker maker : Who) (units limit : UInt64) : Inputs (Fin 7) :=
  trailingInputs (chain w) (metas taker maker) [taker.key] (order units limit) Story.program
    (prefixIndex 7 (show 7 ≤ (metas taker maker).length from (show 7 ≤ 8 by decide))) 7

/-- What Core writes, computed: in `w` it asks for the answer with the number 1, and `z` is what the matcher leaves. -/
def out (w z : World) (taker maker : Who) (units limit : UInt64) : Option (List (Pubkey × ByteArray)) :=
  match call.before (reading w taker maker units limit) w.slot with
  | .error _ => none
  | .ok b => if b.read.seq = 0 then
      (call.after (reading w taker maker units limit) (reading z taker maker units limit) b ()).toOption else none

theorem quotes_in : w.quotes.at_ quotes ∈ allAccounts w := by stands

theorem quotes_writable (taker maker : Who) (units limit : UInt64) :
    (reading w taker maker units limit).writable 5 = true := by
  cases taker
  all_goals
    cases maker
    all_goals rfl

/-- If the calculation of Core writes the new data of `moves`, the call is a step of the history. -/
theorem matched_step (small : Small w) (long : answer.length = 144) (taker maker : Who)
    (two : taker.place ≠ maker.place) (units limit : UInt64) (moves : List Move)
    (computed : out w { w with quotes := ⟨matcher, w.quotes.lamports, ⟨⟨answer⟩⟩⟩ } taker maker units limit =
      some (moves.map fun m => (m.key, m.new.data)))
    (mine : w.quotes.owner = matcher ∧ w.quotes.data.size = 144 ∧ w.quotes.lamports ≠ 0)
    (head : byteArrayReadU64 ⟨⟨answer⟩⟩ 0 = MAGIC_MRET.toUInt64 ∧ byteArrayReadU64 ⟨⟨answer⟩⟩ 8 = 1)
    (fine : ∀ m ∈ moves, m.Fine w) (apart : ∀ m ∈ moves, m.key ≠ quotes) (slot : w'.slot = w.slot)
    (kept : ∀ a ∈ allAccounts w', a ∈ allAccounts w ∨ a ∈ (Body.at_ ⟨matcher, w.quotes.lamports, ⟨⟨answer⟩⟩⟩ quotes ::
      moves.map fun m => m.new.at_ m.key))
    (new : ∀ a ∈ (Body.at_ ⟨matcher, w.quotes.lamports, ⟨⟨answer⟩⟩⟩ quotes :: moves.map fun m => m.new.at_ m.key),
      a ∈ allAccounts w') :
    let t := matchedCall small long taker maker two units limit
    t.ok ∧ t.committed = chain w' := by
  intro t
  let z : World := { w with quotes := ⟨matcher, w.quotes.lamports, ⟨⟨answer⟩⟩⟩ }
  have was : (chain w).acctOrEmpty quotes = w.quotes.at_ quotes := holds quotes_in
  have then_ : (chain z).acctOrEmpty quotes = z.quotes.at_ quotes := holds quotes_in
  have before_ : FixedMatcher.Before matcher quotes (chain w) := by
    unfold FixedMatcher.Before
    rw [was]
    exact ⟨mine.1, mine.2.1⟩
  unfold out at computed
  split at computed
  · cases computed
  next b before =>
  split at computed
  case isFalse => cases computed
  next number =>
  generalize last : call.after _ _ b () = result at computed
  cases result with
  | error _ => cases computed
  | ok written =>
    obtain rfl : written = _ := Option.some.inj computed
    -- whatever the matcher leaves, Core goes on
    have goes {bytes : List UInt8} {c₂ : Chain} (called : AfterCall (calleeModel matcher
        (FixedMatcher.answer matcher answer)) matcher bytes (given maker) (chain w) c₂) :
        let y := trailingInputs c₂ t.metas t.sg t.ix t.pid (prefixIndex 7 t.enough) 7
        (∀ p ∈ call.asks.answerSpecs, p.2.Sat y p.1) ∧ (call.asks.answer b.read).eval y = .ok () ∧
          call.after (reading w taker maker units limit) y b () = .ok (moves.map fun m => (m.key, m.new.data)) := by
      intro y
      obtain ⟨lamports, -, data⟩ := FixedMatcher.left long before_ called
      have acct : (y.acct 5) = c₂.acctOrEmpty quotes := rfl
      have passes := FixedMatcher.goes_on (y := y) (b := b) (quotes_writable (w := w) taker maker units limit) (by
        rw [acct, lamports, was]
        exact mine.2.2) (by
        rw [acct, data]
        exact long) (by
        rw [acct, data]
        exact head.1) (by
        rw [acct, data, number]
        exact head.2)
      refine ⟨passes.1, passes.2, (FixedMatcher.after_same ?_ b).trans last⟩
      change (c₂.acctOrEmpty quotes).data = ((chain z).acctOrEmpty quotes).data
      rw [data, then_]
      rfl
    have ok : t.ok := by
      refine TradeWithMatcherRuns.attempt_ok t t.enough (few_first 7 (once two)) before
        (show matcher ≠ Story.program by decide) ?_ ?_ fun c₂ called => ?_
      · intro a listed writes
        simp only [Impl.TradeWithMatcher.call, Impl.TradeWithMatcher.asks, List.mem_cons, List.not_mem_nil,
          or_false] at listed
        rcases listed with rfl | rfl | rfl
        · refine ⟨quotes_writable (w := w) taker maker units limit, ?_⟩
          change ((chain w).acctOrEmpty quotes).executable = false
          rw [was]
          rfl
        · cases writes
        · cases writes
      · exact FixedMatcher.accepts long before_ (fun a _ => Nat.le_trans (size_le small a.1) (by decide)) _
      · obtain ⟨sat, answers, same⟩ := goes called
        exact ⟨sat, answers, _, same⟩
    refine ⟨ok, ?_⟩
    obtain ⟨_, b', c₂, out', before', -, -, called, -, -, -, last', replied⟩ := TradeWithMatcherRun.ran t ok
    obtain rfl : b = b' := Except.ok.inj (before.symm.trans before')
    obtain rfl : _ = out' := Except.ok.inj ((goes called).2.2.symm.trans last')
    have others_ : ∀ k, k ≠ quotes → c₂.acctOrEmpty k = (chain w).acctOrEmpty k :=
      FixedMatcher.others_stay (only_read maker) called
    obtain ⟨lamports, owner, data⟩ := FixedMatcher.left long before_ called
    have keys_ : (moves.map fun m => (m.key, m.new.data)).map Prod.fst = moves.map (·.key) := by
      rw [List.map_map]
      rfl
    have quoted : t.committed.acctOrEmpty quotes = c₂.acctOrEmpty quotes := by
      refine replied.others quotes ?_ ?_
      · rw [keys_]
        intro mem
        obtain ⟨m, listed, is⟩ := List.mem_map.mp mem
        exact apart m listed is
      · rw [data]
        exact Nat.le_trans (Nat.le_of_eq (show answer.length = 144 from long))
          (Nat.le_trans (by decide) (Nat.le_add_left 10240 _))
    refine committed_changes t rfl ok (Body.at_ ⟨matcher, w.quotes.lamports, ⟨⟨answer⟩⟩⟩ quotes ::
      moves.map fun m => m.new.at_ m.key) ?_ slot ?_ kept fun a member => ⟨new a member, ?_⟩
    · intro k no
      rw [List.map_cons, List.map_map, List.mem_cons, not_or] at no
      have same : t.committed.acctOrEmpty k = (chain w).acctOrEmpty k := by
        refine (replied.others k (keys_ ▸ no.2) ?_).trans (others_ k no.1)
        rw [others_ k no.1]
        exact Nat.le_add_right _ _
      exact same
    · exact known taker maker
    · rcases List.mem_cons.mp member with rfl | moved
      · have kept_ := shell t quotes
        rw [show t.c.acctOrEmpty quotes = w.quotes.at_ quotes from was] at kept_
        refine same_account kept_.1 ?_ ?_ ?_ kept_.2
        · exact (congrArg ChainAcct.owner quoted).trans owner
        · exact (congrArg ChainAcct.lamports quoted).trans (lamports.trans
            (show _ = w.quotes.lamports from congrArg ChainAcct.lamports was))
        · exact (congrArg ChainAcct.data quoted).trans data
      · obtain ⟨m, mem, rfl⟩ := List.mem_map.mp moved
        obtain ⟨there, owner, lamports⟩ := fine m mem
        have before2 : c₂.acctOrEmpty m.key = m.old.at_ m.key := (others_ m.key (apart m mem)).trans (holds there)
        have listed : (m.key, m.new.data) ∈ moves.map fun m => (m.key, m.new.data) :=
          List.mem_map_of_mem (f := fun m : Move => (m.key, m.new.data)) mem
        cases found_ : c₂.accts m.key with
        | none =>
          have mine := replied.owned _ listed
          simp only [Chain.acctOrEmpty, found_] at mine
          exact absurd mine (show Pubkey.zero ≠ Story.program by decide)
        | some a =>
          have is : a = m.old.at_ m.key := by
            simp only [Chain.acctOrEmpty, found_] at before2
            exact before2
          have now := replied.written _ listed a found_
          change t.committed.acctOrEmpty m.key = _
          unfold Chain.acctOrEmpty
          rw [now, is]
          unfold Body.at_
          rw [owner, lamports]
end Matched

/-! ### Op 23: Ann buys from Bob's matcher -/

def moves : List Move :=
  [⟨market, named.market, matched.market⟩, ⟨ann, named.ann, matched.ann⟩, ⟨bob, named.bob, matched.bob⟩]

/-- The bytes that the matcher writes. -/
def answer : List UInt8 := answered.quotes.data.data.toList

theorem answer_long : answer.length = 144 := by decide +kernel

theorem computed : out named answered .one .two 1000000000 1010000 =
    some (moves.map fun m => (m.key, m.new.data)) := by
  apply computed_is
  unfold out
  simp only [TradeOp23.Example.beforeFast.2, TradeOp23.Example.afterFast.2]
  decide +kernel

theorem put_matched (w : World) (q m a b : Body) : Puts w { w with quotes := q, market := m, ann := a, bob := b }
    [q.at_ quotes, m.at_ market, a.at_ ann, b.at_ bob] := by
  constructor
  · others
  · intro a member
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    simp only [allAccounts, List.mem_cons, List.not_mem_nil, or_false]
    rcases member with h | h | h | h
    all_goals simp only [h, true_or, or_true]

def trade : TradeOp23.Call :=
  matchedCall small_named answer_long .one .two (by decide +kernel) 1000000000 1010000

theorem trade_does : trade.ok ∧ trade.committed = chain matched := by
  have p := put_matched named answered.quotes matched.market matched.ann matched.bob
  exact matched_step (w' := matched) small_named answer_long .one .two (by decide +kernel) 1000000000 1010000 moves
    computed ⟨rfl, by decide +kernel, by decide⟩ (by decide +kernel)
    (List.forall_mem_cons.mpr ⟨⟨market_in, rfl, rfl⟩, List.forall_mem_cons.mpr
      ⟨⟨of_in (w := named) .one, rfl, rfl⟩, List.forall_mem_singleton.mpr ⟨of_in (w := named) .two, rfl, rfl⟩⟩⟩)
    (by decide +kernel) rfl p.1 p.2

theorem to_matched : Leads named trade.metas [annKey] trade.ix matched :=
  ⟨trade.calls, step_of trade rfl rfl (by decide +kernel) trade_does.1 trade_does.2⟩

/-! ### The way -/

theorem way_named : Way withMarket named :=
  way_priced.step (fits_empty (by decide +kernel) (free_all free_annPaid free_bobPaid free_cleoPaid)) to_named

theorem named_bob : positions (chain named) bob = [] := by
  refine (positions_of named .two).trans ?_
  change ((List.range 8).map (positionIn named.bob.data)).filter (·.active ≠ 0) = []
  simp only [named]
  looked_up

theorem way_matched : Way withMarket matched :=
  way_named.step (fits_empty (by decide +kernel) (free_all free_annPaid named_bob free_cleoPaid)) to_matched

theorem named_reached : Reached Percolator.Core.program dep (chain named) :=
  reached (way_withMarket.trans way_named)

/-- Everything that the page of Op 23 says holds of this trade. -/
theorem happened : trade.Happened := by
  refine ⟨trade_does.1, (always named_reached).2.2.1 dex, ?_⟩
  unfold NotATokenProgram
  decide +kernel

theorem matched_bob : ∃ l ∈ positions (chain matched) bob, l.side ≠ SIDE_FLAT := by
  rw [show positions (chain matched) bob = _ from positions_of matched .two]
  simp only [matched]
  refine ⟨bobHeld, ?_, by decide⟩
  looked_up

/-- **6**, by a matcher: Bob holds more after a step of the history that only Ann signed. His portfolio named the
matcher's account, and the matcher was called. -/
theorem shown6 : let e := TxEntry.ours trade.metas [annKey] trade.ix trade.calls
    Next dep dex (chain named) e (chain matched) ∧ PortfolioOf (chain matched) Story.program dex bob ∧
    Grew (chain named) (chain matched) bob ∧ (portfolioNow (chain named) bob).owner ∉ [annKey] ∧
    Consented (chain named) bob e := by
  refine ⟨⟨named_reached, by decide +kernel, step_of trade rfl rfl (by decide +kernel) trade_does.1 trade_does.2⟩,
    by decide +kernel, ?_, by decide +kernel, (TradeWithMatcherPage.whatItDoes trade happened).2.2.1.consent.2⟩
  obtain ⟨l, member, side⟩ := matched_bob
  refine ⟨l, member, side, ?_⟩
  rw [named_bob]
  exact fun ⟨_, no, _⟩ => List.not_mem_nil no

/-- After the trade the vault of this DEX covers what the DEX owes, and it is not empty. -/
theorem covered : VaultCovers (chain matched) Story.program dex vault ∧ 0 < tokens (chain matched) vault := by
  have at_ : (dexAt (chain matched) dex).vaultPda = vault := by decide +kernel
  have covers := (always (reached (way_withMarket.trans way_matched))).2.2.2.2 dex (by decide +kernel)
  rw [at_] at covers
  exact ⟨covers onlyItSigns.1, by decide +kernel⟩

end Percolator.Core.Proofs.StoryMatcher

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Core.Proofs.StoryMatcher."
