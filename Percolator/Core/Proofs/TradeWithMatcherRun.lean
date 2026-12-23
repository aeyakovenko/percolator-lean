import Percolator.Core.Audit.TradeOp23
import Percolator.Core.Proofs.TradeWithMatcher
import Percolator.Core.Proofs.TradeSignedDone
import Percolator.Core.Proofs.TradeAccepted
import Percolator.Core.Proofs.TradeWithMatcherAfter
import Percolator.Core.Proofs.TradeWithMatcherRead
import Percolator.Core.Proofs.TradePage
import Percolator.Core.Proofs.TradeCalls

/-!
# A successful Op 23: what the program saw and checked

`ran`: the parts of a successful call (first pass, the one call, the answer, second pass, writes). `onlyIf`: with
`Done`, every successful call was allowed (`Audit/TradeOp23.OnlyIf`).
-/
set_option autoImplicit false

namespace Percolator.Core.Proofs.TradeWithMatcherRun

open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.VerifiedHandler LeanSVM.Verify.DslArith
open LeanSVM.Verify.OfferCall (OfferCall maxOffers)
open LeanSVM.Verify.OfferCall.OfferCall (Replied)
open Percolator Percolator.Core Percolator.Core.Audit Percolator.Core.Audit.Positions
open Percolator.Core.Audit.TradeText
open Percolator.Core.Audit.TradeOp23 (Call)
open Percolator.Core.Impl.TradeWithMatcher (call)
open Percolator.Core.Proofs.TradeFolds (idAt ok_bind)
open Percolator.Core.Proofs.TradeRows (Good Rows)
open Percolator.Core.Proofs.TradeBefore (Checked before_ok)
open Percolator.Core.Proofs.TradeWithMatcherRead (Read read_ok)
open Percolator.Core.Proofs.TradeChain (FromChain Markets market_ok)

/-! ### The parts of the run -/

/-- The inputs of the call, as the handler reads them before it asks the matcher. -/
def seen (t : Call) (count : 7 ≤ t.metas.length) : Query.Inputs (Fin 7) :=
  trailingInputs t.c t.metas t.sg t.ix t.pid (prefixIndex 7 count) 7

/-- A successful call: `b` is what the first pass gave, `c₂` the chain that the matcher left, `out` what is written
after it. -/
theorem ran (t : Call) (ok : t.ok) : ∃ count : 7 ≤ t.metas.length, ∃ b c₂ out,
    let y := trailingInputs c₂ t.metas t.sg t.ix t.pid (prefixIndex 7 count) 7
    call.before (seen t count) t.c.slot = .ok b ∧ (seen t count).key 4 ≠ t.pid ∧
    (∃ made, t.calls = [made] ∧ made.Is ((seen t count).key 4) (call.callAccounts (seen t count))
      (call.callData b t.c.slot).data.toList) ∧
    AfterCall t.start.cpiHandler ((seen t count).key 4) (call.callData b t.c.slot).data.toList
      (call.callAccounts (seen t count)) t.c c₂ ∧
    (∀ p ∈ call.asks.answerSpecs, p.2.Sat y p.1) ∧ (call.asks.answer b.read).eval y = .ok () ∧
    call.after (seen t count) y b () = .ok out ∧ Replied t.c c₂ t.committed t.pid out := by
  obtain ⟨post, run⟩ := ok
  have committed : t.committed = commitIx t.c t.metas t.sg post := by
    unfold Attempt.committed
    rw [run]
  have calls : t.calls = post.cpiCalls := by
    unfold Attempt.calls
    rw [run]
  obtain ⟨count, b, c₂, g, out, before, other, made, after_, -, sat, answer, written, replied⟩ :=
    Percolator.Core.Impl.TradeWithMatcher.ran t.c t.committed t.metas t.sg t.ix t.pid t.calls t.start.cpiHandler t.fits
      (by decide) ⟨t.start, post, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, t.policy, t.unlinked, run,
        committed, calls.symm⟩
  cases g
  exact ⟨count, b, c₂, out, before, other, made, after_, sat, answer, written, replied⟩

/-! ### The accounts -/

theorem markets : Markets call 0 := ⟨rfl, rfl⟩

theorem dex_ok {c : Chain} {pid : Pubkey} {x : Query.Inputs (Fin 7)} (from_ : FromChain c x) (pidIs : x.pid = pid)
    {a : Impl.TradeRecords.Read} (r : Read x a) : DexOf c pid (x.key 0) := by
  have sat : Impl.TradeRecords.dexSpec.Sat x 0 := r.specs _ List.mem_cons_self
  have owner : (x.acct 0).owner = x.pid := sat.owner
  have marker : byteArrayReadU32 (x.acct 0).data 0 = Rec.Dex.marker := sat.tag 0 MAGIC_DEX rfl
  have size : (x.acct 0).data.size = Rec.Dex.size.toNat :=
    TradeSignedDone.size_is (from_.small.1 0) (sat.exactSize Rec.Dex.size rfl)
  rw [from_.acct 0, pidIs] at owner
  rw [from_.acct 0] at marker size
  exact ⟨owner, size, marker⟩

theorem portfolio_ok {c : Chain} {pid : Pubkey} {x : Query.Inputs (Fin 7)} (from_ : FromChain c x) (pidIs : x.pid = pid)
    {a : Impl.TradeRecords.Read} (r : Read x a) (i : Fin 7) (is : i = 1 ∨ i = 3) :
    PortfolioOf c pid (x.key 0) (x.key i) := by
  have sat : Impl.TradeRecords.portfolioSpec.Sat x i := by
    have one : (1, Impl.TradeRecords.portfolioSpec) ∈ call.reads.specs := List.mem_cons_of_mem _ List.mem_cons_self
    have three : (3, Impl.TradeRecords.portfolioSpec) ∈ call.reads.specs :=
      List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
    rcases is with h | h <;> rw [h]
    · exact r.specs _ one
    · exact r.specs _ three
  have owner : (x.acct i).owner = x.pid := sat.owner
  have marker : byteArrayReadU32 (x.acct i).data 0 = Rec.Portfolio.marker := sat.tag 0 MAGIC_PORTFOLIO rfl
  have dex : byteArrayReadPubkey (x.acct i).data Rec.Portfolio.dexOff.toNat = x.key 0 := by
    rcases is with h | h <;> rw [h]
    · exact r.dex.1
    · exact r.dex.2
  have size : (x.acct i).data.size = Rec.Portfolio.accountSize.toNat :=
    TradeSignedDone.size_is (from_.small.1 i) (sat.exactSize Rec.Portfolio.accountSize rfl)
  rw [from_.acct i, pidIs] at owner
  rw [from_.acct i] at marker size dex
  exact ⟨owner, size, marker, dex⟩

theorem rest_keys (t : Call) (count : 7 ≤ t.metas.length) : (seen t count).rest.map (·.key) = t.keys := by
  have all : (List.finRange t.metas.length).map (fun j => t.metas[j].key) = t.metas.map (·.key) := by
    refine List.ext_getElem (by simp) fun i _ _ => by simp
  have left : (seen t count).rest.map (·.key) = (t.metas.map (·.key)).drop 7 := by
    rw [← all, ← List.map_drop]
    change ((List.drop 7 (List.finRange t.metas.length)).map (trailingEntry t.c t.metas t.sg)).map (·.key) = _
    rw [List.map_map]
    rfl
  rw [left, ← List.map_drop]
  change _ = ((t.metas.drop 7).map fun m => t.accountAt m Rec.Market.readBytes).map (·.key)
  rw [List.map_map]
  rfl

/-- What the first pass has shown of the call. -/
structure Seen (t : Call) (x : Query.Inputs (Fin 7)) (b : OfferCall.Asked Impl.TradeRecords.Read
    Impl.TradeRecords.St) : Prop where
  from_ : FromChain t.c x
  checked : Checked call 1 3 true x t.c.slot b
  markets : ∀ e ∈ x.rest, e.dup = false ∧ e.writable = true ∧ MarketOf t.c t.pid t.dex.key e.key
  idIs : ∀ e ∈ x.rest, idAt e = (marketAt t.c e.key).marketId
  apart : (∀ k ∈ x.rest.map (·.key), ∀ l ∈ x.rest.map (·.key),
    (marketAt t.c k).marketId = (marketAt t.c l).marketId → k = l)
  records : PortfolioOf t.c t.pid t.dex.key t.taker.key ∧ PortfolioOf t.c t.pid t.dex.key t.maker.key
  read : Read x b.read

theorem seen_of (t : Call) (sane : Sane t.c t.pid t.dex.key) (count : 7 ≤ t.metas.length)
    {b : OfferCall.Asked Impl.TradeRecords.Read Impl.TradeRecords.St}
    (before : call.before (seen t count) t.c.slot = .ok b) : Seen t (seen t count) b := by
  have from_ : FromChain t.c (seen t count) := TradeChain.from_inputs t.pid t.fits count
  have keyDex : t.dex.key = (seen t count).key 0 := rfl
  have key1 : t.taker.key = (seen t count).key 1 := rfl
  have key3 : t.maker.key = (seen t count).key 3 := rfl
  obtain ⟨_, pre, -⟩ := (OfferCall.Join.before_iff ..).mp before
  have r0 : ∃ a, Read (seen t count) a := by
    obtain ⟨-, read⟩ := OfferCall.Join.preEval_ok call pre
    exact ⟨_, read_ok read⟩
  obtain ⟨a0, r0⟩ := r0
  have pa : PortfolioOf t.c t.pid t.dex.key t.taker.key := portfolio_ok from_ rfl r0 1 (.inl rfl)
  have pb : PortfolioOf t.c t.pid t.dex.key t.maker.key := portfolio_ok from_ rfl r0 3 (.inr rfl)
  have goodT : Good ((seen t count).acct 1).data := by
    rw [from_.acct 1]
    exact TradeBridge.good_of sane pa
  have goodM : Good ((seen t count).acct 3).data := by
    rw [from_.acct 3]
    exact TradeBridge.good_of sane pb
  have checked := before_ok TradeWithMatcherAfter.isLook ⟨rfl, rfl⟩ goodT goodM before
  have each : ∀ e ∈ (seen t count).rest,
      e.dup = false ∧ e.writable = true ∧ MarketOf t.c t.pid t.dex.key e.key := fun e he =>
    market_ok markets from_ he (checked.admitted e he)
  have apart := from_.apart fun e he => (each e he).1
  have idIs : ∀ e ∈ (seen t count).rest, idAt e = (marketAt t.c e.key).marketId := fun e he => by
    unfold marketAt
    rw [← from_.rest e he]
    rfl
  refine ⟨from_, checked, each, idIs, ?_, ⟨pa, pb⟩, read_ok checked.read⟩
  intro k hk l hl same
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp hk
  obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hl
  rw [← idIs e he, ← idIs f hf] at same
  have once : ((seen t count).rest.map idAt).Nodup :=
    checked.numbers.2.imp fun {u v} lt (same : u = v) => Nat.lt_irrefl u.toNat (by rwa [← same] at lt)
  exact congrArg TrailEntry.key (TradeSignedDone.same_entry once he hf same)

/-- Every market that `p` holds is passed. -/
theorem held_passed {t : Call} {x : Query.Inputs (Fin 7)} {b} (s : Seen t x b) (sane : Sane t.c t.pid t.dex.key)
    {p : Pubkey} {i : Fin 7} (is : p = t.taker.key ∧ i = 1 ∨ p = t.maker.key ∧ i = 3)
    (keys : x.key 1 = t.taker.key ∧ x.key 3 = t.maker.key) :
    ∀ l ∈ positions t.c p, l.market ∈ x.rest.map (·.key) := by
  intro l hl
  have at_ : x.acct i = t.c.acctOrEmpty p := by
    rw [s.from_.acct i]
    rcases is with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [keys.1]
    · rw [keys.2]
  obtain ⟨j, lt, leg, used⟩ := TradeBridge.mem_positions.mp hl
  rw [← at_] at leg
  have used : (positionIn (x.acct i).data j).active ≠ 0 := by rw [leg]; exact used
  have found : ∃ e ∈ x.rest, (positionIn (x.acct i).data j).marketId = idAt e ∧
      (positionIn (x.acct i).data j).market = e.key := by
    rcases is with ⟨-, rfl⟩ | ⟨-, rfl⟩
    · exact s.checked.first j lt used
    · exact s.checked.second j lt used
  obtain ⟨e, he, -, market⟩ := found
  rw [leg] at market
  exact List.mem_map.mpr ⟨e, he, market.symm⟩

theorem accounts_of (t : Call) (sane : Sane t.c t.pid t.dex.key) (count : 7 ≤ t.metas.length)
    {b : OfferCall.Asked Impl.TradeRecords.Read Impl.TradeRecords.St}
    (before : call.before (seen t count) t.c.slot = .ok b) (other : (seen t count).key 4 ≠ t.pid) : t.Accounts := by
  have s := seen_of t sane count before
  have r := s.read
  have keys := rest_keys t count
  have length : t.markets.length = (seen t count).rest.length := by
    have := congrArg List.length keys.symm
    change (t.markets.map (·.key)).length = _ at this
    rwa [List.length_map, List.length_map] at this
  have writable (i : Fin 7) (spec : AccountSpec (Fin 7)) (mem : (i, spec) ∈ call.reads.specs)
      (yes : spec.writable = true) : (seen t count).writable i = true := (r.specs _ mem).writable yes
  have one : (1, Impl.TradeRecords.portfolioSpec) ∈ call.reads.specs := List.mem_cons_of_mem _ List.mem_cons_self
  have three : (3, Impl.TradeRecords.portfolioSpec) ∈ call.reads.specs :=
    List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
  have five : ((5 : Fin 7), ({ writable := true, minSize := UInt64.ofNat MatcherAnswerAt.size } : AccountSpec (Fin 7)))
      ∈ call.reads.specs :=
    List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  refine ⟨r.apart, fun k mem => ?_, writable 1 _ one rfl, writable 3 _ three rfl, writable 5 _ five rfl,
    fun m mem => ?_, ?_, dex_ok s.from_ rfl r, s.records.1, s.records.2, ?signs, r.owners.1, r.owners.2,
    r.matcher.1, r.matcher.2.1, ?owner, ?lamports, ?size, other, r.notToken.1, r.notToken.2, r.sysvar, ?passed⟩
  · rw [← keys] at mem
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp mem
    obtain ⟨j, late, is⟩ := mem_trailingEntries he
    have fresh := (s.markets e he).1
    intro same
    rw [is] at fresh same
    refine of_decide_eq_false fresh (List.mem_map.mpr ⟨t.metas[2]'(by omega), ?_, same.symm⟩)
    exact List.mem_take_iff_getElem.mpr ⟨2, by omega, rfl⟩
  · obtain ⟨meta_, inMetas, rfl⟩ := List.mem_map.mp mem
    have : meta_.key ∈ t.keys := by
      change meta_.key ∈ (((t.metas.drop 7).map fun m => t.accountAt m Rec.Market.readBytes).map fun a => a.key)
      rw [List.map_map]
      exact List.mem_map_of_mem inMetas
    rw [← keys] at this
    obtain ⟨e, he, same⟩ := List.mem_map.mp this
    obtain ⟨j, -, is⟩ := mem_trailingEntries he
    have write := (s.markets e he).2.1
    rw [is] at write same
    change metaIsWritable t.metas meta_.key = true
    rw [← same]
    exact write
  · have data := s.checked.data
    change 1 + (seen t count).rest.length * 18 ≤ t.ix.size at data
    omega
  case signs =>
    have := r.signed
    change decide (t.takerOwner.key ∈ t.sg) = true at this
    change t.takerOwner.key ∈ t.sg
    exact of_decide_eq_true this
  case owner =>
    have := r.matcher.2.2.1
    rwa [s.from_.acct 5] at this
  case lamports =>
    have := r.matcher.2.2.2
    rwa [s.from_.acct 5] at this
  case size =>
    have := (r.specs _ five).minSize_le
    rw [s.from_.acct 5] at this
    exact this
  case passed =>
    refine ⟨?_, fun k mem => ?_, ?_, fun p mem l hl => ?_⟩
    · rw [← keys, List.length_map]
      exact s.checked.passed
    · rw [← keys] at mem
      obtain ⟨e, he, rfl⟩ := List.mem_map.mp mem
      exact ⟨(s.markets e he).2.2, s.idIs e he ▸ s.checked.numbers.1 e he⟩
    · rw [← keys, List.map_map]
      have : (seen t count).rest.map ((fun k => (marketAt t.c k).marketId.toNat) ∘ fun e => e.key) =
          ((seen t count).rest.map idAt).map UInt64.toNat := by
        rw [List.map_map]
        exact List.map_congr_left fun e he => congrArg UInt64.toNat (s.idIs e he).symm
      rw [this]
      exact List.pairwise_map.mpr s.checked.numbers.2
    · rw [← keys]
      rcases List.mem_cons.mp mem with rfl | mem
      · exact held_passed s sane (.inl ⟨rfl, rfl⟩) ⟨rfl, rfl⟩ l hl
      · rw [List.mem_singleton.mp mem] at hl
        exact held_passed s sane (.inr ⟨rfl, rfl⟩) ⟨rfl, rfl⟩ l hl

end Percolator.Core.Proofs.TradeWithMatcherRun

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Core.Proofs.TradeWithMatcherRun."
