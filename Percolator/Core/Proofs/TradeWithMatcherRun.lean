import Percolator.Core.Audit.TradeOp23
import Percolator.Core.Proofs.TradeWithMatcher
import Percolator.Core.Proofs.TradeSignedDone
import Percolator.Core.Proofs.TradeAccepted
import Percolator.Core.Proofs.TradeWithMatcherAfter
import Percolator.Core.Proofs.TradeWithMatcherRead
import Percolator.Core.Proofs.TradePage
import Percolator.Core.Proofs.TradeCalls
import Percolator.Core.Proofs.Program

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
    (∀ k, (t.c.acctOrEmpty k).owner = (seen t count).key 4 →
      (c₂.acctOrEmpty k).data.size ≤ (t.c.acctOrEmpty k).data.size + 10240) ∧
    (∀ p ∈ call.asks.answerSpecs, p.2.Sat y p.1) ∧ (call.asks.answer b.read).eval y = .ok () ∧
    call.after (seen t count) y b () = .ok out ∧ Replied t.c c₂ t.committed t.pid out := by
  obtain ⟨post, run, accepted⟩ := ok
  have committed : t.committed = commitIx t.c t.metas t.sg post := by
    unfold Attempt.committed
    rw [Attempt.result_of_run _ run accepted]
  have calls : t.calls = post.cpiCalls := by
    unfold Attempt.calls
    rw [Attempt.result_of_run _ run accepted]
  obtain ⟨count, b, c₂, g, out, before, other, made, after_, -, size, sat, answer, written, replied⟩ :=
    Percolator.Core.Impl.TradeWithMatcher.ran t.c t.committed t.metas t.sg t.ix t.pid t.calls t.start.cpiHandler t.fits
      (by decide) ⟨t.start, post, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, t.policy, t.unlinked,
        (t.at_start Percolator.Core.routes_tradeWithMatcher).symm.trans run,
        committed, calls.symm⟩
  cases g
  exact ⟨count, b, c₂, out, before, other, made, after_, size, sat, answer, written, replied⟩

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
theorem held_passed {t : Call} {x : Query.Inputs (Fin 7)} {b} (s : Seen t x b) (_sane : Sane t.c t.pid t.dex.key)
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

/-! ### The orders -/

theorem leg_of (x : Query.Inputs (Fin 7)) (i : Nat) : call.legOf x i =
    ⟨byteArrayRead x.ix (1 + 18 * i), byteArrayRead x.ix (1 + 18 * i + 1), byteArrayReadU64 x.ix (1 + 18 * i + 2),
      byteArrayReadU64 x.ix (1 + 18 * i + 10)⟩ := by
  have at_ : 1 + i * 18 = 1 + 18 * i := by rw [Nat.mul_comm]
  change Impl.TradeWithMatcher.order.eval (x.ix.extract (1 + i * 18) (1 + i * 18 + 18)) = _
  change Impl.TradeWithMatcher.Order.mk (byteArrayRead (x.ix.extract (1 + i * 18) (1 + i * 18 + 18)) 0)
    (byteArrayRead (x.ix.extract (1 + i * 18) (1 + i * 18 + 18)) 1)
    (byteArrayReadU64 (x.ix.extract (1 + i * 18) (1 + i * 18 + 18)) 2)
    (byteArrayReadU64 (x.ix.extract (1 + i * 18) (1 + i * 18 + 18)) 10) = _
  rw [PortfolioLegs.extract_byte (by omega), PortfolioLegs.extract_byte (by omega),
    PortfolioLegs.extract_u64 (by omega), PortfolioLegs.extract_u64 (by omega), at_, Nat.add_zero]

/-- The order of the passed market in place `p.2`. -/
def lineOf (x : Query.Inputs (Fin 7)) (p : TrailEntry × Nat) : OrderLine :=
  let o := call.legOf x p.2
  ⟨p.1.key, decide (o.onlyReduce ≠ 0), decide (o.buys ≠ 0), o.qty, o.limit⟩

theorem orders_are (t : Call) (count : 7 ≤ t.metas.length) :
    t.orders = ((seen t count).rest.zipIdx.filter fun p => call.traded (seen t count) p.2).map
      (lineOf (seen t count)) := by
  have data : t.ix = (seen t count).ix := rfl
  have lines : TradeText.orders t.keys t.ix = (seen t count).rest.zipIdx.map (lineOf (seen t count)) := by
    unfold TradeText.orders
    rw [← rest_keys t count, List.zipIdx_map, List.map_map]
    refine List.map_congr_left fun p _ => ?_
    unfold lineOf
    rw [leg_of, ← data]
    rfl
  have same : ((fun o : OrderLine => decide (o.qty ≠ 0)) ∘ lineOf (seen t count)) =
      fun p => call.traded (seen t count) p.2 := by
    funext p
    unfold OfferCall.OfferCall.traded lineOf
    change decide ((call.legOf (seen t count) p.2).qty ≠ 0) = ((call.legOf (seen t count) p.2).qty != 0)
    exact (Bool.eq_iff_iff).mpr (by simp)
  unfold TradeOp23.Call.orders traded
  rw [lines, List.filter_map, same]

theorem fills_markets (t : Call) : t.fills.map (·.market) = t.orders.map (·.market) := by
  unfold TradeOp23.Call.fills TradeOp23.fillsAt
  rw [List.map_map]
  exact TradeAfter.map_zipIdx (fun o : OrderLine => o.market) t.orders 0

/-- An offer is only made for an order with a limit. -/
theorem limit_some (x : Query.Inputs (Fin 7)) : ∀ (l : List (TrailEntry × Nat))
    (b b' : OfferCall.Asked Impl.TradeRecords.Read Impl.TradeRecords.St), l.foldlM (call.askOne x) b = .ok b' →
    ∀ p ∈ l, call.traded x p.2 = true → (call.legOf x p.2).limit ≠ 0
  | [], _, _, _, _, no, _ => absurd no List.not_mem_nil
  | q :: l, b, b', ok, p, mem, yes => by
    rw [List.foldlM_cons] at ok
    obtain ⟨b₁, one, more⟩ := ok_bind ok
    rcases List.mem_cons.mp mem with rfl | mem
    · unfold OfferCall.OfferCall.askOne at one
      obtain ⟨_, -, one⟩ := ok_bind one
      obtain ⟨_, -, one⟩ := ok_bind one
      obtain ⟨s, -, one⟩ := ok_bind one
      rw [ite_eq_left yes] at one
      obtain ⟨offer, made, -⟩ := ok_bind one
      change (Impl.TradeWithMatcher.offerCalc _ _ _ _ _ _).eval = .ok offer at made
      simp only [Impl.TradeWithMatcher.offerCalc, Scalar.eval_ok_bind, Scalar.eval_ok_require, bne_iff_ne] at made
      obtain ⟨_, limit, -⟩ := made
      exact limit
    · exact limit_some x l b₁ b' more p mem yes

/-! ### Eight places -/

/-- **Eight places are enough**: one for each market that is held or traded. -/
theorem eightPlaces {t : Call} {x : Query.Inputs (Fin 7)} {b} (s : Seen t x b) (sane : Sane t.c t.pid t.dex.key)
    {done : List TradeFolds.One} (markets : t.fills.map (·.market) = done.map (·.e.key))
    (inRest : ∀ z ∈ done, z.e ∈ x.rest) {p : Pubkey} {i : Fin 7} (is : PortfolioOf t.c t.pid t.dex.key p)
    (acct : x.acct i = t.c.acctOrEmpty p) (all : ∀ l ∈ positions t.c p, l.market ∈ x.rest.map (·.key))
    {T₁ : ByteArray} (new : TradeFolds.One → Impl.TradeFill.Position)
    (mid : Rows (x.acct i).data T₁ (done.map fun z => ⟨z.e.key, idAt z.e, some (new z)⟩)) :
    EightPlaces t.c p (t.fills.map (·.market)) := by
  unfold EightPlaces
  generalize isU : ((positions t.c p).map (·.market) ++ t.fills.map (·.market)).eraseDups = U
  let S : List UInt64 := (List.range 8).filterMap fun j =>
    if (positionIn T₁ j).active = 0 then none else some (positionIn T₁ j).marketId
  have short : S.length ≤ 8 := by
    refine Nat.le_trans (List.length_filterMap_le _ _) ?_
    rw [List.length_range]
    exact Nat.le_refl _
  have placed (id : UInt64) (j : Nat) (lt : j < 8) (used : (positionIn T₁ j).active ≠ 0)
      (is : (positionIn T₁ j).marketId = id) : id ∈ S :=
    List.mem_filterMap.mpr ⟨j, List.mem_range.mpr lt, by rw [ite_eq_right used, is]⟩
  have passed : ∀ k ∈ U, k ∈ x.rest.map (·.key) := fun k mem => by
    rw [← isU, List.mem_eraseDups, List.mem_append] at mem
    rcases mem with mem | mem
    · obtain ⟨l, hl, rfl⟩ := List.mem_map.mp mem
      exact all l hl
    · rw [markets] at mem
      obtain ⟨z, hz, rfl⟩ := List.mem_map.mp mem
      exact List.mem_map_of_mem (inRest z hz)
  have traded : ∀ z ∈ done, (marketAt t.c z.e.key).marketId ∈ S := fun z hz => by
    have here := mid.each ⟨z.e.key, idAt z.e, some (new z)⟩ (List.mem_map.mpr ⟨z, hz, rfl⟩)
    obtain ⟨j, lt, factor, at_⟩ : ∃ j < 8, ∃ factor,
        positionIn T₁ j = TradeRows.recordOf z.e.key (idAt z.e) (new z) factor := here
    rw [← s.idIs z.e (inRest z hz)]
    exact placed _ j lt (by rw [at_]; exact TradeRows.recordOf_used _ _ _ _) (by rw [at_]; rfl)
  have inside : ∀ k ∈ U, (marketAt t.c k).marketId ∈ S := fun k mem => by
    by_cases isTraded : k ∈ t.fills.map (·.market)
    · rw [markets] at isTraded
      obtain ⟨z, hz, rfl⟩ := List.mem_map.mp isTraded
      exact traded z hz
    · have inPassed := passed k mem
      rw [← isU, List.mem_eraseDups, List.mem_append] at mem
      obtain ⟨l, hl, market⟩ := List.mem_map.mp (mem.resolve_right isTraded)
      obtain ⟨j, lt, leg, used⟩ := TradeBridge.mem_positions.mp hl
      rw [← acct] at leg
      have named : l.marketId = (marketAt t.c k).marketId := by
        rw [← market]
        exact ((sane.2.1 p is).2.2.2 l hl).2.1
      have other : (positionIn (x.acct i).data j).marketId ∉
          (done.map fun z => (⟨z.e.key, idAt z.e, some (new z)⟩ : TradeRows.Row)).map (·.id) := by
        intro again
        rw [leg, named, List.map_map] at again
        obtain ⟨z, hz, same⟩ := List.mem_map.mp again
        have zKey := inRest z hz
        have same : (marketAt t.c z.e.key).marketId = (marketAt t.c k).marketId :=
          (s.idIs z.e zKey).symm.trans same
        have := s.apart _ (List.mem_map_of_mem zKey) k inPassed same
        refine isTraded ?_
        rw [markets]
        exact List.mem_map.mpr ⟨z, hz, this⟩
      have kept := mid.kept j lt (by rw [leg]; exact used) other
      exact placed _ j lt (by rw [kept, leg]; exact used) (by rw [kept, leg, named])
  have nodup : (U.map fun k => (marketAt t.c k).marketId).Nodup := by
    have U_ : U.Nodup := isU ▸ TradeSignedDone.nodup_dups _
    exact List.pairwise_map.mpr (List.Pairwise.imp_of_mem
      (fun hk hk' ne same => ne (s.apart _ (passed _ hk) _ (passed _ hk') same)) U_)
  have := TradeCalls.length_le_of_inside nodup fun id mem => by
    obtain ⟨k, hk, rfl⟩ := List.mem_map.mp mem
    exact inside k hk
  rw [List.length_map] at this
  exact Nat.le_trans this short

/-- Both portfolios have room for every market that is held or traded. -/
theorem places (t : Call) (sane : Sane t.c t.pid t.dex.key) (count : 7 ≤ t.metas.length)
    {b : OfferCall.Asked Impl.TradeRecords.Read Impl.TradeRecords.St} (s : Seen t (seen t count) b)
    {y : Query.Inputs (Fin 7)} {out} (after : call.after (seen t count) y b () = .ok out) :
    EightPlaces t.c t.taker.key (t.fills.map (·.market)) ∧
      EightPlaces t.c t.maker.key (t.fills.map (·.market)) := by
  have at1 : (seen t count).acct 1 = t.c.acctOrEmpty t.taker.key := s.from_.acct 1
  have at3 : (seen t count).acct 3 = t.c.acctOrEmpty t.maker.key := s.from_.acct 3
  have goodT : Good ((seen t count).acct 1).data := at1 ▸ TradeBridge.good_of sane s.records.1
  have goodM : Good ((seen t count).acct 3).data := at3 ▸ TradeBridge.good_of sane s.records.2
  unfold OfferCall.OfferCall.after at after
  simp only [TradeWithMatcherAfter.isTrade.taker, TradeWithMatcherAfter.isTrade.maker] at after
  obtain ⟨d, steps, -⟩ := ok_bind after
  have ids : ((seen t count).rest.zipIdx.map fun p => idAt p.1) = (seen t count).rest.map idAt :=
    TradeAfter.map_zipIdx ..
  have once : ((seen t count).rest.map idAt).Nodup :=
    s.checked.numbers.2.imp fun {u v} lt (same : u = v) => Nat.lt_irrefl u.toNat (by rwa [← same] at lt)
  obtain ⟨done, which, -, af⟩ := TradeFolds.steps_ok TradeWithMatcherAfter.isTrade goodT goodM (Rows.nil goodT)
    (Rows.nil goodM) (by rwa [ids]) (fun _ _ => ⟨List.not_mem_nil, List.not_mem_nil⟩) steps
  have rowsA := af.taker
  have rowsB := af.maker
  rw [List.nil_append] at rowsA rowsB
  have inRest : ∀ z ∈ done, z.e ∈ (seen t count).rest := fun z hz => by
    have : (z.e, z.i) ∈ (seen t count).rest.zipIdx.filter fun p => call.traded (seen t count) p.2 :=
      which ▸ List.mem_map_of_mem (f := fun z : TradeFolds.One => (z.e, z.i)) hz
    exact List.fst_mem_of_mem_zipIdx (List.mem_filter.mp this).1
  have markets : t.fills.map (·.market) = done.map (·.e.key) := by
    rw [fills_markets, orders_are t count, List.map_map]
    have : ((fun o : OrderLine => o.market) ∘ lineOf (seen t count)) = fun p => p.1.key := rfl
    rw [this, ← which, List.map_map]
    rfl
  have keys : (seen t count).key 1 = t.taker.key ∧ (seen t count).key 3 = t.maker.key := ⟨rfl, rfl⟩
  exact ⟨eightPlaces s sane markets inRest s.records.1 at1 (held_passed s sane (.inl ⟨rfl, rfl⟩) keys) _ rowsA,
    eightPlaces s sane markets inRest s.records.2 at3 (held_passed s sane (.inr ⟨rfl, rfl⟩) keys) _ rowsB⟩

/-! ### Every successful call was allowed -/

/-- `Audit/TradeOp23.OnlyIf`, from what the trade has been shown to be. -/
theorem onlyIf (t : Call) (h : t.Happened) (done : TradeDone.Done t.deal [t.ctx.key]) : t.Allowed := by
  obtain ⟨ok, sane⟩ := h
  obtain ⟨count, b, c₂, out, before, other, -, -, -, -, -, after, -⟩ := ran t ok
  have s := seen_of t sane count before
  have traded := orders_are t count
  have fills := fills_markets t
  have places := places t sane count s after
  have each : ∀ o ∈ t.orders, ∃ f ∈ t.fills, f.market = o.market := fun o mem => by
    have : o.market ∈ t.fills.map (·.market) := fills ▸ List.mem_map_of_mem mem
    obtain ⟨f, hf, same⟩ := List.mem_map.mp this
    exact ⟨f, hf, same⟩
  have few : t.orders.length ≤ 8 := by
    have := congrArg List.length fills
    rw [List.length_map, List.length_map] at this
    exact this ▸ done.few
  have fresh := done.fresh.1
  have maker := done.maker (List.cons_ne_nil _ _)
  change Fresh t.c t.taker.key (t.fills.map (·.market)) at fresh
  change Fresh t.c t.maker.key [] at maker
  rw [fills] at fresh places
  refine ⟨accounts_of t sane count before other, few, fun o mem => ?_, fresh, maker, places.1, places.2⟩
  refine ⟨?_, ?_⟩
  · rw [traded] at mem
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp mem
    obtain ⟨_, pre, -, -, -, -, fold, -⟩ := (OfferCall.Join.before_iff ..).mp before
    exact limit_some _ _ _ _ fold p (List.mem_filter.mp hp).1 (List.mem_filter.mp hp).2
  · obtain ⟨f, hf, same⟩ := each o mem
    have := (done.header f hf).market
    unfold Fill.m at this
    rwa [same] at this

/-! ### Consent -/

/-- The taker's owner signed; the maker's matcher account is named and its owner was called. -/
theorem signed (t : Call) (ok : t.ok) (sane : Sane t.c t.pid t.dex.key) :
    Signed t.deal (.ours t.metas t.sg t.ix t.calls) := by
  obtain ⟨count, b, c₂, out, before, other, ⟨made, calls, is⟩, -, -, -, -, -⟩ := ran t ok
  have allowed := accounts_of t sane count before other
  obtain ⟨-, -, -, -, -, -, -, -, -, -, signs, owner, -, ctxIs, ctxSet, ctxOwner, -⟩ := allowed
  have now (p : Pubkey) : (portfolioAt t.c p) = Rec.Portfolio.readBytes (t.c.acctOrEmpty p).data := rfl
  refine ⟨⟨?_, ?_⟩, t.metas, t.sg, t.ix, t.calls, rfl, ⟨t.metas[1]'(by omega), List.getElem_mem _, rfl⟩,
    ⟨t.metas[3]'(by omega), List.getElem_mem _, rfl⟩⟩
  · refine ⟨t.metas, t.sg, t.ix, t.calls, rfl, .inl ?_⟩
    change (portfolioAt t.c t.taker.key).owner ∈ t.sg
    rw [show (portfolioAt t.c t.taker.key).owner = t.takerOwner.key from owner]
    exact signs
  · refine ⟨t.metas, t.sg, t.ix, t.calls, rfl, .inr ?_⟩
    change (portfolioAt t.c t.maker.key).matcherCtx ≠ Pubkey.zero ∧
      ∃ call ∈ t.calls, (∃ writable signer, call.hasAccount (portfolioAt t.c t.maker.key).matcherCtx writable
        signer) ∧ call.programIs (t.c.acctOrEmpty (portfolioAt t.c t.maker.key).matcherCtx).owner
    have ctx : (portfolioAt t.c t.maker.key).matcherCtx = t.ctx.key := ctxIs
    rw [ctx]
    refine ⟨ctxSet, made, by rw [calls]; exact List.mem_cons_self, ⟨true, false, ?_⟩, ?_⟩
    · unfold CpiCall.hasAccount
      rw [is.2.1]
      exact List.mem_map.mpr ⟨(t.ctx.key, true, false), List.mem_cons_self, rfl⟩
    · have program := is.1
      change made.programIs ((seen t count).key 4) at program
      change made.programIs (t.c.acctOrEmpty t.ctx.key).owner
      change (t.c.acctOrEmpty t.ctx.key).owner = (seen t count).key 4 at ctxOwner
      rwa [ctxOwner]

end Percolator.Core.Proofs.TradeWithMatcherRun

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Core.Proofs.TradeWithMatcherRun."
