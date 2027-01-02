import Percolator.Core.Proofs.RealCall
import Percolator.Core.Proofs.TradeOp23Answered
import Percolator.Core.Proofs.TradeWithMatcherAnswers
import Percolator.Core.Proofs.TradeWithMatcherAsked
import Percolator.Matchers.Proofs.PropAmmQuote

/-!
# Issue #446: the premises of the sentences about a maker with the PropAMM hold together

The chain and the accounts are those of `TradeOp23Chain`, with a PropAMM context in the matcher's account. The matcher
is the real PropAMM (`RealCall`), half-spread 1% against a trading fee of 0.1%, and both orders are filled.
-/
set_option autoImplicit false

namespace Percolator.Core.Proofs.MakerIsSafe.Example
open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.OfferCall LeanSVM.Verify.VerifiedHandler
open LeanSVM.Verify.OfferCall.OfferCall
open Percolator Percolator.Core Percolator.Core.Audit Percolator.Core.Audit.Positions Percolator.Core.Proofs
open Percolator.Core.Audit.TradeText
open Percolator.Core.Audit.TradeOp23 (Call)
open Percolator.Core.Audit.TradeOp23.Example (accountsWith ctxWith marketKeys metas signers passed)
open Percolator.Core.Proofs.TradeExamples (key u64 pk blank order)
open Percolator.Core.Impl.TradeWithMatcher (call)
open Percolator.PropAmm (Audit.Quote)
open Percolator.Core.Proofs.KernelRecords Percolator.Core.Proofs.KernelRead

/-! ### The chain -/

/-- A PropAMM context: six requests answered, half-spread 100 bps, no impact, fill limit 5, markets 1 and 2, each with a
real price of 100 noted in slot 1 that serves for 60 slots. -/
def context : List UInt8 :=
  [0x4D, 0x52, 0x45, 0x54, 0, 0, 0, 0] ++ u64 6 ++ blank 128 ++ pk 33 ++ u64 100 ++ u64 0 ++ u64 5000000 ++
    [0, 2, 0, 0, 0, 0, 0, 0] ++ u64 1 ++ u64 2 ++ blank 48 ++ u64 60 ++ u64 100 ++ u64 0 ++ blank 288 ++
    u64 100000000 ++ u64 100000000 ++ blank 48 ++ u64 1 ++ u64 1 ++ blank 112

def chain : Chain := WitnessAuto.mkChain 1 (accountsWith context)

/-- The answer to request 7, as the calculation reads it: 2 of market A and 1 of market B, both at 101. -/
def quotes : List UInt8 := ctxWith 7 [101000000, 2000000, 101000000, 1000000]

/-- Only the quotes of this chain are read. -/
def answered : Chain := WitnessAuto.mkChain 1 (accountsWith quotes)

/-- Buy 2 of A for at most 102, buy 1 of B for at most 101 and only reduce. -/
def data : ByteArray := ⟨⟨[IxOp.tradeWithMatcher] ++ ([0, 1] ++ u64 2000000 ++ u64 102000000) ++
  ([1, 1] ++ u64 1000000 ++ u64 101000000) ++ (List.range 13).flatMap fun _ => order 0 0 0⟩⟩

def orders : List OrderLine := traded marketKeys data

/-- What Core asks for these orders (`request_is`), as numbers: the kernel reads it often. -/
def request : MatcherRequest where
  number := 7
  asks := [
    { takerBuys := true, oldPrice := false, makerSide := SIDE_LONG, makerContracts := 1000000, marketId := 1,
      qty := 2000000, mark := 100000000, bandBps := 500 },
    { takerBuys := true, oldPrice := false, makerSide := SIDE_FLAT, makerContracts := 0, marketId := 2,
      qty := 1000000, mark := 100000000, bandBps := 500 }]

deriving instance DecidableEq for MatcherAsk
deriving instance DecidableEq for MatcherRequest

deriving instance DecidableEq for OrderLine

theorem orders_two : orders =
    [⟨key 11, false, true, 2000000, 102000000⟩, ⟨key 12, true, true, 1000000, 101000000⟩] := by decide +kernel

theorem request_is : TradeOp23.request chain (key 51) (key 41) orders = request := by
  rw [orders_two]
  simp only [TradeOp23.request, List.map_cons, List.map_nil, TradeOp23.row]
  kernel_facts [TradeOp23.number, position, legsIn, contracts, Young, request, MatcherRequest.mk.injEq]

/-! ### What is always true holds -/

/-- `Sane` does not read an account that the program does not own, before or after. -/
theorem sane_frame {c c' : Chain} {pid dex x : Pubkey} (same : ∀ k, k ≠ x → c'.acctOrEmpty k = c.acctOrEmpty k)
    (was : (c.acctOrEmpty x).owner ≠ pid) (now : (c'.acctOrEmpty x).owner ≠ pid) (later : c.slot ≤ c'.slot)
    (sane : Sane c pid dex) : Sane c' pid dex := by
  have at_ : ∀ {k : Pubkey}, (c'.acctOrEmpty k).owner = pid → c'.acctOrEmpty k = c.acctOrEmpty k := fun h =>
    same _ fun is => now (is ▸ h)
  have market : ∀ {k}, MarketOf c' pid dex k → MarketOf c pid dex k ∧ marketAt c' k = marketAt c k := by
    intro k h
    have e := at_ h.1
    unfold MarketOf marketAt at h ⊢
    rw [e] at h ⊢
    exact ⟨h, rfl⟩
  have portfolio : ∀ {p}, PortfolioOf c' pid dex p → PortfolioOf c pid dex p ∧ c'.acctOrEmpty p = c.acctOrEmpty p := by
    intro p h
    have e := at_ h.1
    unfold PortfolioOf portfolioAt at h ⊢
    rw [e] at h
    exact ⟨h, e⟩
  obtain ⟨sums, records, limits, held⟩ := sane
  refine ⟨fun ps once all k isM => ?_, fun p is => ?_, fun k isM => ?_, fun k is => ?_⟩
  · have heldSame : ∀ f, heldIn c' ps k f = heldIn c ps k f := fun f => by
      unfold heldIn positions
      exact congrArg List.sum (List.map_congr_left fun p mem => by rw [(portfolio (all p mem)).2])
    have noHolder : ∀ s, withoutHolder c' ps k s = withoutHolder c ps k s := fun s => by
      unfold withoutHolder positions
      rw [(market isM).2]
      exact congrArg (fun l : List Rat => _ - l.sum)
        (List.map_congr_left fun p mem => by rw [(portfolio (all p mem)).2])
    have := sums ps once (fun p mem => (portfolio (all p mem)).1) k (market isM).1
    simpa only [heldSame, noHolder, (market isM).2] using this
  · obtain ⟨before, e⟩ := portfolio is
    have legs : positions c' p = positions c p := by
      unfold positions
      rw [e]
    obtain ⟨exact_, free, once, each⟩ := records p before
    rw [legs, e]
    refine ⟨exact_, free, once, fun l mem => ?_⟩
    obtain ⟨isM, rest⟩ := each l mem
    have e' : c'.acctOrEmpty l.market = c.acctOrEmpty l.market := same _ fun is => was (is ▸ isM.1)
    have there : MarketOf c' pid dex l.market ∧ marketAt c' l.market = marketAt c l.market := by
      unfold MarketOf at isM ⊢
      unfold marketAt
      rw [e']
      exact ⟨isM, rfl⟩
    rw [there.2]
    exact ⟨there.1, rest⟩
  · rw [(market isM).2]
    exact ⟨(limits k (market isM).1).1, UInt64.le_trans (limits k (market isM).1).2 later⟩
  · have e : c'.acctOrEmpty k = c.acctOrEmpty k := by
      rcases is with ⟨-, h⟩ | h | h
      · exact at_ h.1
      · exact at_ h.1
      · exact at_ h.1
    rw [e]
    refine held k ?_
    rcases is with ⟨d, h⟩ | h | h
    · refine .inl ⟨d, ?_⟩
      unfold DexOf at h ⊢
      rwa [e] at h
    · exact .inr (.inl (market h).1)
    · exact .inr (.inr (portfolio h).1)

/-- Only the matcher's account differs from the chain of `TradeOp23Chain`. -/
theorem same_accounts {k : Pubkey} (is : k ≠ key 41) :
    chain.acctOrEmpty k = TradeOp23.Example.chain.acctOrEmpty k := by
  have no : (key 41 == k) = false := beq_eq_false_iff_ne.mpr (Ne.symm is)
  have first : TradeOp23.Example.chain.accts k =
      (accountsWith TradeOp23.Example.old).find? fun a => a.key == k := rfl
  have then_ : chain.accts k = (accountsWith context).find? fun a => a.key == k := rfl
  have same : ((accountsWith TradeOp23.Example.old).find? fun a => a.key == k) =
      (accountsWith context).find? fun a => a.key == k := by
    simp only [accountsWith, List.cons_append, List.find?_cons, TradeOp23.Example.ctx, no]
  simp only [Chain.acctOrEmpty, first, then_, same]

theorem ctx_is : (chain.acctOrEmpty (key 41)).owner = key 40 ∧ (chain.acctOrEmpty (key 41)).lamports = 1 ∧
    (chain.acctOrEmpty (key 41)).data = ⟨⟨context⟩⟩ := by
  refine ⟨?_, ?_, rfl⟩
  all_goals decide +kernel

theorem sane : Sane chain (key 1) (key 10) :=
  sane_frame (fun _ => same_accounts) (by rw [TradeOp23.Example.ctx_before.1]; decide)
    (by rw [ctx_is.1]; decide) (UInt64.le_refl _) TradeOp23.Example.sane

/-! ### The PropAMM accepts the request of this call -/

def bytes : List UInt8 := request.bytes

/-- A quote on any chain. The chain is a variable here, so that nothing unfolds it. -/
def quoteOn (c : Chain) (data : List UInt8) (fits : AgaveTxBounds c (metasOf passed) [] ⟨data.toArray⟩)
    (opcode : 0 < (⟨data.toArray⟩ : ByteArray).size ∧ byteArrayRead ⟨data.toArray⟩ 0 = 2) : PropAmm.Audit.Quote where
  c := c
  pid := key 40
  sg := []
  ix := ⟨data.toArray⟩
  metas := metasOf passed
  cpi := defaultCpiHandler
  linked := []
  returns := fun _ _ => none
  enough := Nat.le_refl 3
  fits := fits
  opcode := opcode
  policy := defaultCpiHandler_satisfies_cpiPolicyNested (key 40)
  unlinked := unlinked_nil

theorem ran_on {c : Chain} {data : List UInt8} (fits : AgaveTxBounds c (metasOf passed) [] ⟨data.toArray⟩)
    (opcode : 0 < (⟨data.toArray⟩ : ByteArray).size ∧ byteArrayRead ⟨data.toArray⟩ 0 = 2)
    (ok : (quoteOn c data fits opcode).ok) :
    CalleeRan (key 40) PropAmm.entry data passed c (quoteOn c data fits opcode).committed := by
  obtain ⟨post, run, accepted⟩ := ok
  refine ⟨defaultCpiHandler, [], fun _ _ => none, [], ⟨data.toArray⟩, post,
    defaultCpiHandler_satisfies_cpiPolicyNested (key 40), unlinked_nil, rfl, fun k => ?_, fits, run, accepted, ?_⟩
  · simp only [List.not_mem_nil, false_iff, not_exists, passed, TradeOp23.Example.passed, List.mem_cons,
      Prod.mk.injEq, Bool.true_eq_false, and_false, or_false, not_false_eq_true, implies_true]
  · unfold Attempt.committed
    rw [Attempt.result_of_run _ run accepted]
    rfl

theorem quoteFits : AgaveTxBounds chain (metasOf passed) [] ⟨bytes.toArray⟩ :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩

theorem quoteCode : 0 < (⟨bytes.toArray⟩ : ByteArray).size ∧ byteArrayRead ⟨bytes.toArray⟩ 0 = 2 := by decide +kernel

def quote : PropAmm.Audit.Quote := quoteOn chain bytes quoteFits quoteCode

/-- Both markets have their noted price in this slot. -/
theorem noted (j : Nat) (h : j < 2) :
    PropAmm.Audit.Noted quote.context.old.data quote.now (quote.ask j).marketId 100000000 0 := by
  have one : j = 0 ∨ j = 1 := by omega
  refine ⟨j, ?_⟩
  unfold Percolator.Oracles.Audit.AdapterRead.Young
  rcases one with rfl | rfl
  all_goals decide +kernel

theorem quote_allowed : quote.Allowed := by
  unfold PropAmm.Audit.Quote.Allowed Attempt.Distinct PropAmm.Audit.IsContext IsRecord PropAmm.Audit.NeverOverflows
  have count : quote.count = 2 := by decide +kernel
  have rows : ∀ j < quote.count, quote.Answerable (quote.ask j) := by
    intro j small
    rw [count] at small
    have each : ∀ j < 2, (quote.ask j).oldPrice = 0 ∧ (quote.ask j).takerBuys ≤ 1 ∧ 0 < (quote.ask j).qty ∧
        0 < (quote.ask j).mark ∧ (quote.ask j).mark ≤ MAX_PRICE ∧ (quote.ask j).bandBps ≤ BPS_DEN := by
      decide +kernel
    have fits : ∀ j < 2, PropAmm.Audit.Quote.Fits (quote.ask j) (quote.price (quote.ask j) 100000000 0) := by
      unfold PropAmm.Audit.Quote.Fits
      decide +kernel
    obtain ⟨old, side, qty, mark, most, band⟩ := each j small
    exact ⟨old, side, qty, mark, most, band, 100000000, 0, noted j small, fits j small⟩
  exact ⟨rfl, by decide +kernel, by decide +kernel, rfl, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    rows⟩

theorem quote_ok : quote.ok := (PropAmm.Proofs.quoteExactlyWhenAllowed.2 quote).mpr quote_allowed

/-- The quote writes only its context, and there only data. -/
theorem quote_keeps :
    quote.committed.acctOrEmpty (key 41) = quote.context.new ∧
    quote.context.new.lamports = 1 ∧ quote.context.new.owner = key 40 ∧ quote.context.new.data.size = 776 ∧
    ∀ k, k ≠ key 41 → quote.committed.acctOrEmpty k = chain.acctOrEmpty k := by
  obtain ⟨-, data, only, -⟩ := PropAmm.Proofs.quoteEffect quote quote_ok
  obtain ⟨-, same, size⟩ := data
  have old : quote.context.old = chain.acctOrEmpty (key 41) := rfl
  have lamports : quote.context.new.lamports = 1 := by
    rw [same, old]
    exact ctx_is.2.1
  have after : quote.context.new = quote.committed.acctOrEmpty (key 41) :=
    quote.after_survivor quote_ok (show quote.context.new.lamports ≠ 0 by rw [lamports]; decide)
  refine ⟨after.symm, lamports, ?_, ?_, fun k no => only k ?_⟩
  · rw [same, old]
    exact ctx_is.1
  · rw [size, old, ctx_is.2.2]
    decide +kernel
  · exact fun mem => no (List.mem_singleton.mp mem)

theorem ran : CalleeRan (key 40) PropAmm.entry bytes passed chain quote.committed :=
  ran_on quoteFits quoteCode quote_ok

/-- The PropAMM, as the program that Core calls. -/
def real : RealCall where
  program := key 40
  entry := PropAmm.entry
  data := bytes
  accounts := passed
  start := chain
  left := quote.committed
  ran := ran
  kept := fun a mem => by
    by_cases is : a.1 = key 41
    · obtain ⟨now, lamports, owner, size, -⟩ := quote_keeps
      rw [is, now, ctx_is.1, ctx_is.2.1, ctx_is.2.2]
      exact ⟨owner, lamports, size.trans (by decide +kernel)⟩
    · rw [quote_keeps.2.2.2.2 a.1 is]
      exact ⟨rfl, rfl, rfl⟩
  small := by decide +kernel

/-! ### Core's call -/

noncomputable def trade : Call where
  c := chain
  pid := key 1
  sg := signers
  ix := data
  metas := metas
  cpi := real.cpi
  linked := [pubkeyToBytes (key 40)]
  returns := fun _ _ => none
  enough := by decide
  fits := ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩
  opcode := by decide +kernel
  policy := real.policy (show key 40 ≠ splTokenProgId by decide) (show key 40 ≠ systemProgId by decide)
    (show ∀ a ∈ passed, a.2.1 = true → (chain.acctOrEmpty a.1).owner ≠ key 1 by decide +kernel)
  unlinked := ⟨by decide +kernel, by decide +kernel⟩

theorem deployed : Deployed trade.matcher.key PropAmm.entry trade.cpi trade.linked := real.deployed

theorem orders_are : trade.orders = orders := by
  have keys : trade.keys = marketKeys := by decide +kernel
  unfold Call.orders
  rw [keys]
  rfl

/-- What the program reads on the chain `c`. -/
def reading (c : Chain) : Inputs (Fin 7) :=
  trailingInputs c metas signers data (key 1) (prefixIndex 7 (by decide : 7 ≤ metas.length)) 7

/-- The new data of the written accounts, from what is read before and after the call. -/
def written (x y : Inputs (Fin 7)) (slot : UInt64) : Option (List (Pubkey × ByteArray)) :=
  match TradeOp23.Example.beforeFast.1 x slot with
  | .error _ => none
  | .ok b => if b.read.seq = 6 then (TradeOp23.Example.afterFast.1 x y b).toOption else none

theorem written_is {x y : Inputs (Fin 7)} {slot : UInt64} (done : (written x y slot).isSome = true) :
    ∃ o b, OfferCall.before call x slot = .ok b ∧ b.read.seq = 6 ∧ OfferCall.after call x y b () = .ok o := by
  obtain ⟨o, some⟩ := Option.isSome_iff_exists.mp done
  unfold written at some
  rw [← TradeOp23.Example.beforeFast.2] at some
  cases first : OfferCall.before call x slot with
  | error _ =>
    rw [first] at some
    cases some
  | ok b =>
    rw [first] at some
    dsimp only at some
    split at some
    · next number =>
      rw [← TradeOp23.Example.afterFast.2] at some
      cases last : OfferCall.after call x y b () with
      | error _ =>
        rw [last] at some
        cases some
      | ok out => exact ⟨out, b, rfl, number, last⟩
    · cases some

/-- The calculation succeeds on the quotes of the PropAMM. -/
theorem calculated : ∃ o b, OfferCall.before call (reading chain) chain.slot = .ok b ∧ b.read.seq = 6 ∧
    OfferCall.after call (reading chain) (reading answered) b () = .ok o :=
  written_is (by decide +kernel)

/-! ### What the PropAMM leaves is what was calculated with -/

/-- The two quotes, and the unused places. -/
theorem quote_words (j : Nat) (h : j < 8) :
    byteArrayReadU64 quote.context.new.data (MatcherAnswerAt.price j) =
        byteArrayReadU64 ⟨⟨quotes⟩⟩ (MatcherAnswerAt.price j) ∧
      byteArrayReadU64 quote.context.new.data (MatcherAnswerAt.qty j) =
        byteArrayReadU64 ⟨⟨quotes⟩⟩ (MatcherAnswerAt.qty j) := by
  obtain ⟨⟨-, -, -, asked, rest, -⟩, -⟩ := PropAmm.Proofs.quoteEffect quote quote_ok
  have count : quote.count = 2 := by decide +kernel
  have computed : ∀ j < 2, quote.price (quote.ask j) 100000000 0 = (byteArrayReadU64 ⟨⟨quotes⟩⟩ (16 + 16 * j)).toNat ∧
      quote.filled (quote.ask j) = byteArrayReadU64 ⟨⟨quotes⟩⟩ (24 + 16 * j) := by decide +kernel
  have unused : ∀ j < 8, 2 ≤ j →
      byteArrayReadU64 quote.context.old.data (16 + 16 * j) = byteArrayReadU64 ⟨⟨quotes⟩⟩ (16 + 16 * j) ∧
      byteArrayReadU64 quote.context.old.data (24 + 16 * j) = byteArrayReadU64 ⟨⟨quotes⟩⟩ (24 + 16 * j) := by
    decide +kernel
  by_cases used : j < 2
  · obtain ⟨⟨real, age, found, price⟩, qty⟩ := asked j (count ▸ used)
    obtain ⟨rfl, rfl⟩ := PropAmm.Proofs.noted_unique (noted j used) found
    exact ⟨UInt64.toNat_inj.mp (price.trans (computed j used).1), qty.trans (computed j used).2⟩
  · have le : 2 ≤ j := Nat.le_of_not_lt used
    obtain ⟨price, qty⟩ := rest j h (count ▸ le)
    exact ⟨price.trans (unused j h le).1, qty.trans (unused j h le).2⟩

theorem step_same {y y' : Inputs (Fin 7)} (x : Inputs (Fin 7)) (d : OfferCall.Done _) (p : TrailEntry × Nat)
    (same : TradeAfter.answerAt call y d.used = TradeAfter.answerAt call y' d.used) :
    OfferCall.stepOne call x y () d p = OfferCall.stepOne call x y' () d p := by
  unfold OfferCall.OfferCall.stepOne
  unfold TradeAfter.answerAt at same
  simp only [same]

/-- A step of the calculation uses at most one quote. -/
theorem step_used {x y : Inputs (Fin 7)} {d d' : OfferCall.Done _} {p : TrailEntry × Nat}
    (run : OfferCall.stepOne call x y () d p = .ok d') : d'.used ≤ d.used + 1 := by
  generalize call = h at run
  unfold OfferCall.OfferCall.stepOne at run
  obtain ⟨e, i⟩ := p
  dsimp only at run
  split at run
  · cases run
    omega
  · simp only [Bind.bind, Except.bind, Pure.pure, Except.pure] at run
    repeat' split at run
    all_goals cases run
    all_goals exact Nat.le_refl _

/-- Two folds that agree while at most eight are used, each counted element using one. -/
theorem foldlM_same {α β : Type} (f g : β → α → Except UInt64 β) (used : β → Nat) (counts : α → Bool)
    (same : ∀ d p, counts p = true → used d < 8 → f d p = g d p)
    (skip : ∀ d p, counts p = false → f d p = .ok d ∧ g d p = .ok d)
    (grows : ∀ d p d', g d p = .ok d' → used d' ≤ used d + 1) (l : List α) (d : β)
    (room : used d + (l.filter counts).length ≤ 8) : l.foldlM f d = l.foldlM g d := by
  induction l generalizing d with
  | nil => rfl
  | cons p rest ih =>
    rw [List.foldlM_cons, List.foldlM_cons]
    cases counted : counts p with
    | true =>
      rw [List.filter_cons_of_pos counted, List.length_cons] at room
      rw [same d p counted (by omega)]
      cases run : g d p with
      | error _ => rfl
      | ok d' =>
        have := grows d p d' run
        exact ih d' (by omega)
    | false =>
      rw [List.filter_cons_of_neg (by rw [counted]; decide)] at room
      rw [(skip d p counted).1, (skip d p counted).2]
      exact ih d room

theorem step_skips {x z : Inputs (Fin 7)} {d : OfferCall.Done _} {p : TrailEntry × Nat}
    (no : call.traded x p.2 = false) : OfferCall.stepOne call x z () d p = .ok d := by
  unfold OfferCall.OfferCall.stepOne
  obtain ⟨e, i⟩ := p
  dsimp only at no ⊢
  rw [no]
  rfl

/-- The calculation reads only the quotes that it uses: two answers with the same eight quotes give the same. -/
theorem fold_same {x y y' : Inputs (Fin 7)}
    (agree : ∀ u < 8, TradeAfter.answerAt call y u = TradeAfter.answerAt call y' u) (l : List (TrailEntry × Nat))
    (d : OfferCall.Done _) (room : d.used + (l.filter fun p => call.traded x p.2).length ≤ 8) :
    l.foldlM (OfferCall.stepOne call x y ()) d = l.foldlM (OfferCall.stepOne call x y' ()) d :=
  foldlM_same _ _ (·.used) _ (fun d p _ few => step_same x d p (agree d.used few))
    (fun _ _ no => ⟨step_skips no, step_skips no⟩) (fun _ _ _ run => step_used run) l d room

theorem after_congr {x y y' : Inputs (Fin 7)}
    (agree : ∀ u < 8, TradeAfter.answerAt call y u = TradeAfter.answerAt call y' u)
    (b : OfferCall.Asked Impl.TradeRecords.Read Impl.TradeRecords.St)
    (room : (0 : Nat) + (x.rest.zipIdx.filter fun p => call.traded x p.2).length ≤ 8) :
    OfferCall.after call x y b () = OfferCall.after call x y' b () := by
  unfold OfferCall.OfferCall.after
  dsimp only
  rw [fold_same agree _ _ room]

/-- What the calculation reads after the call: the quotes of the PropAMM, or the ones computed with. -/
theorem after_same {c₂ : Chain} (left : (c₂.acctOrEmpty (key 41)).data = quote.context.new.data)
    (b : OfferCall.Asked Impl.TradeRecords.Read Impl.TradeRecords.St) :
    OfferCall.after call (reading chain) (reading c₂) b () =
      OfferCall.after call (reading chain) (reading answered) b () := by
  refine after_congr (fun u h => ?_) b (by decide +kernel)
  have new : ((reading c₂).acct 5).data = quote.context.new.data := left
  have computed : ((reading answered).acct 5).data = ⟨⟨quotes⟩⟩ := rfl
  rw [TradeWithMatcherDone.quote_of, TradeWithMatcherDone.quote_of, new, computed, (quote_words u h).1,
    (quote_words u h).2]

theorem ok : trade.ok := by
  obtain ⟨o, b, before, -, last⟩ := id calculated
  obtain ⟨o', b', before', number, last'⟩ := calculated
  have same : b = b' := Except.ok.inj (before.symm.trans before')
  subst same
  have sent : (call.callData b trade.c.slot).data.toList = bytes := by
    rw [TradeWithMatcherAsked.data_is trade sane (by decide) before, orders_are]
    exact congrArg MatcherRequest.bytes request_is
  refine TradeWithMatcherRuns.attempt_ok trade (by decide) (by decide +kernel) before (by decide) ?_ ?_
    fun c₂ after => ?_
  · intro a listed writes
    simp only [call, Impl.TradeWithMatcher.asks, List.mem_cons, List.not_mem_nil, or_false] at listed
    rcases listed with rfl | rfl | rfl
    · exact (by decide +kernel : (reading chain).writable 5 = true ∧ ((reading chain).acct 5).executable = false)
    · cases writes
    · cases writes
  · show Accepts real.cpi real.program (call.callData b trade.c.slot).data.toList real.accounts chain
    rw [sent]
    exact real.accepts (fun _ _ => rfl) rfl
  · rw [sent] at after
    have held := real.left_after (c₁ := chain) (fun _ _ => rfl) rfl after (a := (key 41, true, false))
      List.mem_cons_self rfl ctx_is.1
    have now : real.left.acctOrEmpty (key 41) = quote.context.new := quote_keeps.1
    rw [now] at held
    have data_ : (c₂.acctOrEmpty (key 41)).data = quote.context.new.data := by
      have list := congrArg (·.data) held
      simp only [CpiAccountSnapshot.of] at list
      exact ByteArray.ext (Array.toList_inj.mp list)
    have live : (c₂.acctOrEmpty (key 41)).lamports ≠ 0 := by
      have lamports := congrArg (·.lamports) held
      simp only [CpiAccountSnapshot.of] at lamports
      rw [lamports, quote_keeps.2.1]
      decide
    have good := PropAmm.Proofs.quoteGoodAnswer quote quote_ok
    have asked : quote.number = b.read.seq + 1 := by
      rw [number]
      decide +kernel
    rw [asked, ← data_] at good
    have passes := TradeWithMatcherAnswers.answer_works (y := reading c₂) (a := b.read) live
      (by exact (by decide +kernel : (reading chain).writable 5 = true))
      (show (c₂.acctOrEmpty (key 41)).data.size < 2 ^ 64 by
        rw [data_, quote_keeps.2.2.2.1]
        decide) good
    exact ⟨passes.1, passes.2, o, (after_same data_ b).trans last⟩

theorem happened : trade.Happened := ⟨ok, sane⟩

/-! ### The premises -/

theorem some_fill {taker maker : Pubkey} {os : List OrderLine} {answer : ByteArray} (one : 0 < os.length)
    (positive : 0 < byteArrayReadU64 answer (MatcherAnswerAt.qty 0)) :
    ∃ f ∈ TradeOp23.fillsAt taker maker os answer, 0 < f.qty :=
  ⟨_, List.mem_map_of_mem (a := (os[0], 0))
    (List.mem_zipIdx_iff_getElem?.mpr (List.getElem?_eq_getElem one)), UInt64.lt_iff_toNat_lt.mp positive⟩

/-- A trade through the real PropAMM that fills something, where every filled market has a fee that the half-spread
covers twice. So the premises of the four sentences (`MakerIsSafe.lean`) hold together. -/
theorem premises : ∃ t : Call, t.Happened ∧ Deployed t.matcher.key PropAmm.entry t.cpi t.linked ∧
    (∃ f ∈ t.fills, 0 < f.qty) ∧ ∀ f ∈ t.fills,
      2 * (f.m t.c).tradeFeeBps.toNat ≤ (PropAmm.Audit.view t.ctx.old.data).halfSpreadBps.toNat := by
  refine ⟨trade, happened, deployed, ?_, fun f mem => ?_⟩
  · have good := (TradeWithMatcherPage.onlyGoodAnswers trade happened).1
    have some_ : 0 < trade.orders.length := by
      rw [orders_are]
      decide +kernel
    obtain ⟨-, -, -, -, each⟩ := good
    obtain ⟨-, -, positive, -⟩ := each 0 some_
    exact some_fill some_ positive
  · change f ∈ TradeOp23.fillsAt trade.taker.key trade.maker.key trade.orders trade.ctx.new.data at mem
    obtain ⟨⟨o, j⟩, here, rfl⟩ := List.mem_map.mp mem
    have listed : o ∈ orders := orders_are ▸ List.fst_mem_of_mem_zipIdx here
    have facts : ∀ o ∈ orders,
        2 * (marketAt chain o.market).tradeFeeBps.toNat ≤
          (PropAmm.Audit.view (chain.acctOrEmpty (key 41)).data).halfSpreadBps.toNat := by
      rw [orders_two]
      simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
      kernel_facts
    exact facts o listed

end Percolator.Core.Proofs.MakerIsSafe.Example

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Core.Proofs.MakerIsSafe.Example."
