import Percolator.Core.Proofs.TradeOp23Chain
import Percolator.Core.Proofs.TradeOp11Example
import Percolator.Core.Proofs.TradeWithMatcherRun

/-!
# Op 23: the sentences are about something

The one call of `TradeOp23Chain`, with a matcher that is given as a `calleeModel`, succeeds on a chain where
what is always true holds, and shows each sentence of `PromisesNV`.
-/
set_option autoImplicit false

namespace Percolator.Core.Audit.TradeOp23.Example
open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.VerifiedHandler
open LeanSVM.Verify.ConstructiveChainAuto LeanSVM.Verify.ConstructiveAuto
open Percolator Percolator.Core Percolator.Core.Audit Percolator.Core.Audit.Positions
open Percolator.Core.Audit.TradeOp11.Example
open Percolator.Core.Audit.TradeText
open LeanSVM.Verify.OfferCall LeanSVM.Verify.OfferCall.OfferCall Percolator.Core.Proofs.KernelPut
open Percolator.Core.Impl.TradeWithMatcher (call)

/-! ### What the matcher does -/

theorem ans_length : ans.length = 144 := by decide +kernel

theorem quote_own : OnlyOwnData mm quote := by
  intro mem inv mem' answered x free
  unfold quote at answered
  split at answered
  · next one two three infos =>
    split at answered
    · next asked =>
      cases answered
      refine ite_eq_right fun inside => ?_
      rw [ans_length] at inside
      refine free one (infos ▸ List.mem_cons_self) asked.1 asked.2.1 ⟨inside.1, ?_⟩
      rw [asked.2.2]
      exact inside.2
    · cases answered
  · cases answered

abbrev given3 : List (Pubkey × Bool × Bool) := [(key 41, true, false), (key 21, false, false), (instr, false, false)]

theorem quotes {data : List UInt8} {mem : UInt64 → UInt8} {inv : CpiInvocation}
    (shown : Presents mem inv mm data given3 chain23) :
    ∃ ctx two three, inv.infos = [ctx, two, three] ∧ ctx.dataLen = 144 ∧
      cpiSnapshot mem ctx = CpiAccountSnapshot.of (chain23.acctOrEmpty (key 41)) ∧
      quote mem inv = some (overwrite mem ctx.dataPtr ans) := by
  have infos : inv.infos.map (cpiSnapshot mem) = given3.map fun a => CpiAccountSnapshot.of (chain23.acctOrEmpty a.1) :=
    shown.infos
  obtain ⟨ctx, rest, one, is, more⟩ := List.map_eq_cons_iff.mp infos
  obtain ⟨two, rest, next, -, more⟩ := List.map_eq_cons_iff.mp more
  obtain ⟨three, rest, last, -, more⟩ := List.map_eq_cons_iff.mp more
  have nil := List.map_eq_nil_iff.mp more
  subst nil last next
  have owned : (chain23.acctOrEmpty (key 41)).owner = mm := by decide +kernel
  have room : (chain23.acctOrEmpty (key 41)).data.size = 144 := by decide +kernel
  have size : ctx.dataLen = 144 := by
    have held := congrArg (fun s : CpiAccountSnapshot => s.data.length) is
    change (memReadBytes mem ctx.dataPtr ctx.dataLen.toNat).length =
      (chain23.acctOrEmpty (key 41)).data.data.toList.length at held
    rw [Overwrite.length_bytes, Array.length_toList] at held
    exact UInt64.toNat_inj.mp (held.trans room)
  have writes : cpiMetaAllowsWrite mem inv ctx = true :=
    cpiCalleeIsWritable_implies_cpiMetaAllowsWrite mem inv 0 ctx
      ((shown.privileges 0 (key 41, true, false) ctx rfl (by
        rw [one]
        rfl)).1 rfl)
  have mine : memReadBytes mem ctx.ownerPtr 32 = pubkeyToBytes mm :=
    (congrArg CpiAccountSnapshot.owner is).trans (congrArg pubkeyToBytes owned)
  refine ⟨ctx, two, three, one, size, is, ?_⟩
  unfold quote
  rw [one]
  exact ite_eq_left ⟨writes, mine, size⟩

/-- On every chain that the call can leave, the matcher's account holds the answer, and the accounts that were not
passed writable are as before. -/
theorem answered {c₂ : Chain} {data : List UInt8}
    (after : AfterCall (calleeModel mm quote) mm data given3 chain23 c₂) :
    (c₂.acctOrEmpty (key 41)).data = ⟨ans.toArray⟩ ∧ (c₂.acctOrEmpty (key 41)).lamports ≠ 0 ∧
      ∀ k, k ≠ key 41 → c₂.acctOrEmpty k = chain23.acctOrEmpty k := by
  obtain ⟨mem, inv, mem', shown, ran, others, left⟩ := after
  obtain ⟨ctx, two, three, one, size, is, sold⟩ := quotes shown
  have now : mem' = overwrite mem ctx.dataPtr ans := by
    unfold calleeModel at ran
    rw [ite_eq_left shown.program, sold] at ran
    exact (congrArg Prod.snd ran).symm
  subst now
  have owned : (chain23.acctOrEmpty (key 41)).owner = mm := by decide +kernel
  have new := overwritten_account (i := 0) (a := (key 41, true, false)) shown left rfl (by
    rw [one]
    rfl) rfl owned (by
    rw [size, ans_length]
    rfl) is
  have held : (chain23.acctOrEmpty (key 41)).lamports ≠ 0 := by decide +kernel
  refine ⟨new.2.2, fun none => held (new.1.symm.trans none), fun k no => others k fun signer mem => ?_⟩
  simp only [given3, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at mem
  rcases mem with ⟨is, -⟩ | ⟨-, no', -⟩ | ⟨-, no', -⟩
  · exact no is
  · cases no'
  · cases no'

/-! ### The call succeeds -/

theorem answer_same (a : Impl.TradeWithMatcher.Read) (y z : Inputs (Fin 7)) (same : (y.acct 5).data = (z.acct 5).data) :
    (call.asks.answer a).eval y = (call.asks.answer a).eval z := by
  delta call Impl.TradeWithMatcher.asks
  simp only [Bind.bind, Query.bind, Query.word, Query.check, same]

theorem after_same (x y z : Inputs (Fin 7)) (same : (y.acct 5).data = (z.acct 5).data) (b) (g : Unit) :
    OfferCall.after call x y b g = OfferCall.after call x z b g := by
  have step : OfferCall.stepOne call x y g = OfferCall.stepOne call x z g := by
    funext d p
    have same' : (y.acct call.asks.answers).data = (z.acct call.asks.answers).data := same
    simp only [OfferCall.stepOne, same']
  simp only [OfferCall.after, step]

def trade23 : Call where
  c := chain23
  pid := key 1
  sg := signers23
  ix := data23
  metas := metas23
  cpi := calleeModel mm quote
  linked := []
  returns := fun _ _ => none
  enough := by decide
  fits := ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩
  opcode := by decide +kernel
  policy := calleeModel_policy quote_own (by decide) (by decide) _
  unlinked := unlinked_nil

theorem count23 : 7 ≤ trade23.metas.length := by decide

/-- What the program reads after the call is what `written23` reads. -/
theorem seen_after {c₂ : Chain} {data : List UInt8}
    (after : AfterCall (calleeModel mm quote) mm data given3 chain23 c₂) :
    ((trailingInputs c₂ metas23 signers23 data23 (key 1) (prefixIndex 7 count23) 7).acct 5).data =
      ((inputs23 answeredChain).acct 5).data := by
  have new : ((inputs23 answeredChain).acct 5).data = ⟨ans.toArray⟩ := by
    change (answeredChain.acctOrEmpty (key 41)).data = _
    decide +kernel
  rw [new]
  exact (answered after).1

theorem ok : trade23.ok := by
  obtain ⟨b, o, before, sold, written, -⟩ := checked
  suffices run : ∃ post, LeanSVM.Verify.OfferCall.main call Impl.TradeWithMatcher.askLoop
      Impl.TradeWithMatcher.stepLoop Impl.TradeWithMatcher.topLoop
      (fun slot data len => Impl.TradeWithMatcher.callQuoter (slot 4) (slot 5) (slot 3) (slot 6) data len) 944
      LeanSVM.getClockSlot ACC_MEM_LO
      (Handler.start chain23 metas23 signers23 data23 (key 1) (calleeModel mm quote) [] (fun _ _ => none)) =
        .ok () post by
    obtain ⟨post, run⟩ := run
    exact ⟨post, (congrFun (congrFun Impl.TradeWithMatcher.entry_is _) _).trans run⟩
  have program : (inputs23 chain23).key 4 = mm := by decide +kernel
  have given : call.callAccounts (inputs23 chain23) = given3 := by decide +kernel
  refine Percolator.Core.Proofs.TradeMatcherRuns.main_ok call Impl.TradeWithMatcher.compiled (calleeModel mm quote) []
    (fun _ _ => none) unlinked_nil trade23.fits count23 (by decide +kernel) (by decide +kernel) (b := b) before
    ?_ (by decide +kernel) ?_ ?_
  · change (inputs23 chain23).key 4 ≠ key 1
    rw [program]
    decide
  · change Accepts (calleeModel mm quote) ((inputs23 chain23).key 4) (call.callData b chain23.slot).data.toList
      (call.callAccounts (inputs23 chain23)) chain23
    rw [program, given]
    refine calleeModel_accepts quote_own (by decide +kernel) fun mem inv shown => ?_
    obtain ⟨_, _, _, -, -, -, sold'⟩ := quotes shown
    exact ⟨_, sold'⟩
  · intro c₂ after
    change AfterCall (calleeModel mm quote) ((inputs23 chain23).key 4) (call.callData b chain23.slot).data.toList
      (call.callAccounts (inputs23 chain23)) chain23 c₂ at after
    rw [program, given] at after
    have same := seen_after after
    refine ⟨fun p mem => ?_, (), o, ?_, ?_⟩
    · have one : p = (5, { writable := true, minSize := UInt64.ofNat MatcherAnswerAt.size }) :=
        List.mem_singleton.mp mem
      subst one
      have size : ((trailingInputs c₂ metas23 signers23 data23 (key 1) (prefixIndex 7 count23) 7).acct 5).data.size =
          144 := by
        rw [same]
        change (answeredChain.acctOrEmpty (key 41)).data.size = 144
        decide +kernel
      refine ⟨fun _ => ?_, fun h => absurd h Bool.false_ne_true, trivial, fun _ => ?_, fun _ _ h => (nomatch h),
        fun _ _ h => (nomatch h), fun h => absurd h Bool.false_ne_true, fun _ h => (nomatch h)⟩
      · change metaIsWritable metas23 (key 41) = true
        decide +kernel
      · change UInt64.ofNat MatcherAnswerAt.size ≤ UInt64.ofNat _
        exact size.symm ▸ (by decide : UInt64.ofNat MatcherAnswerAt.size ≤ UInt64.ofNat 144)
    · exact (answer_same _ _ _ same).trans sold
    · exact (after_same _ _ _ same _ _).trans written

/-! ### What the call leaves, and the sentences -/

theorem answeredChain_other {k : Pubkey} (no : k ≠ key 41) : answeredChain.acctOrEmpty k = chain23.acctOrEmpty k := by
  have skip : ∀ d, ((ctx d).key == k) = false := fun d => beq_false_of_ne (Ne.symm no)
  have same : answeredChain.accts k = chain23.accts k := by
    change (accounts23 ⟨⟨ans⟩⟩).find? (fun a => a.key == k) = (accounts23 ctxData).find? (fun a => a.key == k)
    simp only [accounts23, List.find?_cons, skip]
  simp only [Chain.acctOrEmpty, same]

/-- A chain with new data: what a key then holds. -/
theorem relooked (l : List ChainAcct) (o : List (Pubkey × ByteArray))
    (there : ∀ j ∈ o.map Prod.fst, (l.find? fun a => a.key == j).isSome) (k : Pubkey) :
    ((WitnessAuto.mkChain 1 (l.map fun a => { a with data := (o.lookup a.key).getD a.data })).acctOrEmpty k).data =
      (o.lookup k).getD ((WitnessAuto.mkChain 1 l).acctOrEmpty k).data := by
  have find : (l.map fun a => { a with data := (o.lookup a.key).getD a.data }).find? (fun a => a.key == k) =
        (l.find? (fun a => a.key == k)).map fun a => { a with data := (o.lookup a.key).getD a.data } := by
    rw [List.find?_map]
    rfl
  have new : (WitnessAuto.mkChain 1 (l.map fun a => { a with data := (o.lookup a.key).getD a.data })).accts k =
      (l.map fun a => { a with data := (o.lookup a.key).getD a.data }).find? (fun a => a.key == k) := rfl
  have old : (WitnessAuto.mkChain 1 l).accts k = l.find? (fun a => a.key == k) := rfl
  simp only [Chain.acctOrEmpty, new, old, find]
  cases e : l.find? (fun a => a.key == k) with
  | some a =>
    have same : a.key = k := eq_of_beq (List.find?_some (p := fun a : ChainAcct => a.key == k) e)
    simp only [Option.map_some, same]
  | none =>
    have none : o.lookup k = none := by
      refine List.lookup_eq_none_iff.mpr fun p mem => ?_
      refine bne_iff_ne.mpr fun eq => ?_
      have := there k (eq ▸ List.mem_map_of_mem (f := Prod.fst) mem)
      rw [e] at this
      cases this
    rw [none]
    rfl

theorem kept {c c' : Chain} {k : Pubkey}
    (h : (c'.acctOrEmpty k).lamports ≠ 0 ∨ SameAcct (c'.acctOrEmpty k) (c.acctOrEmpty k)) :
    (removeEmptied c c').acctOrEmpty k = c'.acctOrEmpty k := by
  cases is : c'.accts k with
  | none => simp only [Chain.acctOrEmpty, removeEmptied, is]
  | some a =>
    have mine : c'.acctOrEmpty k = a := by simp only [Chain.acctOrEmpty, is]
    have : ¬ (a.lamports = 0 ∧ ¬ SameAcct (c'.acctOrEmpty k) (c.acctOrEmpty k)) := fun both =>
      h.elim (fun held => held (mine ▸ both.1)) both.2
    simp only [Chain.acctOrEmpty, removeEmptied, is] at this ⊢
    rw [ite_eq_right this]

/-- The data of every account after the writes, from what the writes promise: `c₂` is the chain that the matcher
left, `C` the chain after the writes. -/
theorem data_after {c₂ C : Chain} {o : List (Pubkey × ByteArray)}
    (keys : o.map Prod.fst = [key 11, key 12, key 20, key 21])
    (replied : Replied chain23 c₂ C (key 1) o) (data : (c₂.acctOrEmpty (key 41)).data = ⟨ans.toArray⟩)
    (lamports : (c₂.acctOrEmpty (key 41)).lamports ≠ 0)
    (others : ∀ k, k ≠ key 41 → c₂.acctOrEmpty k = chain23.acctOrEmpty k) (k : Pubkey) :
    ((removeEmptied chain23 C).acctOrEmpty k).data = ((afterOf23 o).acctOrEmpty k).data := by
  have base : ∀ j, (c₂.acctOrEmpty j).data = (answeredChain.acctOrEmpty j).data := by
    intro j
    by_cases is : j = key 41
    · subst is
      rw [data]
      decide +kernel
    · rw [others j is, answeredChain_other is]
  have held : ∀ j ∈ o.map Prod.fst, ∃ a, c₂.accts j = some a ∧ a.lamports = 1 := by
    intro j mem
    rw [keys] at mem
    have facts : ∀ j ∈ [key 11, key 12, key 20, key 21],
        j ≠ key 41 ∧ (chain23.acctOrEmpty j).lamports = 1 := by decide +kernel
    obtain ⟨no, one⟩ := facts j mem
    rw [← others j no] at one
    cases is : c₂.accts j with
    | none =>
      simp only [Chain.acctOrEmpty, is] at one
      exact absurd one (by decide)
    | some a => exact ⟨a, rfl, by simpa only [Chain.acctOrEmpty, is] using one⟩
  rw [show ((afterOf23 o).acctOrEmpty k).data = (o.lookup k).getD (answeredChain.acctOrEmpty k).data from
    relooked (accounts23 ⟨⟨ans⟩⟩) o (by rw [keys]; decide +kernel) k, ← base]
  cases found : o.lookup k with
  | some d =>
    have mem := Percolator.Core.Audit.TradeOp11.Example.mem_of_lookup found
    obtain ⟨a, was, one⟩ := held k (List.mem_map_of_mem (f := Prod.fst) mem)
    have new := replied.written (k, d) mem a was
    have mine : C.acctOrEmpty k = { a with data := d } := by
      simp only [Chain.acctOrEmpty, new]
    rw [kept (.inl (by rw [mine]; change a.lamports ≠ 0; rw [one]; decide)), mine]
    exact (Option.getD_some ..).symm
  | none =>
    have other : k ∉ o.map Prod.fst := by
      intro mem
      obtain ⟨⟨k', d⟩, inside, rfl⟩ := List.mem_map.mp mem
      have no := List.lookup_eq_none_iff.mp found _ inside
      simp at no
    have size : (c₂.acctOrEmpty k).data.size ≤ (chain23.acctOrEmpty k).data.size + 10240 := by
      by_cases is : k = key 41
      · subst is
        rw [data]
        have : ans.toArray.size ≤ (chain23.acctOrEmpty (key 41)).data.size + 10240 := by decide +kernel
        exact this
      · rw [others k is]
        exact Nat.le_add_right _ _
    have unchanged := replied.others k other size
    have : (C.acctOrEmpty k).lamports ≠ 0 ∨
        SameAcct (C.acctOrEmpty k) (chain23.acctOrEmpty k) := by
      by_cases is : k = key 41
      · subst is
        exact .inl (unchanged.symm ▸ lamports)
      · rw [unchanged, others k is]
        exact .inr (by simp [SameAcct])
    rw [kept this, unchanged]
    rfl

theorem left_of (t : Call) (hc : t.c = chain23) (hm : t.metas = metas23) (hs : t.sg = signers23) (hi : t.ix = data23)
    (hp : t.pid = key 1) (hq : t.cpi = calleeModel mm quote) (ok : t.ok) :
    ∃ o : List (Pubkey × ByteArray), o.map Prod.fst = [key 11, key 12, key 20, key 21] ∧
    cash (afterOf23 o) (key 20) < TradeText.initialMargins (afterOf23 o) (key 20) ∧
    ∀ k, (t.after.acctOrEmpty k).data = ((afterOf23 o).acctOrEmpty k).data := by
  obtain ⟨c, pid, sg, ix, metas, cpi, linked, returns, enough, fits, opcode, policy, unlinked⟩ := t
  change c = chain23 at hc
  change metas = metas23 at hm
  change sg = signers23 at hs
  change ix = data23 at hi
  change pid = key 1 at hp
  change cpi = calleeModel mm quote at hq
  subst hc hm hs hi hp hq
  let T : Call := ⟨chain23, key 1, signers23, data23, metas23, calleeModel mm quote, linked, returns, enough, fits,
    opcode, policy, unlinked⟩
  change ∃ o : List (Pubkey × ByteArray), o.map Prod.fst = [key 11, key 12, key 20, key 21] ∧
    cash (afterOf23 o) (key 20) < TradeText.initialMargins (afterOf23 o) (key 20) ∧
    ∀ k, (T.after.acctOrEmpty k).data = ((afterOf23 o).acctOrEmpty k).data
  change T.ok at ok
  obtain ⟨b, o, before, -, written, keys, less⟩ := checked
  refine ⟨o, keys, less, fun k => ?_⟩
  obtain ⟨count, b', c₂, out, before', -, -, after_, -, -, written', replied⟩ :=
    Percolator.Core.Proofs.TradeWithMatcherRun.ran T ok
  change call.before (inputs23 chain23) chain23.slot = .ok b' at before'
  obtain rfl : b = b' := Except.ok.inj (before.symm.trans before')
  have program : (inputs23 chain23).key 4 = mm := by decide +kernel
  have given : call.callAccounts (inputs23 chain23) = given3 := by decide +kernel
  change AfterCall (calleeModel mm quote) ((inputs23 chain23).key 4) (call.callData b chain23.slot).data.toList
    (call.callAccounts (inputs23 chain23)) chain23 c₂ at after_
  rw [program, given] at after_
  have same := seen_after after_
  change call.after (inputs23 chain23) (trailingInputs c₂ metas23 signers23 data23 (key 1) (prefixIndex 7 count) 7)
    b () = .ok out at written'
  obtain rfl : o = out := Except.ok.inj (written.symm.trans ((after_same _ _ _ same _ _).symm.trans written'))
  obtain ⟨data, lamports, others⟩ := answered after_
  change Replied chain23 c₂ T.committed (key 1) o at replied
  rw [Attempt.after_eq T ok]
  change ((removeEmptied chain23 T.committed).acctOrEmpty k).data = _
  generalize T.committed = C at replied ⊢
  exact data_after keys replied data lamports others k

theorem left : ∃ o : List (Pubkey × ByteArray), o.map Prod.fst = [key 11, key 12, key 20, key 21] ∧
    cash (afterOf23 o) (key 20) < TradeText.initialMargins (afterOf23 o) (key 20) ∧
    ∀ k, (trade23.after.acctOrEmpty k).data = ((afterOf23 o).acctOrEmpty k).data :=
  left_of trade23 rfl rfl rfl rfl rfl rfl ok

/-! ### The sentences are about something -/

theorem ours23 {k : Pubkey} (h : (chain23.acctOrEmpty k).owner = key 1) :
    k ∈ [key 10, key 20, key 21, key 11, key 12, key 13] := by
  cases e : chain23.accts k with
  | none =>
    simp only [Chain.acctOrEmpty, e] at h
    exact absurd h (by decide)
  | some a =>
    have found : (accounts23 ctxData).find? (fun a => a.key == k) = some a := e
    have same : a.key = k := eq_of_beq (List.find?_some (p := fun a : ChainAcct => a.key == k) found)
    have mem := List.mem_of_find?_eq_some found
    have mine : a.owner = key 1 := by simpa only [Chain.acctOrEmpty, e] using h
    have all : ∀ b ∈ accounts23 ctxData, b.owner = key 1 → b.key ∈
        [key 10, key 20, key 21, key 11, key 12, key 13] := by decide +kernel
    exact same ▸ all a mem mine

theorem isMarket23 {k : Pubkey} (h : MarketOf chain23 (key 1) (key 10) k) : k ∈ [key 11, key 12, key 13] := by
  have all := ours23 h.1
  simp only [List.mem_cons, List.not_mem_nil, or_false] at all
  rcases all with rfl | rfl | rfl | rfl | rfl | rfl
  iterate 3 exact absurd h (by decide +kernel)
  all_goals decide

theorem isPortfolio23 {k : Pubkey} (h : PortfolioOf chain23 (key 1) (key 10) k) : k = key 20 ∨ k = key 21 := by
  have all := ours23 h.1
  simp only [List.mem_cons, List.not_mem_nil, or_false] at all
  rcases all with rfl | rfl | rfl | rfl | rfl | rfl
  case inr.inl => exact .inl rfl
  case inr.inr.inl => exact .inr rfl
  all_goals exact absurd h (by decide +kernel)

theorem sums23 : ∀ k ∈ [key 11, key 12, key 13], let m := marketAt chain23 k
    heldIn chain23 [key 20, key 21] k (Positions.units SIDE_LONG) ≤ m.rawBasisLong.toNat ∧
    heldIn chain23 [key 20, key 21] k (Positions.units SIDE_SHORT) ≤ m.rawBasisShort.toNat ∧
    heldIn chain23 [key 20, key 21] k (·.posPnl.toNat) ≤ m.totalPosPnl.toNat ∧
    heldIn chain23 [key 20, key 21] k (fun l => if l.side = SIDE_FLAT then 0 else 1) ≤ m.activeLegs.toNat := by
  decide +kernel

theorem totals23 : ∀ p ∈ [key 20, key 21], SumsExact (chain23.acctOrEmpty p).data := by
  unfold SumsExact
  decide +kernel

theorem free23 : ∀ p ∈ [key 20, key 21], ∀ j < 8, (positionIn (chain23.acctOrEmpty p).data j).active = 0 →
    positionIn (chain23.acctOrEmpty p).data j = noPosition := by decide +kernel

theorem once23 : ∀ p ∈ [key 20, key 21], ((positions chain23 p).map (·.marketId)).Nodup := by decide +kernel

theorem real23 : ∀ p ∈ [key 20, key 21], ∀ l ∈ positions chain23 p,
    MarketOf chain23 (key 1) (key 10) l.market ∧ l.marketId = (marketAt chain23 l.market).marketId ∧
    (l.side ≠ SIDE_FLAT ∨ 0 < l.posPnl) ∧ (l.side = SIDE_FLAT ∨ l.side = SIDE_LONG ∨ l.side = SIDE_SHORT) ∧
    (l.side = SIDE_FLAT ↔ l.rawBasis = 0) ∧
    (l.side ≠ SIDE_FLAT → (marketAt chain23 l.market).status ≠ STATUS_RESOLVED) ∧
    l.cachedMm.toNat ≤ 2 ^ 57 ∧ l.cachedIm.toNat ≤ 2 ^ 57 := by decide +kernel

theorem limits23 : ∀ k ∈ [key 11, key 12, key 13], Limits (marketAt chain23 k) := by
  unfold Limits
  decide +kernel

theorem held23 : ∀ k ∈ [key 11, key 12, key 13, key 20, key 21], (chain23.acctOrEmpty k).lamports ≠ 0 := by
  decide +kernel

theorem sane23 : Sane chain23 (key 1) (key 10) :=
  Percolator.Core.Audit.TradeOp11.Example.sane_of (fun _ => isMarket23) (fun _ => isPortfolio23) sums23 totals23
    free23 once23 real23 limits23 held23

theorem happened : trade23.Happened := ⟨ok, sane23, by unfold NotATokenProgram; decide +kernel⟩

theorem said : trade23.ctx.new.data = ⟨ans.toArray⟩ := by
  obtain ⟨o, keys, -, same⟩ := left
  change (trade23.after.acctOrEmpty (key 41)).data = _
  rw [same, show ((afterOf23 o).acctOrEmpty (key 41)).data = (o.lookup (key 41)).getD
    (answeredChain.acctOrEmpty (key 41)).data from relooked (accounts23 ⟨⟨ans⟩⟩) o (by rw [keys]; decide +kernel) _]
  have none : o.lookup (key 41) = none := by
    refine List.lookup_eq_none_iff.mpr fun p mem => bne_iff_ne.mpr fun eq => ?_
    have : p.1 ∈ o.map Prod.fst := List.mem_map_of_mem (f := Prod.fst) mem
    rw [keys, ← eq] at this
    exact absurd this (by decide +kernel)
  rw [none]
  decide +kernel

theorem fills : trade23.fills = fillsAt (key 20) (key 21) trade23.orders ⟨ans.toArray⟩ := by
  unfold TradeOp23.Call.fills
  rw [said]
  rfl

theorem short : cash trade23.after (key 20) < TradeText.initialMargins trade23.after (key 20) := by
  obtain ⟨o, -, less, same⟩ := left
  have money : cash trade23.after (key 20) = cash (afterOf23 o) (key 20) := by
    simp only [cash, portfolioAt, same]
  have margins : TradeText.initialMargins trade23.after (key 20) =
      TradeText.initialMargins (afterOf23 o) (key 20) := by
    simp only [TradeText.initialMargins, Positions.positions, marketAt, same]
  rw [money, margins]
  exact less

theorem parts : (∃ f ∈ trade23.fills, 0 < f.bothClose trade23.c) ∧ ∃ f ∈ trade23.fills, 0 < f.bothOpen trade23.c := by
  rw [fills]
  decide +kernel

theorem onlyReduces : ∃ o ∈ trade23.orders, o.flag1 := by decide +kernel

theorem opens : ∃ f ∈ trade23.fills, 0 < f.adds trade23.c trade23.taker.key := by
  rw [fills]
  decide +kernel

theorem _root_.Percolator.Core.Audit.TradeOp23.promisesNV : PromisesNV :=
  ⟨⟨trade23, happened, parts⟩, ⟨trade23, happened, onlyReduces⟩, trade23, happened, opens, short⟩

end Percolator.Core.Audit.TradeOp23.Example
