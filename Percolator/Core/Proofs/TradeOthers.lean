import Percolator.Core.Audit.Accounts
import Percolator.Core.Proofs.TradeSignedRead
import Percolator.Core.Proofs.TradeWithMatcherRead
import LeanSVM.Verify.OfferCallAnswers
import LeanSVM.Verify.PromiseHandler

/-!
# An accepted trade changes no record of another DEX (Op 11 and Op 23)

Nothing is assumed about the DEX (no `Sane`): every record that the call writes was checked to name the dex account
that was passed. In Op 23 the only account that the matcher can change is the one it owns.

Shared, also for Op 15: `others_stay` (all that changed are records of `home`), `dex_unique`, `market_of`,
`portfolio_of`.
-/
set_option autoImplicit false

namespace Percolator.Core.Proofs.TradeOthers

open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.VerifiedHandler
open LeanSVM.Verify.OfferCall (OfferCall)
open LeanSVM.Verify.OfferCall.OfferCall (Replied)
open Percolator Percolator.Core Percolator.Core.Audit Percolator.Core.Audit.Positions

/-- A market or a portfolio of this program, belonging to this DEX. -/
def RecordOf (c : Chain) (pid dex k : Pubkey) : Prop := MarketOf c pid dex k ∨ PortfolioOf c pid dex k

theorem dex_unique {c : Chain} {pid x y k : Pubkey} (a : RecordOf c pid x k) (b : RecordOf c pid y k) : x = y := by
  have differ : Rec.Market.marker ≠ Rec.Portfolio.marker := by decide
  rcases a with a | a <;> rcases b with b | b
  · exact a.2.2.2.symm.trans b.2.2.2
  · exact absurd (a.2.2.1.symm.trans b.2.2.1) differ
  · exact absurd (b.2.2.1.symm.trans a.2.2.1) differ
  · exact a.2.2.2.symm.trans b.2.2.2

private theorem emptied_same (old new : Chain) {k : Pubkey} (same : new.acctOrEmpty k = old.acctOrEmpty k) :
    (removeEmptied old new).acctOrEmpty k = old.acctOrEmpty k := by
  rw [← same]
  have kept : (removeEmptied old new).accts k = new.accts k := by
    unfold removeEmptied
    dsimp only
    split
    · next a get =>
      have unchanged : SameAcct (new.acctOrEmpty k) (old.acctOrEmpty k) := by
        rw [same]
        exact ⟨rfl, rfl, rfl, rfl, rfl⟩
      rw [ite_eq_right fun h => h.2 unchanged, get]
    · next get => rw [get]
  unfold Chain.acctOrEmpty
  rw [kept]

/-- If every record of another DEX is after the call as before, it still is when the transaction ends. -/
theorem others_stay {entry : Ptr → SolanaM Unit} {op : UInt8} {n : Nat} {d : Attempt entry op n} (ok : d.ok)
    {home : Pubkey}
    (same : ∀ x k, x ≠ home → RecordOf d.c d.pid x k → d.committed.acctOrEmpty k = d.c.acctOrEmpty k) :
    ∀ x k, x ≠ home → MarketOf d.c d.pid x k ∨ PortfolioOf d.c d.pid x k →
      d.after.acctOrEmpty k = d.c.acctOrEmpty k := by
  intro x k ne is
  rw [d.after_eq ok]
  exact emptied_same _ _ (same x k ne is)

/-! ### What the shared reading part checks -/

/-- A passed account that the handler admitted is a market of the dex account. -/
theorem market_of {c : Chain} {pid : Pubkey} {e : TrailEntry} {dex : Pubkey}
    (acct : e.acct = c.acctOrEmpty e.key) (small : e.acct.data.size < 2 ^ 64) (owner : e.acct.owner = pid)
    (size : UInt64.ofNat e.acct.data.size = Rec.Market.size)
    (marker : byteArrayReadU32 e.acct.data 0 = Rec.Market.marker)
    (names : byteArrayReadPubkey e.acct.data Rec.Market.dexOff.toNat = dex) : MarketOf c pid dex e.key := by
  have is : e.acct.data.size = Rec.Market.size.toNat := by
    have := congrArg UInt64.toNat size
    rwa [UInt64.toNat_ofNat', Nat.mod_eq_of_lt small] at this
  exact ⟨by rw [← acct]; exact owner, by rw [← acct]; exact is, by rw [← acct]; exact marker,
    by unfold marketAt; rw [← acct]; exact names⟩

/-- An account that passes the portfolio check and names this dex account is a portfolio of it. -/
theorem portfolio_of {c : Chain} {pid k dex : Pubkey} {a : ChainAcct} (acct : a = c.acctOrEmpty k)
    (small : a.data.size < 2 ^ 64) (owner : a.owner = pid) (size : UInt64.ofNat a.data.size = Rec.Portfolio.accountSize)
    (marker : byteArrayReadU32 a.data 0 = Rec.Portfolio.marker)
    (names : byteArrayReadPubkey a.data Rec.Portfolio.dexOff.toNat = dex) : PortfolioOf c pid dex k := by
  have is : a.data.size = Rec.Portfolio.accountSize.toNat := by
    have := congrArg UInt64.toNat size
    rwa [UInt64.toNat_ofNat', Nat.mod_eq_of_lt small] at this
  subst acct
  exact ⟨owner, is, marker, names⟩

/-! ### Every `OfferCall` -/

variable {n : Nat} {len : UInt64} {la lr lm ll : Nat} {α M P L A γ σ o ρ τ φ π μ κ : Type}
  (h : OfferCall n len la lr lm ll α M P L A γ σ o ρ τ φ π μ κ)

/-- After the call only the two portfolios and passed markets are written. -/
theorem after_keys {x y : Query.Inputs (Fin n)} {b : OfferCall.OfferCall.Asked α σ} {g : γ}
    {out : List (Pubkey × ByteArray)} (ok : h.after x y b g = .ok out) :
    ∀ p ∈ out, p.1 = x.key h.reads.taker.acc ∨ p.1 = x.key h.reads.maker.acc ∨ p.1 ∈ x.rest.map (·.key) := by
  rw [OfferCall.Join.after_eq] at ok
  obtain ⟨d, steps, ok⟩ := OfferCall.Join.bind_ok.mp ok
  obtain ⟨st, -, ok⟩ := OfferCall.Join.bind_ok.mp ok
  obtain ⟨d', tops, ok⟩ := OfferCall.Join.bind_ok.mp ok
  obtain ⟨t, -, ok⟩ := OfferCall.Join.bind_ok.mp ok
  cases ok
  have markets : d'.markets = d.markets := by
    split at tops
    · cases tops
      rfl
    · have kept := OfferCall.Join.tops_list h _ x _ _ _ tops
      exact kept
  obtain ⟨added, eq, sub⟩ := OfferCall.Join.steps_list h x y g x.rest 0 _ _ steps
  intro p mem
  rcases List.mem_append.mp mem with mem | mem
  · rw [markets, eq, List.nil_append] at mem
    exact .inr (.inr (sub.subset (List.mem_map_of_mem mem)))
  · rcases List.mem_cons.mp mem with rfl | mem
    · exact .inl rfl
    · rw [List.mem_singleton.mp mem]
      exact .inr (.inl rfl)

/-- A successful first pass has run the declared checks and admitted every passed account. -/
theorem before_checks {x : Query.Inputs (Fin n)} {slot : UInt64} {b : OfferCall.OfferCall.Asked α σ}
    (ok : h.before x slot = .ok b) :
    (∃ a, (guardedRead h.reads.specs Err.invalidAccountData h.reads.distinct h.reads.read).eval x = .ok a) ∧
      ∀ e ∈ x.rest, h.admit x e = .ok () := by
  unfold OfferCall.OfferCall.before at ok
  obtain ⟨-, ok⟩ := OfferCall.Join.guard_ok.mp ok
  obtain ⟨-, ok⟩ := OfferCall.Join.guard_ok.mp ok
  obtain ⟨a, read, ok⟩ := OfferCall.Join.bind_ok.mp ok
  obtain ⟨⟨⟩, admits, -⟩ := OfferCall.Join.bind_ok.mp ok
  exact ⟨⟨a, read⟩, (OfferCall.Join.forM_ok _ _).mp admits⟩

/-- With the market declaration of the trades, every passed account is a market of account 0. -/
theorem passed_markets [NeZero n] (spec : h.reads.market = Impl.TradeRecords.marketSpec)
    (refs : h.reads.backRefs = [(Rec.Market.dexOff, 0)]) {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} (count : n ≤ ms.length) (bounds : AgaveTxBounds c ms sg ix)
    {x : Query.Inputs (Fin n)} (isX : x = trailingInputs c ms sg ix pid (prefixIndex n count) n)
    (admitted : ∀ e ∈ x.rest, h.admit x e = .ok ()) : ∀ e ∈ x.rest, MarketOf c pid (x.key 0) e.key := by
  intro e mem
  have mem' := mem
  rw [isX] at mem'
  obtain ⟨j, -, is⟩ := mem_trailingEntries mem'
  have acct : e.acct = c.acctOrEmpty e.key := by
    rw [is]
    rfl
  have small : e.acct.data.size < 2 ^ 64 := by
    rw [is]
    exact Nat.lt_of_le_of_lt (Nat.le_add_right _ _) (bounds.2.1 _ (List.getElem_mem j.isLt))
  have admit := admitted e mem
  unfold OfferCall.OfferCall.admit at admit
  split at admit
  · cases admit
  obtain ⟨_, check, admit⟩ := OfferCall.Join.bind_ok.mp admit
  have sat := (AccountSpec.check_eval_ok_iff ..).mp check
  rw [spec] at sat
  have owner : e.acct.owner = pid := by
    have := sat.owner
    rw [isX] at this
    exact this
  refine market_of acct small owner (sat.exactSize Rec.Market.size rfl) (sat.tag 0 _ rfl) ?_
  refine Decidable.byContradiction fun no => ?_
  have ne : (byteArrayReadPubkey e.acct.data Rec.Market.dexOff.toNat != x.key 0) = true := bne_iff_ne.mpr no
  rw [refs, List.forIn_cons] at admit
  simp only [ne, ite_true] at admit
  cases admit

/-- Whatever is listed after the call is a record of account 0, if the two portfolios and the passed accounts are. -/
theorem written_records {x y : Query.Inputs (Fin n)} {b : OfferCall.OfferCall.Asked α σ} {g : γ}
    {out : List (Pubkey × ByteArray)} {c : Chain} {pid dex : Pubkey} (ok : h.after x y b g = .ok out)
    (taker : PortfolioOf c pid dex (x.key h.reads.taker.acc))
    (maker : PortfolioOf c pid dex (x.key h.reads.maker.acc)) (markets : ∀ e ∈ x.rest, MarketOf c pid dex e.key) :
    ∀ p ∈ out, RecordOf c pid dex p.1 := by
  intro p mem
  rcases after_keys h ok p mem with is | is | is
  · exact .inr (is ▸ taker)
  · exact .inr (is ▸ maker)
  · obtain ⟨e, he, key⟩ := List.mem_map.mp is
    exact .inl (key ▸ markets e he)

/-- What was not listed, and the call left alone, is as before. -/
theorem unlisted {c c₂ c' : Chain} {pid home : Pubkey} {out : List (Pubkey × ByteArray)}
    (did : Replied c c₂ c' pid out) (listed : ∀ p ∈ out, RecordOf c pid home p.1) {x k : Pubkey} (ne : x ≠ home)
    (is : RecordOf c pid x k) (quiet : c₂.acctOrEmpty k = c.acctOrEmpty k) : c'.acctOrEmpty k = c.acctOrEmpty k := by
  refine (did.others k (fun mem => ?_) (by rw [quiet]; omega)).trans quiet
  obtain ⟨p, hp, key⟩ := List.mem_map.mp mem
  exact ne (dex_unique is (key ▸ listed p hp))

/-! ### Op 11 and Op 23 -/

private theorem head_key (ms : List TxAccMeta) (some_ : 0 < ms.length) :
    ms.head?.map TxAccMeta.key = some (ms[0]'some_).key := by
  cases ms with
  | nil => cases some_
  | cons m ms => rfl

private theorem withCpi {entry : Ptr → SolanaM Unit} {op : UInt8} {m : Nat} (d : Attempt entry op m) (ok : d.ok) :
    ∃ cpi, RanWith cpi entry d.c d.metas d.sg d.ix d.pid d.committed d.calls := by
  obtain ⟨st, post, rest⟩ := d.ran ok
  exact ⟨st.cpiHandler, st, post, rfl, rest⟩

/-- **Op 11.** -/
theorem direct {op : UInt8} (d : Attempt Impl.Trade.entry op 0) (ok : d.ok) : ∃ dex,
    d.metas.head?.map TxAccMeta.key = some dex ∧ ∀ x k, x ≠ dex →
    MarketOf d.c d.pid x k ∨ PortfolioOf d.c d.pid x k → d.after.acctOrEmpty k = d.c.acctOrEmpty k := by
  obtain ⟨cpi, ran⟩ := withCpi d ok
  obtain ⟨count, b, out, before, -, after, replied⟩ :=
    Impl.Trade.ran d.c d.committed d.metas d.sg d.ix d.pid d.calls cpi d.fits (by decide) ran
  obtain ⟨x, isX⟩ : ∃ x, x = trailingInputs d.c d.metas d.sg d.ix d.pid (prefixIndex 5 count) 5 := ⟨_, rfl⟩
  have first : d.metas.head?.map TxAccMeta.key = some (x.key 0) := by
    rw [isX]
    exact head_key _ (by omega)
  rw [← isX] at before after
  obtain ⟨⟨a, read⟩, admitted⟩ := before_checks _ before
  have r := TradeSignedRead.read_ok read
  have small (i : Fin 5) : (x.acct i).data.size < 2 ^ 64 := by
    rw [isX]
    exact Nat.lt_of_le_of_lt (Nat.le_add_right _ _) (d.fits.2.1 _ (List.getElem_mem _))
  have portfolio (i : Fin 5) (spec : (i, Impl.TradeRecords.portfolioSpec) ∈ Impl.Trade.call.reads.specs)
      (names : byteArrayReadPubkey (x.acct i).data Rec.Portfolio.dexOff.toNat = x.key 0) :
      PortfolioOf d.c d.pid (x.key 0) (x.key i) := by
    have sat := r.specs _ spec
    have owner : (x.acct i).owner = d.pid := by
      have := sat.owner
      rw [isX] at this ⊢
      exact this
    exact portfolio_of (by rw [isX]; rfl) (small i) owner (sat.exactSize Rec.Portfolio.accountSize rfl)
      (sat.tag 0 _ rfl) names
  refine ⟨x.key 0, first, others_stay ok fun y k ne is => ?_⟩
  refine unlisted replied (written_records _ after (portfolio 1 ?_ r.dex.1) (portfolio 2 ?_ r.dex.2)
    (passed_markets _ rfl rfl count d.fits isX admitted)) ne is rfl
  · exact List.mem_cons_of_mem _ List.mem_cons_self
  · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)

/-- **Op 23.** -/
theorem withMatcher {op : UInt8} (d : Attempt Impl.TradeWithMatcher.entry op 0) (ok : d.ok) : ∃ dex,
    d.metas.head?.map TxAccMeta.key = some dex ∧ ∀ x k, x ≠ dex →
    MarketOf d.c d.pid x k ∨ PortfolioOf d.c d.pid x k → d.after.acctOrEmpty k = d.c.acctOrEmpty k := by
  obtain ⟨cpi, ran⟩ := withCpi d ok
  obtain ⟨count, b, c₂, g, out, before, other, -, -, kept, -, -, -, after, replied⟩ :=
    Impl.TradeWithMatcher.ran d.c d.committed d.metas d.sg d.ix d.pid d.calls cpi d.fits (by decide) ran
  obtain ⟨x, isX⟩ : ∃ x, x = trailingInputs d.c d.metas d.sg d.ix d.pid (prefixIndex 7 count) 7 := ⟨_, rfl⟩
  have first : d.metas.head?.map TxAccMeta.key = some (x.key 0) := by
    rw [isX]
    exact head_key _ (by omega)
  rw [← isX] at before after other kept
  obtain ⟨⟨a, read⟩, admitted⟩ := before_checks _ before
  have r := TradeWithMatcherRead.read_ok read
  have small (i : Fin 7) : (x.acct i).data.size < 2 ^ 64 := by
    rw [isX]
    exact Nat.lt_of_le_of_lt (Nat.le_add_right _ _) (d.fits.2.1 _ (List.getElem_mem _))
  have portfolio (i : Fin 7) (spec : (i, Impl.TradeRecords.portfolioSpec) ∈ Impl.TradeWithMatcher.call.reads.specs)
      (names : byteArrayReadPubkey (x.acct i).data Rec.Portfolio.dexOff.toNat = x.key 0) :
      PortfolioOf d.c d.pid (x.key 0) (x.key i) := by
    have sat := r.specs _ spec
    have owner : (x.acct i).owner = d.pid := by
      have := sat.owner
      rw [isX] at this ⊢
      exact this
    exact portfolio_of (by rw [isX]; rfl) (small i) owner (sat.exactSize Rec.Portfolio.accountSize rfl)
      (sat.tag 0 _ rfl) names
  refine ⟨x.key 0, first, others_stay ok fun y k ne is => ?_⟩
  refine unlisted replied (written_records _ after (portfolio 1 ?_ r.dex.1) (portfolio 3 ?_ r.dex.2)
    (passed_markets _ rfl rfl count d.fits isX admitted)) ne is ?_
  rotate_left 2
  · -- the matcher can write one account only, and that one it owns
    have owned : (d.c.acctOrEmpty k).owner = d.pid ∧ (d.c.acctOrEmpty k).data.size ≠ 0 := by
      rcases is with is | is
      · exact ⟨is.1, by rw [is.2.1]; decide⟩
      · exact ⟨is.1, by rw [is.2.1]; decide⟩
    obtain ⟨acct, get⟩ : ∃ acct, d.c.accts k = some acct := by
      cases get : d.c.accts k with
      | some acct => exact ⟨acct, rfl⟩
      | none =>
        refine absurd ?_ owned.2
        unfold Chain.acctOrEmpty
        rw [get]
        rfl
    have notMatcher : k ≠ x.key 5 := by
      intro same
      have at_ : x.acct 5 = d.c.acctOrEmpty (x.key 5) := by
        rw [isX]
        rfl
      have program : x.key 4 ≠ d.pid := other
      exact program (r.matcher.2.2.1.symm.trans (by rw [at_, ← same]; exact owned.1))
    have now := kept k acct (fun mem => notMatcher (List.mem_singleton.mp mem)) get
    unfold Chain.acctOrEmpty
    rw [now, get]
  · exact List.mem_cons_of_mem _ List.mem_cons_self
  · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)

end Percolator.Core.Proofs.TradeOthers

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Core.Proofs.TradeOthers."
