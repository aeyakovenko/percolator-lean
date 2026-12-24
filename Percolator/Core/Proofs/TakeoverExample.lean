import LeanSVM.Verify.WitnessAuto
import Percolator.Core.Proofs.TakeoverDirect
import Percolator.Core.Proofs.CheckedCall
import Percolator.Core.Proofs.TakeoverCalls
import Percolator.Core.Proofs.KernelRecords
import Percolator.Core.Audit.Takeover

/-!
# What the takeover examples share

A takeover call on a given chain, that it succeeds if the calculation does, what every account holds after it, and
that what is always true holds on the chains of the examples. There is one DEX (key 10), up to three
markets (11, 12, 13), a loser (20), a taker (21) and a third portfolio (22). Market A (11) is the one that is taken
over.
-/
set_option autoImplicit false

namespace Percolator.Core.Proofs.TakeoverExample
open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.OfferCall LeanSVM.Verify.VerifiedHandler
open Percolator Percolator.Core Percolator.Core.Audit Percolator.Core.Audit.Positions
open Percolator.Core.Audit.TakeoverText
open Percolator.Core.Impl.TakeoverProgram (call)
open LeanSVM.Verify.OfferCall.OfferCall (Replied)

/-! ### Accounts -/

def key (n : UInt64) : Pubkey := ⟨n, 0, 0, 0⟩
def u64 (v : UInt64) : List UInt8 := u64ToLeBytes v
def pk (n : UInt64) : List UInt8 := pubkeyToBytes (key n)
def zeros (n : Nat) : List UInt8 := List.replicate n 0

def dex : ChainAcct := ⟨key 10, key 1, 1, ⟨⟨[0x50, 0x44, 0x45, 0x58] ++ zeros (Rec.Dex.size.toNat - 4)⟩⟩, false⟩

/-- A market at 100 dollars: margins of 10% and 5%, a liquidation fee of 1%, smallest margin 0.000001. -/
def market (k id oi raw legs cash owed : UInt64) : ChainAcct :=
  ⟨key k, key 1, 1, ⟨⟨[0x4D, 0x4B, 0x54, 0x50, 0, 0, 0, 0] ++ u64 id ++ pk 10 ++ zeros 32 ++ pk 32 ++ zeros 96 ++
    u64 1000 ++ u64 500 ++ u64 100 ++ u64 10 ++ u64 75 ++ u64 1000000000000 ++ u64 1 ++ u64 200 ++ u64 0 ++
    u64 100000000 ++ u64 1 ++ u64 PREM_ZERO ++ u64 K_ZERO ++ u64 K_ZERO ++ u64 oi ++ u64 oi ++ u64 raw ++
    u64 raw ++ u64 legs ++ u64 cash ++ u64 0 ++ u64 owed ++ zeros 40⟩⟩, false⟩

/-- A record of a position. -/
def leg (side : UInt8) (id market raw gain mm im lock : UInt64) : List UInt8 :=
  [1, side, 0, 0, 0, 0, 0, 0] ++ u64 id ++ pk market ++ u64 raw ++ u64 K_ZERO ++ u64 gain ++ u64 mm ++ u64 im ++
    u64 lock

def portfolio (k owner capital locked mm im : UInt64) (legs : List UInt8) : ChainAcct :=
  ⟨key k, key 1, 1, ⟨⟨[0x50, 0x46, 0x4C, 0x4F, 0, 0, 0, 0] ++ pk 10 ++ pk owner ++ zeros 32 ++ u64 capital ++
    u64 locked ++ u64 mm ++ u64 im ++ legs ++ zeros (768 - legs.length)⟩⟩, false⟩

/-! ### The call -/

/-- The four accounts, then the markets `mk`. -/
def metas (mk : List Pubkey) : List TxAccMeta :=
  [⟨key 10, false⟩, ⟨key 20, true⟩, ⟨key 21, true⟩, ⟨key 31, false⟩] ++ mk.map fun k => ⟨k, true⟩
def signers : List Pubkey := [key 31]
/-- Ask for `a` contracts (6 decimals) of the position in the first market, nothing in the others. -/
def data (a : UInt64) (mk : List Pubkey) : ByteArray :=
  ⟨⟨[IxOp.takeover] ++ u64 a ++ zeros (8 * (mk.length - 1))⟩⟩

theorem four (mk : List Pubkey) : 4 ≤ (metas mk).length := by
  simp [metas]

def inputs (c : Chain) (a : UInt64) (mk : List Pubkey) : Inputs (Fin 4) :=
  trailingInputs c (metas mk) signers (data a mk) (key 1) (prefixIndex 4 (four mk)) 4

/-- The first pass, with reads that the kernel can run. -/
def beforeFast : { f : Inputs (Fin 4) → UInt64 →
    Except UInt64 (OfferCall.Asked Impl.TakeoverProgram.Read Impl.TakeoverProgram.St) //
    ∀ x slot, OfferCall.before call x slot = f x slot } := by
  refine ⟨?f, fun x slot => ?is⟩
  case is =>
    kernel_call [call, Impl.TakeoverProgram.reads, Impl.TakeoverProgram.asks, Impl.TradeRecords.marketAsk,
      Impl.TradeRecords.position]

/-- The second pass, likewise. -/
def afterFast : { f : Inputs (Fin 4) → Inputs (Fin 4) →
    OfferCall.Asked Impl.TakeoverProgram.Read Impl.TakeoverProgram.St →
    Except UInt64 (List (Pubkey × ByteArray)) // ∀ x y b, OfferCall.after call x y b () = f x y b } := by
  refine ⟨?f, fun x y b => ?is⟩
  case is =>
    kernel_call [call, Impl.TakeoverProgram.reads, Impl.TakeoverProgram.asks, Impl.TakeoverProgram.perAnswer,
      Impl.TakeoverProgram.atEnd, Impl.TakeoverProgram.topUp, Impl.TakeoverProgram.row, Impl.TradeRecords.market,
      Impl.TradeRecords.position]

/-- The new data of the written accounts, computed. -/
def written (c : Chain) (a : UInt64) (mk : List Pubkey) : Option (List (Pubkey × ByteArray)) :=
  match beforeFast.1 (inputs c a mk) c.slot with
  | .error _ => none
  | .ok b => (afterFast.1 (inputs c a mk) (inputs c a mk) b).toOption

def callOf (c : Chain) (a : UInt64) (mk : List Pubkey)
    (fits : AgaveTxBounds c (metas mk) signers (data a mk)) : TakeoverText.Call where
  c := c
  pid := key 1
  sg := signers
  ix := data a mk
  metas := metas mk
  cpi := defaultCpiHandler
  linked := []
  returns := fun _ _ => none
  enough := four mk
  fits := fits
  opcode := ⟨by
    change 0 < ([IxOp.takeover] ++ u64 a ++ zeros (8 * (mk.length - 1))).length
    simp, rfl⟩
  policy := defaultCpiHandler_satisfies_cpiPolicyNested _
  unlinked := unlinked_nil

theorem written_is {c : Chain} {a : UInt64} {mk : List Pubkey} {o : List (Pubkey × ByteArray)}
    (h : written c a mk = some o) : ∃ b, OfferCall.before call (inputs c a mk) c.slot = .ok b ∧
      OfferCall.after call (inputs c a mk) (inputs c a mk) b () = .ok o := by
  unfold written at h
  rw [← beforeFast.2] at h
  cases first : OfferCall.before call (inputs c a mk) c.slot with
  | error _ => rw [first] at h; cases h
  | ok b =>
    rw [first] at h
    dsimp only at h
    rw [← afterFast.2] at h
    cases last : OfferCall.after call (inputs c a mk) (inputs c a mk) b () with
    | error _ =>
      rw [last] at h
      cases h
    | ok out =>
      rw [last] at h
      cases h
      exact ⟨b, rfl, last⟩

theorem runs {c : Chain} {a : UInt64} {mk : List Pubkey}
    (fits : AgaveTxBounds c (metas mk) signers (data a mk)) {o : List (Pubkey × ByteArray)}
    (h : written c a mk = some o) : (callOf c a mk fits).ok := by
  obtain ⟨b, before, after⟩ := written_is h
  have long : 1 ≤ (data a mk).size := (callOf c a mk fits).opcode.1
  exact Percolator.Core.Proofs.CheckedCall.call_ok Impl.TakeoverProgram.works (callOf c a mk fits)
    ((callOf c a mk fits).at_start Percolator.Core.routes_takeover)
    (show [key 10, key 20, key 21, key 31].Nodup by decide) long (b := b) before (out := o) after

/-! ### The chain after -/

/-- The chain with new data. -/
def patched (c : Chain) (o : List (Pubkey × ByteArray)) : Chain :=
  { c with
    accts := fun k => (c.accts k).map fun x => { x with data := (o.lookup k).getD x.data }
    keysConsistent := fun k x h => by
      obtain ⟨y, is, rfl⟩ := Option.map_eq_some_iff.mp h
      exact c.keysConsistent k y is }

theorem mem_of_lookup {k : Pubkey} {d : ByteArray} : ∀ {l : List (Pubkey × ByteArray)}, l.lookup k = some d →
    (k, d) ∈ l
  | [], h => nomatch h
  | (x, y) :: rest, h => by
    rw [List.lookup_cons] at h
    split at h
    · next is =>
      rw [eq_of_beq is, Option.some.inj h]
      exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (mem_of_lookup h)

/-- Every account after a successful call. -/
theorem after_is (r : TakeoverText.Call) (ok : r.ok) (count : 4 ≤ r.metas.length) {b o}
    (before : OfferCall.before call (Percolator.Core.Proofs.TakeoverRan.inp r.c r.metas r.sg r.ix r.pid count)
      r.c.slot = .ok b)
    (after : OfferCall.after call (Percolator.Core.Proofs.TakeoverRan.inp r.c r.metas r.sg r.ix r.pid count)
      (Percolator.Core.Proofs.TakeoverRan.inp r.c r.metas r.sg r.ix r.pid count) b () = .ok o)
    (held : ∀ k ∈ o.map Prod.fst, ∃ x, r.c.accts k = some x ∧ x.lamports ≠ 0) :
    (∀ k, r.after.acctOrEmpty k = (patched r.c o).acctOrEmpty k) ∧ r.after.slot = r.c.slot := by
  have ran_ := r.ran_routed Percolator.Core.routes_takeover ok
  obtain ⟨st, post, same, stack, now, time, calls_, caller, privileges, lens, rent, policy, unlinked, run, done_,
    made⟩ := ran_
  obtain ⟨count', b', out, did, -, did', replied⟩ :=
    Percolator.Core.Impl.TakeoverProgram.ran r.c r.committed r.metas r.sg r.ix r.pid r.calls st.cpiHandler r.fits
      (by decide) ⟨st, post, rfl, same, stack, now, time, calls_, caller, privileges, lens, rent, policy, unlinked,
        run, done_, made⟩
  have : b = b' := Except.ok.inj (before.symm.trans did)
  subst this
  have : o = out := Except.ok.inj (after.symm.trans did')
  subst this
  rw [r.after_eq ok]
  refine ⟨fun k => ?_, replied.slot⟩
  change (removeEmptied r.c r.committed).acctOrEmpty k = _
  cases found : o.lookup k with
  | some d =>
    have mem := mem_of_lookup found
    obtain ⟨x, was, lamports⟩ := held k (List.mem_map_of_mem (f := Prod.fst) mem)
    have new := replied.written (k, d) mem x was
    have mine : r.committed.acctOrEmpty k = { x with data := d } := by
      simp only [Chain.acctOrEmpty, new]
    have keep : ¬ (x.lamports = 0 ∧ ¬ SameAcct (r.committed.acctOrEmpty k) (r.c.acctOrEmpty k)) :=
      fun h => lamports h.1
    have left : (removeEmptied r.c r.committed).acctOrEmpty k = { x with data := d } := by
      simp only [Chain.acctOrEmpty, removeEmptied, new] at keep ⊢
      rw [ite_eq_right keep]
    rw [left]
    simp only [Chain.acctOrEmpty, patched, was, Option.map_some, found, Option.getD_some]
  | none =>
    have other : k ∉ o.map Prod.fst := by
      intro mem
      obtain ⟨⟨k', d⟩, inside, rfl⟩ := List.mem_map.mp mem
      have no := List.lookup_eq_none_iff.mp found _ inside
      simp at no
    have same := replied.others k other (Nat.le_add_right _ _)
    have kept : (removeEmptied r.c r.committed).acctOrEmpty k = r.committed.acctOrEmpty k := by
      have refl : SameAcct (r.committed.acctOrEmpty k) (r.c.acctOrEmpty k) := by
        rw [same]
        simp [SameAcct]
      cases is : r.committed.accts k with
      | none => simp only [Chain.acctOrEmpty, removeEmptied, is]
      | some x =>
        have : ¬ (x.lamports = 0 ∧ ¬ SameAcct (r.committed.acctOrEmpty k) (r.c.acctOrEmpty k)) := fun h => h.2 refl
        simp only [Chain.acctOrEmpty, removeEmptied, is] at this ⊢
        rw [ite_eq_right this]
    rw [kept, same]
    cases is : r.c.accts k with
    | none => simp only [Chain.acctOrEmpty, patched, is, Option.map_none]
    | some x => simp only [Chain.acctOrEmpty, patched, is, Option.map_some, found, Option.getD_none]

/-- What the kernel computes about the accounts that are written. -/
def heldBy (c : Chain) (o : List (Pubkey × ByteArray)) : Prop :=
  ∀ k ∈ o.map Prod.fst, (c.acctOrEmpty k).lamports ≠ 0

instance (c : Chain) (o : List (Pubkey × ByteArray)) : Decidable (heldBy c o) := by unfold heldBy; infer_instance

/-- A call whose calculation writes `o` succeeds, and leaves the chain with that data. -/
theorem shown {c : Chain} {a : UInt64} {mk : List Pubkey}
    (fits : AgaveTxBounds c (metas mk) signers (data a mk)) {o : List (Pubkey × ByteArray)}
    (h : written c a mk = some o) (held : heldBy c o) :
    (callOf c a mk fits).ok ∧
      (∀ k, (callOf c a mk fits).after.acctOrEmpty k = (patched c o).acctOrEmpty k) ∧
      (callOf c a mk fits).after.slot = c.slot := by
  have ok := runs fits h
  obtain ⟨b, before, after⟩ := written_is h
  refine ⟨ok, after_is (callOf c a mk fits) ok (four mk) (b := b) before (o := o) after ?_⟩
  intro k mem
  have rich := held k mem
  change ∃ x, c.accts k = some x ∧ x.lamports ≠ 0
  cases e : c.accts k with
  | some x =>
    simp only [Chain.acctOrEmpty, e] at rich
    exact ⟨x, rfl, rich⟩
  | none =>
    simp only [Chain.acctOrEmpty, e] at rich
    exact absurd rfl rich

/-! ### Two chains with the same accounts -/

theorem inputs_same {c c' : Chain} (h : ∀ k, c.acctOrEmpty k = c'.acctOrEmpty k) (a : UInt64) (mk : List Pubkey) :
    inputs c a mk = inputs c' a mk := by
  have h : c.acctOrEmpty = c'.acctOrEmpty := funext h
  have entry : trailingEntry c (metas mk) signers = trailingEntry c' (metas mk) signers := by
    funext i
    simp only [trailingEntry, h]
  simp only [inputs, trailingInputs, LeanSVM.Verify.Query.inputs, trailingEntries, h, entry]

theorem written_same {c c' : Chain} (h : ∀ k, c.acctOrEmpty k = c'.acctOrEmpty k) (slot : c.slot = c'.slot)
    (a : UInt64) (mk : List Pubkey) : written c a mk = written c' a mk := by
  unfold written
  rw [inputs_same h, slot]

theorem fits_same {c c' : Chain} (h : ∀ k, c.acctOrEmpty k = c'.acctOrEmpty k) {a : UInt64} {mk : List Pubkey}
    (fits : AgaveTxBounds c' (metas mk) signers (data a mk)) : AgaveTxBounds c (metas mk) signers (data a mk) := by
  have specs : ∀ seen ms, txAccSpecsAux c (metas mk) signers seen ms =
      txAccSpecsAux c' (metas mk) signers seen ms := by
    intro seen ms
    induction ms generalizing seen with
    | nil => rfl
    | cons m rest ih => simp only [txAccSpecsAux, h, ih]
  unfold AgaveTxBounds txAccSpecs at *
  simp only [h, specs]
  exact fits

instance (c : Chain) (ms : List TxAccMeta) (sg : List Pubkey) (ix : ByteArray) :
    Decidable (AgaveTxBounds c ms sg ix) := by
  unfold AgaveTxBounds
  infer_instance

/-! ### What is always true -/

theorem sum_le_of_subset {α : Type} [BEq α] [LawfulBEq α] (f : α → Nat) : ∀ (ps l : List α), ps.Nodup → ps ⊆ l →
    (ps.map f).sum ≤ (l.map f).sum
  | [], _, _, _ => Nat.zero_le _
  | p :: ps, l, once, sub => by
    have mem : p ∈ l := sub List.mem_cons_self
    have rest : ps ⊆ l.erase p := fun q hq => by
      have ne : q ≠ p := fun e => (List.nodup_cons.mp once).1 (e ▸ hq)
      exact (List.mem_erase_of_ne ne).mpr (sub (List.mem_cons_of_mem _ hq))
    have ih := sum_le_of_subset f ps (l.erase p) (List.nodup_cons.mp once).2 rest
    have split : (l.map f).sum = f p + ((l.erase p).map f).sum := by
      have := ((List.perm_cons_erase mem).map f).sum_nat
      rwa [List.map_cons, List.sum_cons] at this
    rw [List.map_cons, List.sum_cons]
    omega

abbrev chainOf (l : List ChainAcct) : Chain := WitnessAuto.mkChain 1 l
def portfolios : List Pubkey := [key 20, key 21, key 22]

theorem listed {l : List ChainAcct} {k : Pubkey} (h : ((chainOf l).acctOrEmpty k).owner = key 1) :
    ∃ a ∈ l, a.key = k := by
  cases e : (chainOf l).accts k with
  | none =>
    simp only [Chain.acctOrEmpty, e] at h
    exact absurd h (by decide)
  | some a =>
    have found : l.find? (fun a => a.key == k) = some a := e
    exact ⟨a, List.mem_of_find?_eq_some found,
      eq_of_beq (List.find?_some (p := fun a : ChainAcct => a.key == k) found)⟩

/-- What is true of the accounts of an example, all of it decided. -/
structure Fine (l : List ChainAcct) (markets : List Pubkey) : Prop where
  isMarket : ∀ a ∈ l, MarketOf (chainOf l) (key 1) (key 10) a.key → a.key ∈ markets
  isPortfolio : ∀ a ∈ l, PortfolioOf (chainOf l) (key 1) (key 10) a.key → a.key ∈ portfolios
  sums : ∀ k ∈ markets, let m := marketAt (chainOf l) k
    heldIn (chainOf l) portfolios k (Positions.units SIDE_LONG) ≤ m.rawBasisLong.toNat ∧
    heldIn (chainOf l) portfolios k (Positions.units SIDE_SHORT) ≤ m.rawBasisShort.toNat ∧
    heldIn (chainOf l) portfolios k (·.posPnl.toNat) ≤ m.totalPosPnl.toNat ∧
    heldIn (chainOf l) portfolios k (fun p => if p.side = SIDE_FLAT then 0 else 1) ≤ m.activeLegs.toNat
  totals : ∀ p ∈ portfolios, SumsExact ((chainOf l).acctOrEmpty p).data
  free : ∀ p ∈ portfolios, ∀ j < 8, (positionIn ((chainOf l).acctOrEmpty p).data j).active = 0 →
    positionIn ((chainOf l).acctOrEmpty p).data j = noPosition
  once : ∀ p ∈ portfolios, ((positions (chainOf l) p).map (·.marketId)).Nodup
  real : ∀ p ∈ portfolios, ∀ q ∈ positions (chainOf l) p,
    MarketOf (chainOf l) (key 1) (key 10) q.market ∧ q.marketId = (marketAt (chainOf l) q.market).marketId ∧
    (q.side ≠ SIDE_FLAT ∨ 0 < q.posPnl) ∧ (q.side = SIDE_FLAT ∨ q.side = SIDE_LONG ∨ q.side = SIDE_SHORT) ∧
    (q.side = SIDE_FLAT ↔ q.rawBasis = 0) ∧
    (q.side ≠ SIDE_FLAT → (marketAt (chainOf l) q.market).status ≠ STATUS_RESOLVED) ∧
    q.cachedMm.toNat ≤ 2 ^ 57 ∧ q.cachedIm.toNat ≤ 2 ^ 57
  limits : ∀ k ∈ markets, Limits (marketAt (chainOf l) k)
  held : ∀ k ∈ markets ++ portfolios ++ [key 10], ((chainOf l).acctOrEmpty k).lamports ≠ 0

theorem Fine.market_of {l markets} (f : Fine l markets) {k : Pubkey} (h : MarketOf (chainOf l) (key 1) (key 10) k) :
    k ∈ markets := by
  obtain ⟨a, mem, rfl⟩ := listed h.1
  exact f.isMarket a mem h

theorem Fine.portfolio_of {l markets} (f : Fine l markets) {k : Pubkey}
    (h : PortfolioOf (chainOf l) (key 1) (key 10) k) :
    k ∈ portfolios := by
  obtain ⟨a, mem, rfl⟩ := listed h.1
  exact f.isPortfolio a mem h

theorem Fine.sane {l markets} (f : Fine l markets) : Sane (chainOf l) (key 1) (key 10) := by
  refine ⟨fun ps once all k hk => ?_, fun p hp => ?_, fun k hk => ?_, fun k hk => ?_⟩
  · have are : ps ⊆ portfolios := fun p h => f.portfolio_of (all p h)
    obtain ⟨a, b, d, e⟩ := f.sums k (f.market_of hk)
    have le : ∀ g : Rec.Leg → Nat, heldIn (chainOf l) ps k g ≤ heldIn (chainOf l) portfolios k g :=
      fun g => sum_le_of_subset _ ps portfolios once are
    exact ⟨Nat.le_trans (le _) a, Nat.le_trans (le _) b, Nat.le_trans (le _) d, Nat.le_trans (le _) e⟩
  · have mem := f.portfolio_of hp
    exact ⟨f.totals p mem, f.free p mem, f.once p mem, f.real p mem⟩
  · exact f.limits k (f.market_of hk)
  · refine f.held k (List.mem_append.mpr ?_)
    rcases hk with ⟨rfl, -⟩ | hk | hk
    · exact .inr List.mem_cons_self
    · exact .inl (List.mem_append_left _ (f.market_of hk))
    · exact .inl (List.mem_append_right _ (f.portfolio_of hk))

/-! ### What the sentences say about a call, without reading what it wrote -/

/-- A side that was not cut in the market stays not cut: the units only fall. -/
theorem uncut {r : TakeoverText.Call} (happened : r.Happened)
    (long : r.hit.m.rawBasisLong ≤ r.hit.m.oiLong) (short : r.hit.m.rawBasisShort ≤ r.hit.m.oiShort)
    (l : Rec.Leg) : sideUnits l r.hit.m' ≤ sideContracts l r.hit.m' := by
  obtain ⟨same, fewerL, fewerS, -⟩ := Percolator.Core.Proofs.TakeoverCalls.marketStays r happened
  have oiL : r.hit.m'.oiLong = r.hit.m.oiLong := by rw [same]
  have oiS : r.hit.m'.oiShort = r.hit.m.oiShort := by rw [same]
  unfold sideUnits sideContracts
  split
  · rw [oiL]
    exact UInt64.le_trans fewerL long
  · rw [oiS]
    exact UInt64.le_trans fewerS short

theorem held_one {c : Chain} {p k : Pubkey} (some_ : (positionAt c p k).side ≠ SIDE_FLAT) :
    positionAt c p k ∈ positions c p ∧ (positionAt c p k).market = k := by
  unfold positionAt TradeText.legsIn at some_ ⊢
  cases h : (positions c p).filter fun l => l.market = k with
  | nil =>
    rw [h] at some_
    exact absurd rfl some_
  | cons l rest =>
    have mem : l ∈ (positions c p).filter fun l => l.market = k := by
      rw [h]
      exact List.mem_cons_self
    obtain ⟨at_, key⟩ := List.mem_filter.mp mem
    exact ⟨at_, of_decide_eq_true key⟩

theorem le_sum {x : Nat} {l : List Nat} (h : x ∈ l) : x ≤ l.sum := by
  induction l with
  | nil => cases h
  | cons y l ih =>
    rw [List.sum_cons]
    rcases List.mem_cons.mp h with rfl | h
    · exact Nat.le_add_right _ _
    · exact Nat.le_trans (ih h) (Nat.le_add_left _ _)

theorem sum_skip (f : Pubkey → Nat) : ∀ ks : List Pubkey, ((ks.filter (f · ≠ 0)).map f).sum = (ks.map f).sum
  | [] => rfl
  | k :: ks => by
    rw [List.filter_cons]
    split
    · simp only [List.map_cons, List.sum_cons, sum_skip f ks]
    · next no =>
      have no : f k = 0 := by simpa using no
      simp only [List.map_cons, List.sum_cons, no, sum_skip f ks, Nat.zero_add]

/-- The vault covers all if it covers what the accounts of the example record. -/
theorem covered (l : List ChainAcct) (vault : Pubkey)
    (h : ((l.map (·.key)).map (owedBy (chainOf l) (key 1) (key 10))).sum ≤ tokens (chainOf l) vault) :
    VaultCovers (chainOf l) (key 1) (key 10) vault := by
  intro ks once
  unfold owedByAll
  rw [← sum_skip]
  refine Nat.le_trans (sum_le_of_subset _ _ _ (List.Nodup.sublist List.filter_sublist once) fun k mem => ?_) h
  have some_ := of_decide_eq_true (List.mem_filter.mp mem).2
  have ours : ((chainOf l).acctOrEmpty k).owner = key 1 := by
    unfold owedBy at some_
    split at some_
    · next is => exact is.1
    · split at some_
      · next is => exact is.1
      · exact absurd rfl some_
  obtain ⟨a, there, rfl⟩ := listed ours
  exact List.mem_map_of_mem there

end Percolator.Core.Proofs.TakeoverExample

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Core.Proofs.TakeoverExample."