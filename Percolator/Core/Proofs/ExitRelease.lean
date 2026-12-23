import Percolator.Core.Proofs.Exit
import Percolator.Core.Proofs.PortfolioSteps
import Percolator.Core.Proofs.PortfolioThen
import Percolator.Core.Proofs.PortfolioTotals
import Percolator.Core.Proofs.PortfolioAgain
import Percolator.Core.Proofs.PortfolioWorkable
import Percolator.Core.Proofs.Program
import Percolator.Core.Proofs.ClearPositionWorks
import Percolator.Core.Proofs.ClearPositionSane
import Percolator.Core.Proofs.ExactHistory
import Percolator.Core.Proofs.ExactPortfolio
import Percolator.Core.Proofs.ExactEach
import Percolator.Core.Proofs.HistoryMoneyAll

/-! # The way out, the holders: each is settled and its position in the market closed -/
set_option autoImplicit false

namespace Percolator.Core.Proofs.Exit
open LeanSVM LeanSVM.Verify Percolator Percolator.Core Percolator.Core.Audit Percolator.Core.Audit.Positions
open Percolator.Core.Audit.Exact Percolator.Core.Audit.Exit Percolator.Core.Audit.PortfolioText ConstructiveChainAuto
open Percolator.Core.Impl (PortfolioProgram.Program.entry)

/-- A call keeps the price of a market, and it can only start to wind it down. -/
def Calm (m m' : Rec.Market) : Prop :=
  m'.markPrice = m.markPrice ∧ m'.lastOracleSlot = m.lastOracleSlot ∧ m'.maxStaleness = m.maxStaleness ∧
  m'.marketId = m.marketId ∧ (m'.status = m.status ∨ m'.status = STATUS_WINDDOWN)

/-- What a call for the portfolio `p` leaves to everybody else. -/
structure Move (c c' : Chain) (pid dex p : Pubkey) : Prop where
  slot : c'.slot = c.slot
  market : ∀ k, MarketOf c pid dex k → MarketOf c' pid dex k ∧ Calm (marketAt c k) (marketAt c' k)
  back : ∀ k, MarketOf c' pid dex k → MarketOf c pid dex k
  portfolio : ∀ k, PortfolioOf c' pid dex k ↔ PortfolioOf c pid dex k
  others : ∀ q, q ≠ p → PortfolioOf c pid dex q → c'.acctOrEmpty q = c.acctOrEmpty q
  dexSame : c'.acctOrEmpty dex = c.acctOrEmpty dex

theorem Calm.refl (m : Rec.Market) : Calm m m := ⟨rfl, rfl, rfl, rfl, .inl rfl⟩

theorem Calm.trans {a b c : Rec.Market} (x : Calm a b) (y : Calm b c) : Calm a c := by
  obtain ⟨p1, t1, s1, i1, w1⟩ := x
  obtain ⟨p2, t2, s2, i2, w2⟩ := y
  refine ⟨p2.trans p1, t2.trans t1, s2.trans s1, i2.trans i1, ?_⟩
  rcases w2 with same | down
  · rcases w1 with first | first
    · exact .inl (same.trans first)
    · exact .inr (same.trans first)
  · exact .inr down

theorem Move.refl (c : Chain) (pid dex p : Pubkey) : Move c c pid dex p :=
  ⟨rfl, fun _ is => ⟨is, Calm.refl _⟩, fun _ is => is, fun _ => Iff.rfl, fun _ _ _ => rfl, rfl⟩

theorem Move.trans {a b c : Chain} {pid dex p : Pubkey} (x : Move a b pid dex p) (y : Move b c pid dex p) :
    Move a c pid dex p := by
  refine ⟨y.slot.trans x.slot, fun k is => ?_, fun k is => x.back k (y.back k is),
    fun k => (y.portfolio k).trans (x.portfolio k), fun q ne is => ?_,
    y.dexSame.trans x.dexSame⟩
  · obtain ⟨is1, calm1⟩ := x.market k is
    obtain ⟨is2, calm2⟩ := y.market k is1
    exact ⟨is2, calm1.trans calm2⟩
  · exact (y.others q ne ((x.portfolio q).mpr is)).trans (x.others q ne is)

/-- Every market of the portfolio can be settled and closed: it winds down, is resolved, or has a young price. -/
def Settles (c : Chain) (p : Pubkey) : Prop := ∀ l ∈ positions c p,
  (marketAt c l.market).status = STATUS_WINDDOWN ∨ (marketAt c l.market).status = STATUS_RESOLVED ∨
  ((marketAt c l.market).status = STATUS_ACTIVE ∧ Young c (marketAt c l.market))

/-- What a portfolio holds after a call for it, in one market: nothing that is open, and no locked money. -/
def Freed (c : Chain) (mkt p : Pubkey) : Prop :=
  ∀ l ∈ positions c p, l.market = mkt → l.side = SIDE_FLAT ∧ l.lockedMm = 0

theorem slot_after {entry : Ptr → SolanaM Unit} {op : UInt8} {n : Nat} (d : Attempt entry op n) (ok : d.ok) :
    d.after.slot = d.c.slot := by
  rw [d.after_eq ok]
  unfold Attempt.committed
  obtain ⟨post, run⟩ := ok
  rw [run]
  rfl

private theorem same_leg {ls : List Rec.Leg} (once : (ls.map (·.marketId)).Nodup) {a b : Rec.Leg}
    (ha : a ∈ ls) (hb : b ∈ ls) (same : a.marketId = b.marketId) : a = b := by
  induction ls with
  | nil => exact absurd ha List.not_mem_nil
  | cons x xs ih =>
    simp only [List.map_cons, List.nodup_cons, List.mem_map, not_exists, not_and] at once
    rcases List.mem_cons.mp ha with first | inA
    · rcases List.mem_cons.mp hb with second | inB
      · exact first.trans second.symm
      · exact absurd (first ▸ same).symm (once.1 b inB)
    · rcases List.mem_cons.mp hb with second | inB
      · exact absurd (second ▸ same) (once.1 a inA)
      · exact ih once.2 inA inB

/-! ### The call of a refresh, or of mode 0, for one portfolio -/

/-- The markets of a portfolio, in ascending number. -/
def keysOf (c : Chain) (p : Pubkey) : List Pubkey :=
  ((positions c p).mergeSort (fun a b => decide (a.marketId.toNat ≤ b.marketId.toNat))).map (·.market)

def metasOf (c : Chain) (dex p : Pubkey) : List TxAccMeta :=
  ⟨dex, false⟩ :: writable p :: (keysOf c p).map writable

/-- What the two calls need of the chain and of the portfolio. -/
structure Holder (c : Chain) (pid dex vault p : Pubkey) : Prop where
  ready : Ready c pid dex vault
  is : PortfolioOf c pid dex p
  there : DexOf c pid dex
  lives : (c.acctOrEmpty dex).lamports ≠ 0
  numbered : ∀ k, MarketOf c pid dex k → (marketAt c k).marketId ≠ 0

namespace Holder
variable {c : Chain} {pid dex vault p : Pubkey}

theorem keys_perm (c : Chain) (p : Pubkey) : (keysOf c p).Perm ((positions c p).map (·.market)) :=
  (List.mergeSort_perm _ _).map _

theorem leg (h : Holder c pid dex vault p) {l : Rec.Leg} (m : l ∈ positions c p) :
    MarketOf c pid dex l.market ∧ l.marketId = (marketAt c l.market).marketId :=
  have all := ((h.ready.sane.2.1 p h.is).2.2.2 l m)
  ⟨all.1, all.2.1⟩

theorem once (h : Holder c pid dex vault p) : ((positions c p).map (·.marketId)).Nodup :=
  (h.ready.sane.2.1 p h.is).2.2.1

theorem mem_keys (_h : Holder c pid dex vault p) {k : Pubkey} (m : k ∈ keysOf c p) :
    ∃ l ∈ positions c p, l.market = k :=
  List.mem_map.mp ((keys_perm c p).mem_iff.mp m)

theorem rising (h : Holder c pid dex vault p) :
    ((keysOf c p).map fun k => (marketAt c k).marketId.toNat).Pairwise (· < ·) := by
  let le : Rec.Leg → Rec.Leg → Bool := fun a b => decide (a.marketId.toNat ≤ b.marketId.toNat)
  obtain ⟨sorted, made⟩ : ∃ s, s = (positions c p).mergeSort le := ⟨_, rfl⟩
  have perm : sorted.Perm (positions c p) := by
    rw [made]
    exact List.mergeSort_perm _ _
  have ordered : sorted.Pairwise (fun a b => le a b = true) := by
    rw [made]
    refine List.pairwise_mergeSort (le := le) (fun a b d x y => ?_) (fun a b => ?_) _
    · simp only [le, decide_eq_true_eq] at x y ⊢
      omega
    · simp only [le, Bool.or_eq_true, decide_eq_true_eq]
      omega
  have numbers : (sorted.map fun l : Rec.Leg => l.marketId).Nodup := by
    have was := h.once
    exact List.Perm.nodup (List.Perm.map (fun l : Rec.Leg => l.marketId) perm).symm was
  have apart : sorted.Pairwise (fun a b => a.marketId ≠ b.marketId) := List.pairwise_map.mp numbers
  have eq : (keysOf c p).map (fun k => (marketAt c k).marketId.toNat) = sorted.map (·.marketId.toNat) := by
    change (((positions c p).mergeSort le).map (·.market)).map _ = _
    rw [← made, List.map_map]
    refine List.map_congr_left fun l m => ?_
    change (marketAt c l.market).marketId.toNat = l.marketId.toNat
    rw [(h.leg (perm.mem_iff.mp m)).2]
  rw [eq]
  refine List.pairwise_map.mpr ((ordered.and apart).imp fun {a b} ⟨x, y⟩ => ?_)
  simp only [le, decide_eq_true_eq] at x
  exact Nat.lt_of_le_of_ne x fun same => y (UInt64.toNat_inj.mp same)

theorem nodup (h : Holder c pid dex vault p) : ((metasOf c dex p).map TxAccMeta.key).Nodup := by
  have keys : (metasOf c dex p).map TxAccMeta.key = dex :: p :: keysOf c p := by
    simp [metasOf, writable, List.map_map, Function.comp_def]
  rw [keys]
  have marketSize : ∀ k ∈ keysOf c p, (c.acctOrEmpty k).data.size = Rec.Market.size.toNat := fun k m => by
    obtain ⟨l, inside, rfl⟩ := h.mem_keys m
    exact (h.leg inside).1.2.1
  have keysOnce : (keysOf c p).Nodup := by
    refine List.Pairwise.of_map (fun k => (marketAt c k).marketId.toNat) (fun a b lt same => ?_) h.rising
    subst same
    exact Nat.lt_irrefl _ lt
  refine List.nodup_cons.mpr ⟨fun m => ?_, List.nodup_cons.mpr ⟨fun m => ?_, keysOnce⟩⟩
  · rcases List.mem_cons.mp m with eq | m
    · exact absurd (h.there.2.1.symm.trans (eq ▸ h.is.2.1)) (by decide)
    · exact absurd (h.there.2.1.symm.trans (marketSize dex m)) (by decide)
  · exact absurd (h.is.2.1.symm.trans (marketSize p m)) (by decide)

theorem fits (h : Holder c pid dex vault p) (ix : ByteArray) (small : ix.size ≤ 2) :
    AgaveTxBounds c (metasOf c dex p) [] ix := by
  have eight : (positions c p).length ≤ 8 := by
    unfold positions
    exact Nat.le_trans (List.length_filter_le _ _) (by simp)
  have length : (metasOf c dex p).length = (positions c p).length + 2 := by
    simp [metasOf, keysOf, List.length_mergeSort]
  exact LocalTxSetup.bounds (progId := pid)
    ⟨fun _ _ => h.ready.sizes _, by rw [length]; exact Nat.le_trans (Nat.add_le_add_right eight 2) (by decide),
      Nat.le_trans small (by decide), h.nodup⟩

def call (h : Holder c pid dex vault p) (op : UInt8) (ix : ByteArray) (small : ix.size ≤ 2)
    (long : (0 : UInt64).toNat < ix.size) (byte : byteArrayRead ix 0 = op) : Call op :=
  { c := c, pid := pid, sg := [], ix := ix, metas := metasOf c dex p, cpi := defaultCpiHandler, linked := [],
    returns := fun _ _ => none, enough := by simp [metasOf]; exact Nat.le_add_left _ _, fits := h.fits ix small,
    opcode := ⟨long, byte⟩, policy := defaultCpiHandler_satisfies_cpiPolicyNested _, unlinked := unlinked_nil }

end Holder

/-- What the refresh and mode 0 must show about the counts. -/
def KeepsCounts : Prop := ∀ {op : UInt8} (r : Call op), r.isRefresh ∨ r.isClose → r.Happened →
  ExactCounts r.c r.pid r.dex.key → ExactCounts r.after r.pid r.dex.key

/-- A flat position owes nothing, so it is never broke. -/
theorem flat_not_broke {op : UInt8} (r : Call op) {l : Rec.Leg} (flat : l.side = SIDE_FLAT) : ¬ r.Broke l := by
  intro broke
  have none : r.result l = 0 := ite_eq_left flat
  have loss : r.loss l = 0 := by
    unfold Call.loss
    rw [none]
    omega
  have debt : r.debt l = 0 := by
    unfold Call.debt
    rw [loss, Nat.zero_sub]
  unfold Call.Broke Call.missing at broke
  omega

/-- Which positions are broke does not depend on the call, only on the chain and the portfolio. -/
theorem broke_same {x y : UInt8} (a : Call x) (b : Call y) (c : a.c = b.c) (p : a.portfolio.key = b.portfolio.key)
    (l : Rec.Leg) : a.Broke l ↔ b.Broke l := by
  have header : a.h = b.h := by
    change Rec.Portfolio.readBytes (a.c.acctOrEmpty a.portfolio.key).data =
      Rec.Portfolio.readBytes (b.c.acctOrEmpty b.portfolio.key).data
    rw [c, p]
  have market : a.m = b.m := funext fun l => by unfold Call.m; rw [c]
  have mine : a.mine = b.mine := by unfold Call.mine; rw [c, p]
  have result : a.result = b.result := funext fun l => by unfold Call.result; rw [market]
  have gain : a.gain = b.gain := funext fun l => by unfold Call.gain; rw [result]
  have loss : a.loss = b.loss := funext fun l => by unfold Call.loss; rw [result]
  have left : a.left = b.left := funext fun l => by unfold Call.left; rw [loss]
  have kept : a.kept = b.kept := funext fun l => by unfold Call.kept; rw [left, market]
  have debt : a.debt = b.debt := funext fun l => by unfold Call.debt; rw [loss]
  have paid : a.paid = b.paid := funext fun l => by unfold Call.paid; rw [market, gain]
  have older : a.older = b.older := funext fun l => by unfold Call.older; rw [mine]
  have free : a.free = b.free := by unfold Call.free; rw [header, left, kept, paid, mine]
  unfold Call.Broke Call.missing
  rw [free, debt, older]

/-- What the calls for one portfolio leave. -/
def Legs (c : Chain) (p : Pubkey) : Prop := ∀ l ∈ positions c p,
  (l.side = SIDE_FLAT → l.lockedMm = 0) ∧ (l.side ≠ SIDE_FLAT → l.entryK = index (marketAt c l.market) l.side)

/-- What a successful refresh or mode 0 does, as far as the way out needs it. -/
theorem moved {op : UInt8} (keeps : KeepsCounts) {c : Chain} {pid dex vault p : Pubkey}
    (h : Holder c pid dex vault p) (r : Call op) (which : r.isRefresh ∨ r.isClose) (ok : r.ok)
    (atC : r.c = c) (atPid : r.pid = pid) (atDex : r.dex.key = dex) (atP : r.portfolio.key = p)
    (atKeys : r.markets.map (·.key) = keysOf c p) :
    Ready r.after pid dex vault ∧ Move c r.after pid dex p ∧ Legs r.after p := by
  subst atC atPid atDex atP
  have happ : r.Happened := ⟨ok, h.ready.sane⟩
  obtain ⟨only, -, -⟩ := Proofs.PortfolioRan.onlyTheseAccounts r which ok
  have sane := (Proofs.PortfolioSane.headerStays r which happ).2
  have market := fun k => Proofs.PortfolioSane.market_iff which happ k
  have portfolio := fun k => Proofs.PortfolioSane.portfolio_iff which happ k
  have keyMarket : ∀ k ∈ r.markets.map (·.key), MarketOf r.c r.pid r.dex.key k := fun k m => by
    obtain ⟨l, inside, rfl⟩ := h.mem_keys (atKeys ▸ m)
    exact (h.leg inside).1
  have out : ∀ k, k ≠ r.portfolio.key → k ∉ r.markets.map (·.key) →
      r.after.acctOrEmpty k = r.c.acctOrEmpty k := fun k a b =>
    r.after_of_onlyChanges ok only fun m => (List.mem_cons.mp m).elim a b
  have records : ∀ k ∈ r.portfolio.key :: r.markets.map (·.key),
      MarketOf r.c r.pid r.dex.key k ∨ PortfolioOf r.c r.pid r.dex.key k := fun k m => by
    rcases List.mem_cons.mp m with first | rest
    · exact .inr (first ▸ h.is)
    · exact .inl (keyMarket k rest)
  have once : (r.portfolio.key :: r.markets.map (·.key)).Nodup := by
    have all := h.nodup
    have keys : (metasOf r.c r.dex.key r.portfolio.key).map TxAccMeta.key =
        r.dex.key :: r.portfolio.key :: keysOf r.c r.portfolio.key := by
      simp [metasOf, writable, List.map_map, Function.comp_def]
    rw [keys] at all
    rw [atKeys]
    exact (List.nodup_cons.mp all).2
  have ready : Ready r.after r.pid r.dex.key vault := by
    have notVault : vault ∉ r.portfolio.key :: r.markets.map (·.key) := fun m => by
      have size := h.ready.token
      rcases records vault m with is | is
      · exact absurd (size.symm.trans is.2.1) (by decide)
      · exact absurd (size.symm.trans is.2.1) (by decide)
    refine h.ready.step once records (fun k no => out k (fun e => no (e ▸ List.mem_cons_self ..))
      (fun m => no (List.mem_cons_of_mem _ m))) (fun k m => ?_) sane (keeps r which happ h.ready.exact)
      (Proofs.PortfolioAgain.moneyIsThere r which happ r.dex.key vault notVault)
    rcases records k m with is | is
    · exact ((market k).mpr is).2.1.trans is.2.1.symm
    · exact ((portfolio k).mpr is).2.1.trans is.2.1.symm
  have move : Move r.c r.after r.pid r.dex.key r.portfolio.key := by
    refine ⟨slot_after r ok, fun k is => ⟨(market k).mpr is, ?_⟩, fun k => (market k).mp,
      portfolio, fun q ne is => ?_, ?_⟩
    · have notP : k ≠ r.portfolio.key := fun e =>
        absurd (is.2.1.symm.trans (e ▸ h.is.2.1)) (by decide)
      by_cases mine : k ∈ r.markets.map (·.key)
      · obtain ⟨l, inside, rfl⟩ := h.mem_keys (atKeys ▸ mine)
        by_cases broke : r.Broke l
        · have close : r.isClose := which.resolve_left fun refresh =>
            Proofs.PortfolioMoney.brokeIsRefused r refresh happ l inside broke
          obtain ⟨moneyAndSides, -, status, -⟩ :=
            Proofs.PortfolioMoney.othersInTheMarket r close happ l inside broke
          unfold OnlyMoneyAndSides at moneyAndSides
          exact ⟨congrArg (·.markPrice) moneyAndSides, congrArg (·.lastOracleSlot) moneyAndSides,
            congrArg (·.maxStaleness) moneyAndSides, congrArg (·.marketId) moneyAndSides, status⟩
        · have money := ((Proofs.PortfolioThen.positionsStay r which happ).1 l inside broke).1
          unfold OnlyMoneyMoved at money
          exact ⟨congrArg (·.markPrice) money, congrArg (·.lastOracleSlot) money,
            congrArg (·.maxStaleness) money, congrArg (·.marketId) money, .inl (congrArg (·.status) money)⟩
      · have same : marketAt r.after k = marketAt r.c k := by
          unfold marketAt
          rw [out k notP mine]
        rw [same]
        exact Calm.refl _
    · refine out q ne fun m => ?_
      exact absurd (is.2.1.symm.trans (keyMarket q m).2.1) (by decide)
    · refine out _ (fun e => absurd (h.there.2.1.symm.trans (e ▸ h.is.2.1)) (by decide)) fun m => ?_
      exact absurd (h.there.2.1.symm.trans (keyMarket _ m).2.1) (by decide)
  refine ⟨ready, move, fun l' inside => ?_⟩
  have isAfter : PortfolioOf r.after r.pid r.dex.key r.portfolio.key := (portfolio _).mpr h.is
  have onceAfter := (sane.2.1 _ isAfter).2.2.1
  refine ⟨fun flat => ?_, fun open_ => ?_⟩
  · obtain ⟨l, mine, number, locked⟩ := (Proofs.PortfolioThen.locksAreSeparate r which happ).1 l' inside
    obtain ⟨l2, mine2, number2, sound, stays⟩ := (Proofs.PortfolioThen.positionsStay r which happ).2 l' inside
    obtain ⟨l3, inside3, made⟩ :=
      ((Proofs.PortfolioThen.positionsStay r which happ).1 l2 mine2 sound).2 stays
    have eq3 : l3 = l' := same_leg onceAfter inside3 inside (by rw [made]; exact number2)
    have eq2 : l2 = l := same_leg h.once mine2 mine (number2.trans number.symm)
    have side : l.side = SIDE_FLAT := by
      rw [← eq2, ← flat, ← eq3, made]
    have basis : l.rawBasis = 0 := ((h.ready.sane.2.1 _ h.is).2.2.2 l mine).2.2.2.2.1.mp side
    have zero : mm l (r.m l) = 0 := ite_eq_left basis
    have kept : r.kept l = 0 := by
      unfold Call.kept
      rw [zero, Nat.min_zero]
    have lacks : r.lacks l = 0 := by
      unfold Call.lacks
      rw [zero, Nat.zero_sub]
    rw [kept, lacks, Nat.zero_min] at locked
    exact UInt64.toNat_inj.mp locked
  · exact ((Proofs.PortfolioThen.upToDateAfterwards r which happ).1 l' inside open_).1

/-- **A refresh or mode 0 works** for a portfolio whose markets can all be settled, and leaves it up to date. -/
theorem settle (keeps : KeepsCounts) {c : Chain} {pid dex vault p : Pubkey} (h : Holder c pid dex vault p)
    (can : Settles c p) : ∃ c', (∀ m c'', Unsigned pid c' m c'' → Unsigned pid c (m + 1) c'') ∧
      Ready c' pid dex vault ∧ Move c c' pid dex p ∧ Legs c' p := by
  have writableAll : ∀ (op : UInt8) (ix : ByteArray) (small : ix.size ≤ 2) (long : (0 : UInt64).toNat < ix.size)
      (byte : byteArrayRead ix 0 = op), let r := h.call op ix small long byte
      r.portfolio.writable ∧ (∀ m ∈ r.markets, m.writable ∧ (marketAt r.c m.key).marketId ≠ 0) ∧
      r.markets.map (·.key) = keysOf c p := by
    intro op ix small long byte r
    have can_ : ∀ k, k = p ∨ k ∈ keysOf c p → metaIsWritable (metasOf c dex p) k = true := fun k is => by
      rcases is with rfl | is <;> simp [metaIsWritable, metasOf, writable, *]
    have keys : r.markets.map (·.key) = keysOf c p := by
      change (((metasOf c dex p).drop 2).map _).map _ = _
      simp [metasOf, writable, List.map_map, Function.comp_def, Attempt.accountAt]
    refine ⟨can_ p (.inl rfl), fun m inside => ?_, keys⟩
    have mine : m.key ∈ keysOf c p := keys ▸ List.mem_map_of_mem inside
    refine ⟨?_, ?_⟩
    · obtain ⟨am, -, rfl⟩ := List.mem_map.mp (show m ∈ (r.metas.drop _).map _ from inside)
      exact can_ am.key (.inr mine)
    · obtain ⟨l, inL, same⟩ := h.mem_keys mine
      exact h.numbered _ (same ▸ (h.leg inL).1)
  have works : ∀ (op : UInt8) (ix : ByteArray) (small : ix.size ≤ 2) (long : (0 : UInt64).toNat < ix.size)
      (byte : byteArrayRead ix 0 = op), let r := h.call op ix small long byte
      (ix = ⟨#[IxOp.refreshLeg]⟩ → (∀ l ∈ r.mine, ¬ r.Broke l) → r.ok) ∧
      (ix = ⟨#[IxOp.liquidate, 0]⟩ → (∃ l ∈ r.mine, r.Broke l) → (∀ l ∈ r.mine, r.Broke l →
        (r.m l).status = STATUS_WINDDOWN ∨ ((r.m l).status = STATUS_ACTIVE ∧ Young r.c (r.m l))) → r.ok) := by
    intro op ix small long byte r
    obtain ⟨up, each, keys⟩ := writableAll op ix small long byte
    refine Proofs.PortfolioWorkable.oneOfThemWorks r vault h.ready.sane h.ready.backed h.ready.few h.there h.lives
      h.is ?_ ?_ up each
    · rw [keys]
      exact Holder.keys_perm c p
    · have rising := h.rising
      rw [← keys, List.map_map] at rising
      exact rising
  let r0 := h.call IxOp.refreshLeg ⟨#[IxOp.refreshLeg]⟩ (by decide) (by decide) (by decide)
  let r1 := h.call IxOp.liquidate ⟨#[IxOp.liquidate, 0]⟩ (by decide) (by decide) (by decide)
  by_cases broke : ∃ l ∈ positions c p, r1.Broke l
  · have ok : r1.ok := by
      refine (works _ _ (by decide) (by decide) (by decide)).2 rfl broke fun l inside isBroke => ?_
      rcases can l inside with down | resolved | active
      · exact .inl down
      · have open_ : l.side ≠ SIDE_FLAT := fun flat => flat_not_broke r1 flat isBroke
        exact absurd resolved (((h.ready.sane.2.1 p h.is).2.2.2 l inside).2.2.2.2.2.1 open_)
      · exact .inr active
    obtain ⟨ready, move, legs⟩ := moved keeps h r1 (.inr ⟨rfl, by
        change byteArrayRead ⟨#[IxOp.liquidate, 0]⟩ 1 = 0
        decide⟩) ok rfl rfl rfl rfl
      (writableAll _ _ (by decide) (by decide) (by decide)).2.2
    let d : Attempt Impl.PortfolioProgram.closeBroken.entry IxOp.liquidate 0 :=
      { c := c, pid := pid, sg := [], ix := r1.ix, metas := r1.metas, cpi := r1.cpi, linked := r1.linked,
        returns := r1.returns, enough := Nat.zero_le _, fits := r1.fits, opcode := r1.opcode, policy := r1.policy,
        unlinked := r1.unlinked }
    have table : Impl.PortfolioProgram.closeBroken.entry ACC_MEM_LO r1.start =
        Impl.PortfolioProgram.Program.entry ACC_MEM_LO r1.start := by
      rw [Proofs.PortfolioRan.close_start, Impl.PortfolioProgram.closeBroken.entry_eq]
    have same : Impl.PortfolioProgram.closeBroken.entry ACC_MEM_LO d.start =
        Impl.PortfolioProgram.Program.entry ACC_MEM_LO r1.start := table
    have dOk : d.ok := by
      obtain ⟨post, run⟩ := ok
      exact ⟨post, same.trans run⟩
    have after : d.after = r1.after := by
      unfold Attempt.after Attempt.committed
      rw [same]
      rfl
    refine ⟨r1.after, fun m c'' rest => ?_, ready, move, legs⟩
    exact of_call (routes (by simp [rows] : (IxOp.liquidate, Impl.PortfolioProgram.closeBroken.entry) ∈ rows)) d
      rfl dOk (after ▸ rest)
  · have ok : r0.ok := by
      refine (works _ _ (by decide) (by decide) (by decide)).1 rfl fun l inside isBroke => ?_
      exact broke ⟨l, inside, (broke_same r0 r1 rfl rfl l).mp isBroke⟩
    obtain ⟨ready, move, legs⟩ := moved keeps h r0 (.inl rfl) ok rfl rfl rfl rfl
      (writableAll _ _ (by decide) (by decide) (by decide)).2.2
    let d : Attempt Impl.PortfolioProgram.refresh.entry IxOp.refreshLeg 0 :=
      { c := c, pid := pid, sg := [], ix := r0.ix, metas := r0.metas, cpi := r0.cpi, linked := r0.linked,
        returns := r0.returns, enough := Nat.zero_le _, fits := r0.fits, opcode := r0.opcode, policy := r0.policy,
        unlinked := r0.unlinked }
    have table : Impl.PortfolioProgram.refresh.entry ACC_MEM_LO r0.start =
        Impl.PortfolioProgram.Program.entry ACC_MEM_LO r0.start := by
      rw [Proofs.PortfolioRan.refresh_start, Impl.PortfolioProgram.refresh.entry_eq]
    have same : Impl.PortfolioProgram.refresh.entry ACC_MEM_LO d.start =
        Impl.PortfolioProgram.Program.entry ACC_MEM_LO r0.start := table
    have dOk : d.ok := by
      obtain ⟨post, run⟩ := ok
      exact ⟨post, same.trans run⟩
    have after : d.after = r0.after := by
      unfold Attempt.after Attempt.committed
      rw [same]
      rfl
    refine ⟨r0.after, fun m c'' rest => ?_, ready, move, legs⟩
    exact of_call (routes (by simp [rows] : (IxOp.refreshLeg, Impl.PortfolioProgram.refresh.entry) ∈ rows)) d
      rfl dOk (after ▸ rest)

theorem booked_of {pid dex vault : Pubkey} {mine : List Pubkey} {c a b : Chain}
    (same : ∀ k, b.acctOrEmpty k = a.acctOrEmpty k) (was : MoneyBooked pid dex vault mine c a) :
    MoneyBooked pid dex vault mine c b := by
  have owed : owedBy b pid dex = owedBy a pid dex := funext fun k => by
    have m : marketAt b k = marketAt a k := by
      unfold marketAt
      rw [same k]
    have q : portfolioAt b k = portfolioAt a k := by
      unfold portfolioAt
      rw [same k]
    have mo : MarketOf b pid dex k = MarketOf a pid dex k := by
      unfold MarketOf
      rw [same k, m]
    have po : PortfolioOf b pid dex k = PortfolioOf a pid dex k := by
      unfold PortfolioOf
      rw [same k, q]
    unfold owedBy
    simp only [m, q, mo, po]
  have all : ∀ ks, owedByAll b pid dex ks = owedByAll a pid dex ks := fun ks => by
    unfold owedByAll
    rw [owed]
  have held : tokens b vault = tokens a vault := by
    unfold tokens
    rw [same]
  exact ⟨by rw [all, held]; exact was.1, fun k no => (congrFun owed k).trans (was.2 k no)⟩

/-! ### Then ClearPosition, if a position is still open in the market -/

theorem clear {c : Chain} {pid dex vault p mkt : Pubkey} (h : Holder c pid dex vault p)
    (is : MarketOf c pid dex mkt) (winding : (marketAt c mkt).status = STATUS_WINDDOWN) (legs : Legs c p)
    {l : Rec.Leg} (inside : l ∈ positions c p) (here : l.market = mkt) (open_ : l.side ≠ SIDE_FLAT) :
    ∃ c', (∀ m c'', Unsigned pid c' m c'' → Unsigned pid c (m + 1) c'') ∧ Ready c' pid dex vault ∧
      Move c c' pid dex p ∧ Freed c' mkt p := by
  have different : mkt ≠ p := fun e => absurd (is.2.1.symm.trans (e ▸ h.is.2.1)) (by decide)
  have nodup : ([writable mkt, writable p].map TxAccMeta.key).Nodup := by
    simp [writable, different]
  have fits : AgaveTxBounds c [writable mkt, writable p] [] ⟨#[IxOp.clearDeadLeg]⟩ :=
    LocalTxSetup.bounds (progId := pid) ⟨fun _ _ => h.ready.sizes _, by
      change 2 ≤ MAX_TX_ACCOUNTS
      decide, by
      change 1 ≤ PACKET_DATA_SIZE
      decide, nodup⟩
  have mLives : (c.acctOrEmpty mkt).lamports ≠ 0 := h.ready.sane.2.2.2 mkt (.inl is)
  have pLives : (c.acctOrEmpty p).lamports ≠ 0 := h.ready.sane.2.2.2 p (.inr h.is)
  have live : Live c [writable mkt, writable p] := by
    intro k w a get
    have listed : k = mkt ∨ k = p := by
      simp only [metaIsWritable, writable, List.any_cons, List.any_nil, Bool.or_false, Bool.and_true,
        Bool.or_eq_true, beq_iff_eq] at w
      exact w.imp Eq.symm Eq.symm
    have eq : c.acctOrEmpty k = a := by simp only [Chain.acctOrEmpty, get]
    rw [← eq]
    rcases listed with rfl | rfl
    · exact mLives
    · exact pLives
  have entry : l.entryK = index (marketAt c mkt) l.side := here ▸ (legs l inside).2 open_
  have fine := Proofs.ClearPosition.itWorks c pid dex (writable mkt) (writable p) [] l vault fits live h.ready.sane
    h.ready.backed is h.is rfl rfl inside here open_ entry (.inl winding)
  let d : Attempt Impl.ClearPosition.clearEntry IxOp.clearDeadLeg 0 :=
    { c := c, pid := pid, sg := [], ix := ⟨#[IxOp.clearDeadLeg]⟩, metas := [writable mkt, writable p],
      cpi := defaultCpiHandler, linked := [], returns := fun _ _ => none, enough := Nat.zero_le _, fits := fits,
      opcode := by
        change (0 : UInt64).toNat < 1 ∧ byteArrayRead ⟨#[IxOp.clearDeadLeg]⟩ 0 = IxOp.clearDeadLeg
        decide,
      policy := defaultCpiHandler_satisfies_cpiPolicyNested _, unlinked := unlinked_nil }
  let r : Audit.ClearPosition.Clear :=
    ⟨c, pid, dex, [], ⟨#[IxOp.clearDeadLeg]⟩, writable mkt, writable p, fits, rfl, fine, h.ready.sane, h.is⟩
  have ok : d.ok := by
    have start : d.start = serializeTx c [writable mkt, writable p] [] ⟨#[IxOp.clearDeadLeg]⟩ pid := rfl
    have accepted := fine
    unfold Audit.ClearPosition.clearOk HandlerContract.Contract.succeeded at accepted
    unfold Attempt.ok
    rw [start]
    cases e : Impl.ClearPosition.clearEntry ACC_MEM_LO
        (serializeTx c [writable mkt, writable p] [] ⟨#[IxOp.clearDeadLeg]⟩ pid) with
    | err _ _ => simp [e] at accepted
    | ok u post => exact ⟨post, rfl⟩
  have same : ∀ k, d.committed.acctOrEmpty k = r.after.acctOrEmpty k := Never.clear_same r (d.ran ok)
  obtain ⟨⟨l', only, money, others⟩, booked, market, portfolio, lamports, rest, sane⟩ :=
    Proofs.ClearPosition.closesOnePosition r
  have counts : ExactCounts r.after pid dex := Proofs.Exact.clear_keeps r h.ready.exact
  have market' : MarketOf r.after pid dex mkt := market
  have portfolio' : PortfolioOf r.after pid dex p := portfolio
  obtain ⟨A, made⟩ : ∃ A, A = r.after := ⟨_, rfl⟩
  rw [← made] at counts market' portfolio' sane
  have same' : ∀ k, d.committed.acctOrEmpty k = A.acctOrEmpty k := fun k => made ▸ same k
  have lamports' : ∀ k ∈ [mkt, p], (A.acctOrEmpty k).lamports = (c.acctOrEmpty k).lamports := made ▸ lamports
  have booked' : ∀ dx v, v ∉ [mkt, p] → MoneyBooked pid dx v [mkt, p] c A := made ▸ booked
  have outside : ∀ k ∉ [mkt, p], A.acctOrEmpty k = c.acctOrEmpty k := fun k no => by
    have eq : r.after.accts k = c.accts k := rest k no
    rw [made]
    unfold Chain.acctOrEmpty
    rw [eq]
  have after : ∀ k, d.after.acctOrEmpty k = A.acctOrEmpty k := fun k => by
    refine (d.after_acct ok ?_).trans (same' k)
    by_cases mine : k ∈ [mkt, p]
    · refine .inl ?_
      rw [same' k, lamports' k mine]
      rcases List.mem_cons.mp mine with rfl | mine
      · exact mLives
      · exact List.mem_singleton.mp mine ▸ pLives
    · exact .inr ((same' k).trans (outside k mine))
  have marketData : ∀ k, MarketOf d.after pid dex k ↔ MarketOf A pid dex k := fun k => by
    unfold MarketOf marketAt
    rw [after k]
  have portfolioData : ∀ k, PortfolioOf d.after pid dex k ↔ PortfolioOf A pid dex k := fun k => by
    unfold PortfolioOf portfolioAt
    rw [after k]
  have marketIff : ∀ k, MarketOf d.after pid dex k ↔ MarketOf c pid dex k := fun k => by
    refine (marketData k).trans ?_
    by_cases mine : k ∈ [mkt, p]
    · rcases List.mem_cons.mp mine with rfl | mine
      · exact ⟨fun _ => is, fun _ => market'⟩
      · have eq : k = p := List.mem_singleton.mp mine
        refine ⟨fun m => ?_, fun m => ?_⟩
        · exact absurd (m.2.1.symm.trans (show (A.acctOrEmpty k).data.size = Rec.Portfolio.accountSize.toNat from
          eq ▸ portfolio'.2.1)) (by decide)
        · exact absurd (m.2.1.symm.trans (eq ▸ h.is.2.1 : (c.acctOrEmpty k).data.size = _)) (by decide)
    · unfold MarketOf marketAt
      rw [outside k mine]
  have portfolioIff : ∀ k, PortfolioOf d.after pid dex k ↔ PortfolioOf c pid dex k := fun k => by
    refine (portfolioData k).trans ?_
    by_cases mine : k ∈ [mkt, p]
    · rcases List.mem_cons.mp mine with first | mine
      · refine ⟨fun x => ?_, fun x => ?_⟩
        · exact absurd (x.2.1.symm.trans (show (A.acctOrEmpty k).data.size = Rec.Market.size.toNat from
          first ▸ market'.2.1)) (by decide)
        · exact absurd (x.2.1.symm.trans (first ▸ is.2.1 : (c.acctOrEmpty k).data.size = _)) (by decide)
      · have eq : k = p := List.mem_singleton.mp mine
        exact ⟨fun _ => eq ▸ h.is, fun _ => eq ▸ portfolio'⟩
    · unfold PortfolioOf portfolioAt
      rw [outside k mine]
  have ready : Ready d.after pid dex vault := by
    have notVault : vault ∉ [mkt, p] := fun m => by
      have size := h.ready.token
      rcases List.mem_cons.mp m with first | m
      · exact absurd (size.symm.trans (first ▸ is.2.1 : (c.acctOrEmpty vault).data.size = _)) (by decide)
      · exact absurd (size.symm.trans (List.mem_singleton.mp m ▸ h.is.2.1 :
          (c.acctOrEmpty vault).data.size = _)) (by decide)
    refine h.ready.step (mine := [mkt, p]) (by simp [different]) (fun k m => ?_)
      (fun k no => (after k).trans (outside k no)) (fun k m => ?_) ?_ ?_ ?_
    · rcases List.mem_cons.mp m with first | m
      · exact .inl (first ▸ is)
      · exact .inr (List.mem_singleton.mp m ▸ h.is)
    · rcases List.mem_cons.mp m with first | m
      · subst first
        exact ((marketIff k).mpr is).2.1.trans is.2.1.symm
      · have eq : k = p := List.mem_singleton.mp m
        subst eq
        exact ((portfolioIff k).mpr h.is).2.1.trans h.is.2.1.symm
    · exact Proofs.Withdraw.sane_records sane fun k _ => after k
    · exact Proofs.Exact.of_records counts marketData portfolioData fun k _ => by rw [after k]
    · exact booked_of after (booked' dex vault notVault)
  have gone : ∀ k, k ≠ mkt → k ≠ p → d.after.acctOrEmpty k = c.acctOrEmpty k := fun k a b =>
    (after k).trans (outside k (by simp [a, b]))
  have move : Move c d.after pid dex p := by
    refine ⟨slot_after d ok, fun k x => ⟨(marketIff k).mpr x, ?_⟩, fun k => (marketIff k).mp, portfolioIff,
      fun q ne x => ?_, ?_⟩
    · by_cases first : k = mkt
      · have eq : marketAt d.after k = r.m' := by
          unfold Audit.ClearPosition.Clear.m' marketAt
          rw [after k, made, first]
          rfl
        have shape := others.1
        change r.m' = _ at shape
        have before : r.m = marketAt c k := by
          rw [first]
          rfl
        rw [eq, ← before]
        exact ⟨(congrArg (·.markPrice) shape :), (congrArg (·.lastOracleSlot) shape :),
          (congrArg (·.maxStaleness) shape :), (congrArg (·.marketId) shape :),
          .inl (congrArg (·.status) shape :)⟩
      · have eq : marketAt d.after k = marketAt c k := by
          unfold marketAt
          rw [gone k first fun e => absurd (x.2.1.symm.trans (e ▸ h.is.2.1)) (by decide)]
        rw [eq]
        exact Calm.refl _
    · exact gone q (fun e => absurd (x.2.1.symm.trans (e ▸ is.2.1)) (by decide)) ne
    · refine gone _ (fun e => ?_) (fun e => ?_)
      · exact absurd (h.there.2.1.symm.trans (e ▸ is.2.1)) (by decide)
      · exact absurd (h.there.2.1.symm.trans (e ▸ h.is.2.1)) (by decide)
  refine ⟨d.after, fun m c'' next => ?_, ready, move, fun x member inMkt => ?_⟩
  · exact of_call (routes (by simp [rows] : (IxOp.clearDeadLeg, Impl.ClearPosition.clearEntry) ∈ rows)) d
      rfl ok next
  have positionsSame : positions d.after p = positions r.after r.pfl.key := by
    change _ = positions r.after p
    unfold positions
    rw [after p, made]
  rw [positionsSame] at member
  rcases (money.2.2 x).mp member with ⟨old, apart⟩ | ⟨flat, -⟩
  · exfalso
    have first : l' ∈ positions c p := only.2.2.1
    have its : l'.market = mkt := only.2.2.2.1
    have number : x.marketId = l'.marketId := by
      rw [(h.leg old).2, (h.leg first).2, inMkt, its]
    exact apart number
  · rw [flat]
    exact ⟨rfl, rfl⟩

/-! ### One holder, then all of them -/

/-- Every market of a DEX has a number that is not 0. -/
def Numbers (c : Chain) (pid dex : Pubkey) : Prop := ∀ k, MarketOf c pid dex k → (marketAt c k).marketId ≠ 0

theorem Holder.move {c c' : Chain} {pid dex vault p q : Pubkey} (h : Holder c pid dex vault p)
    (ready : Ready c' pid dex vault) (move : Move c c' pid dex p) (is : PortfolioOf c pid dex q) :
    Holder c' pid dex vault q := by
  refine ⟨ready, (move.portfolio q).mpr is, ?_, move.dexSame ▸ h.lives, fun k x => ?_⟩
  · unfold DexOf
    rw [move.dexSame]
    exact h.there
  · have old := move.back k x
    rw [(move.market k old).2.2.2.2.1]
    exact h.numbered k old

/-- What a call for another portfolio leaves to `q`: its positions, and markets that can still be settled. -/
theorem Move.keeps {c c' : Chain} {pid dex vault p q : Pubkey} (h : Holder c pid dex vault q)
    (move : Move c c' pid dex p) (ne : q ≠ p) : positions c' q = positions c q ∧ (Settles c q → Settles c' q) := by
  have same : positions c' q = positions c q := by
    unfold positions
    rw [move.others q ne h.is]
  refine ⟨same, fun can l inside => ?_⟩
  rw [same] at inside
  obtain ⟨-, price, time, stale, -, status⟩ := move.market l.market (h.leg inside).1
  rcases status with kept | down
  · rcases can l inside with w | resolved | ⟨active, young⟩
    · exact .inl (kept.trans w)
    · exact .inr (.inl (kept.trans resolved))
    · refine .inr (.inr ⟨kept.trans active, ?_⟩)
      unfold Young at young ⊢
      rw [price, time, stale, move.slot]
      exact young
  · exact .inl down

/-- **Every holder's position in a market that winds down can be closed by anybody**, two calls each at most. -/
theorem release (keeps : KeepsCounts) {pid dex vault mkt : Pubkey} : ∀ (todo : List Pubkey) {c : Chain},
    todo.Nodup → Ready c pid dex vault → DexOf c pid dex → (c.acctOrEmpty dex).lamports ≠ 0 → Numbers c pid dex →
    MarketOf c pid dex mkt → (marketAt c mkt).status = STATUS_WINDDOWN →
    (∀ p ∈ todo, PortfolioOf c pid dex p ∧ Settles c p) →
    ∃ n c', n ≤ 2 * todo.length ∧ (∀ m c'', Unsigned pid c' m c'' → Unsigned pid c (n + m) c'') ∧
      Ready c' pid dex vault ∧ MarketOf c' pid dex mkt ∧ (marketAt c' mkt).status = STATUS_WINDDOWN ∧
      (∀ k, PortfolioOf c' pid dex k ↔ PortfolioOf c pid dex k) ∧ (∀ p ∈ todo, Freed c' mkt p) ∧
      (∀ q, q ∉ todo → PortfolioOf c pid dex q → c'.acctOrEmpty q = c.acctOrEmpty q) := by
  intro todo
  induction todo with
  | nil =>
    intro c _ ready _ _ _ is winding _
    exact ⟨0, c, Nat.le_refl _, fun m c'' rest => (Nat.zero_add m).symm ▸ rest, ready, is, winding,
      fun _ => Iff.rfl, fun p x => absurd x List.not_mem_nil, fun _ _ _ => rfl⟩
  | cons p rest ih =>
    intro c once ready there lives numbers is winding each
    obtain ⟨isP, can⟩ := each p (List.mem_cons_self ..)
    have h : Holder c pid dex vault p := ⟨ready, isP, there, lives, numbers⟩
    -- the two calls for `p`
    have two : ∃ n c1, n ≤ 2 ∧ (∀ m c'', Unsigned pid c1 m c'' → Unsigned pid c (n + m) c'') ∧
        Ready c1 pid dex vault ∧ Move c c1 pid dex p ∧ Freed c1 mkt p := by
      obtain ⟨c1, path, ready1, move1, legs⟩ := settle keeps h can
      obtain ⟨is1, calm⟩ := move1.market mkt is
      have winding1 : (marketAt c1 mkt).status = STATUS_WINDDOWN := by
        rcases calm.2.2.2.2 with kept | down
        · exact kept.trans winding
        · exact down
      have h1 := h.move ready1 move1 isP
      by_cases still : ∃ l ∈ positions c1 p, l.market = mkt ∧ l.side ≠ SIDE_FLAT
      · obtain ⟨l, inside, here, open_⟩ := still
        obtain ⟨c2, path2, ready2, move2, freed⟩ := clear h1 is1 winding1 legs inside here open_
        refine ⟨2, c2, Nat.le_refl _, fun m c'' next => ?_, ready2, move1.trans move2, freed⟩
        exact (Nat.add_comm m 2) ▸ path (m + 1) c'' (path2 m c'' next)
      · refine ⟨1, c1, by omega, fun m c'' next => (Nat.add_comm m 1) ▸ path m c'' next, ready1, move1,
          fun l inside here => ?_⟩
        have flat : l.side = SIDE_FLAT := Decidable.byContradiction fun open_ =>
          still ⟨l, inside, here, open_⟩
        exact ⟨flat, (legs l inside).1 flat⟩
    obtain ⟨n, c1, small, path, ready1, move1, freed⟩ := two
    obtain ⟨is1, calm⟩ := move1.market mkt is
    have winding1 : (marketAt c1 mkt).status = STATUS_WINDDOWN := by
      rcases calm.2.2.2.2 with kept | down
      · exact kept.trans winding
      · exact down
    have h1 := h.move ready1 move1 isP
    have apart := List.nodup_cons.mp once
    have others : ∀ q ∈ rest, PortfolioOf c1 pid dex q ∧ Settles c1 q := fun q member => by
      obtain ⟨isQ, canQ⟩ := each q (List.mem_cons_of_mem _ member)
      have hq : Holder c pid dex vault q := ⟨ready, isQ, there, lives, numbers⟩
      exact ⟨(move1.portfolio q).mpr isQ, (move1.keeps hq fun e => apart.1 (e ▸ member)).2 canQ⟩
    obtain ⟨n', c', small', path', ready', is', winding', portfolios, done, untouched⟩ :=
      ih apart.2 ready1 h1.there h1.lives h1.numbered is1 winding1 others
    refine ⟨n + n', c', ?_, fun m c'' next => ?_, ready', is', winding',
      fun k => (portfolios k).trans (move1.portfolio k), fun q member => ?_, fun q no isQ => ?_⟩
    · simp only [List.length_cons]
      omega
    · rw [Nat.add_assoc]
      exact path _ _ (path' m c'' next)
    · rcases List.mem_cons.mp member with first | member
      · subst first
        have eq : c'.acctOrEmpty q = c1.acctOrEmpty q := untouched q apart.1 ((move1.portfolio q).mpr isP)
        unfold Freed positions
        rw [eq]
        exact freed
      · exact done q member
    · have ne : q ≠ p := fun e => no (e ▸ List.mem_cons_self ..)
      exact (untouched q (fun m => no (List.mem_cons_of_mem _ m)) ((move1.portfolio q).mpr isQ)).trans
        (move1.others q ne isQ)

/-- **Nobody's money gets stuck**, once the refresh and mode 0 are shown to keep the counts exact. -/
theorem nobodyStuck_of (keeps : KeepsCounts) : NobodyStuck := by
  intro c pid dex mkt vault holders sane exact_ backed _ token few there lives numbers sizes is state once each covered
    others
  have ready : Ready c pid dex vault := ⟨sane, exact_, backed, token, few, sizes⟩
  have canC : ∀ p ∈ holders, (marketAt c mkt).status = STATUS_WINDDOWN → Settles c p :=
    fun p member winding l inside => by
    by_cases here : l.market = mkt
    · exact .inl (here ▸ winding)
    · exact others p member l inside here
  -- wind the market down, unless it winds down already
  have down : ∃ n c1, n ≤ 1 ∧ (∀ m c'', Unsigned pid c1 m c'' → Unsigned pid c (n + m) c'') ∧
      Ready c1 pid dex vault ∧ MarketOf c1 pid dex mkt ∧ (marketAt c1 mkt).status = STATUS_WINDDOWN ∧
      DexOf c1 pid dex ∧ (c1.acctOrEmpty dex).lamports ≠ 0 ∧ Numbers c1 pid dex ∧
      (∀ k, PortfolioOf c1 pid dex k ↔ PortfolioOf c pid dex k) ∧
      (∀ p, PortfolioOf c pid dex p → positions c1 p = positions c p) ∧ (∀ p ∈ holders, Settles c1 p) := by
    rcases state with winding | ⟨active, stale⟩
    · exact ⟨0, c, by omega, fun m c'' next => (Nat.zero_add m).symm ▸ next, ready, is, winding, there, lives,
        numbers, fun _ => Iff.rfl, fun _ _ => rfl, fun p member => canC p member winding⟩
    obtain ⟨d, atC, atPid, nobody, ok, ready1, slot, is1, after, rest⟩ := windDown ready is active stale
    have dexSame : d.after.acctOrEmpty dex = c.acctOrEmpty dex :=
      rest dex fun e => absurd (there.2.1.symm.trans (e ▸ is.2.1)) (by decide)
    have portfolioSame : ∀ k, PortfolioOf d.after pid dex k ∨ PortfolioOf c pid dex k →
        d.after.acctOrEmpty k = c.acctOrEmpty k := fun k x => rest k fun e => by
      subst e
      rcases x with x | x
      · exact absurd (x.2.1.symm.trans is1.2.1) (by decide)
      · exact absurd (x.2.1.symm.trans is.2.1) (by decide)
    have portfolios : ∀ k, PortfolioOf d.after pid dex k ↔ PortfolioOf c pid dex k := fun k => by
      refine ⟨fun x => ?_, fun x => ?_⟩
      · have eq := portfolioSame k (.inl x)
        unfold PortfolioOf portfolioAt at x ⊢
        rwa [eq] at x
      · have eq := portfolioSame k (.inr x)
        unfold PortfolioOf portfolioAt at x ⊢
        rwa [eq]
    have positionsSame : ∀ p, PortfolioOf c pid dex p → positions d.after p = positions c p := fun p x => by
      unfold positions
      rw [portfolioSame p (.inr x)]
    have numbers1 : Numbers d.after pid dex := fun k x => by
      by_cases eq : k = mkt
      · subst eq
        rw [after]
        exact numbers k is
      · have same := rest k eq
        have old : MarketOf c pid dex k := by
          unfold MarketOf marketAt at x ⊢
          rwa [same] at x
        unfold marketAt
        rw [same]
        exact numbers k old
    refine ⟨1, d.after, Nat.le_refl _, fun m c'' next => ?_, ready1, is1, by rw [after], ?_, dexSame ▸ lives, numbers1,
      portfolios, positionsSame, fun p member l inside => ?_⟩
    · have step := of_call (routes (by simp [rows] : (IxOp.startWindDown, Impl.StartWindDown.windDownEntry) ∈ rows)) d
        nobody ok (atPid ▸ next)
      rw [atC, atPid] at step
      exact (Nat.add_comm m 1) ▸ step
    · unfold DexOf
      rw [dexSame]
      exact there
    rw [positionsSame p (each p member)] at inside
    by_cases here : l.market = mkt
    · exact .inl (by rw [here, after])
    have marketSame : marketAt d.after l.market = marketAt c l.market := by
      unfold marketAt
      rw [rest _ here]
    rw [marketSame]
    rcases others p member l inside here with w | resolved | ⟨act, young⟩
    · exact .inl w
    · exact .inr (.inl resolved)
    · refine .inr (.inr ⟨act, ?_⟩)
      unfold Young at young ⊢
      rw [slot]
      exact young
  obtain ⟨n0, c1, small0, path0, ready1, is1, winding1, there1, lives1, numbers1, portfolios1, positions1, can1⟩ := down
  -- close every holder's position
  obtain ⟨n1, c2, small1, path1, ready2, is2, winding2, portfolios2, freed, untouched⟩ :=
    release keeps holders once ready1 there1 lives1 numbers1 is1 winding1
      fun p member => ⟨(portfolios1 p).mpr (each p member), can1 p member⟩
  have flat : ∀ p, PortfolioOf c2 pid dex p → ∀ l ∈ positions c2 p, l.market = mkt →
      l.side = SIDE_FLAT ∧ l.lockedMm = 0 := fun p x l inside here => by
    by_cases member : p ∈ holders
    · exact freed p member l inside here
    have x1 : PortfolioOf c1 pid dex p := (portfolios2 p).mp x
    have x0 : PortfolioOf c pid dex p := (portfolios1 p).mp x1
    have same : positions c2 p = positions c p := by
      rw [← positions1 p x0]
      unfold positions
      rw [untouched p member x1]
    exact absurd (covered p x0 ⟨l, same ▸ inside, here⟩) member
  have holdersCover : ∀ p, PortfolioOf c2 pid dex p → (∃ l ∈ positions c2 p, l.market = mkt) → p ∈ holders :=
    fun p x ⟨l, inside, here⟩ => by
      by_cases member : p ∈ holders
      · exact member
      have x1 : PortfolioOf c1 pid dex p := (portfolios2 p).mp x
      have x0 : PortfolioOf c pid dex p := (portfolios1 p).mp x1
      have same : positions c2 p = positions c p := by
        rw [← positions1 p x0]
        unfold positions
        rw [untouched p member x1]
      exact covered p x0 ⟨l, same ▸ inside, here⟩
  -- resolve, then every gain is claimed
  obtain ⟨d, atC, atPid, nobody, ok, ready3, is3, resolved, rest⟩ :=
    resolve ready2 is2 winding2 holders holdersCover fun p x l inside here => (flat p x l inside here).1
  have portfolioSame : ∀ k, PortfolioOf d.after pid dex k → d.after.acctOrEmpty k = c2.acctOrEmpty k := fun k x =>
    rest k fun e => by
      subst e
      exact absurd (x.2.1.symm.trans is3.2.1) (by decide)
  have flat3 : ∀ p, PortfolioOf d.after pid dex p → (PortfolioOf c2 pid dex p ∧ positions d.after p = positions c2 p) :=
    fun p x => by
      have same := portfolioSame p x
      refine ⟨?_, by unfold positions; rw [same]⟩
      unfold PortfolioOf portfolioAt at x ⊢
      rwa [same] at x
  obtain ⟨n2, c4, small2, path2, is4, resolved4, gone⟩ :=
    claims holders ready3 is3 resolved
      (fun p x h => by
        obtain ⟨old, same⟩ := flat3 p x
        exact holdersCover p old (same ▸ h))
      (fun p x l inside here => by
        obtain ⟨old, same⟩ := flat3 p x
        exact flat p old l (same ▸ inside) here)
  have step := of_call (routes (by simp [rows] : (IxOp.resolveMarket, Impl.Resolve.resolveEntry) ∈ rows)) d
    nobody ok (atPid ▸ path2)
  rw [atC, atPid] at step
  refine ⟨n0 + (n1 + (n2 + 1)), c4, by omega, path0 _ _ (path1 _ _ step), is4, resolved4, gone⟩

theorem keepsCounts : KeepsCounts := fun r which h was => Proofs.Exact.portfolio_keeps r which h was

/-- **Nobody's money gets stuck.** -/
theorem nobodyStuck : NobodyStuck := nobodyStuck_of keepsCounts

/-- The same in every history, once every operation is shown to be a step of a history (`OpsStep`), and every market of
    a history has one of the three statuses. -/
theorem nobodyStuckEver (ops : Proofs.Never.OpsStep)
    (statuses : ∀ (dep : Deployment) (c : Chain), Reached Percolator.Core.program dep c →
      ∀ dex k, MarketOf c dep.progId dex k → (marketAt c k).status ≤ STATUS_RESOLVED) : NobodyStuckEver := by
  intro dep c dex mkt holders reached there vault only few sizes is state once each covered others
  obtain ⟨sane, usable⟩ := Proofs.HistoryMoneyAll.staysSane ops dep c dex reached there
  obtain ⟨ready, backed⟩ := usable only
  have numbered := (Proofs.Never.reached_sane ops reached).1
  exact nobodyStuck c dep.progId dex mkt vault holders sane (Proofs.Exact.reached_exact_of ops reached dex) backed rfl
    ready.1.2.1 few there (numbered.dexes dex there).1 (fun k x => (numbered.markets dex k x).2.2) sizes is state once
    each covered fun p held l inside elsewhere => by
      have was : MarketOf c dep.progId dex l.market := ((sane.2.1 p (each p held)).2.2.2 l inside).1
      have three : ∀ x : UInt8, x ≤ STATUS_RESOLVED →
          x = STATUS_WINDDOWN ∨ x = STATUS_RESOLVED ∨ x = STATUS_ACTIVE := fun x small => by
        have low : x.toNat < 3 := Nat.lt_succ_of_le (UInt8.le_iff_toNat_le.mp small)
        rcases (show x.toNat = 0 ∨ x.toNat = 1 ∨ x.toNat = 2 by omega) with h | h | h
        · exact .inr (.inr (UInt8.toNat_inj.mp h))
        · exact .inl (UInt8.toNat_inj.mp h)
        · exact .inr (.inl (UInt8.toNat_inj.mp h))
      rcases three _ (statuses dep c reached dex _ was) with w | r | a
      · exact .inl w
      · exact .inr (.inl r)
      · exact .inr (.inr ⟨a, others p held l inside elsewhere a⟩)

end Percolator.Core.Proofs.Exit
