import LeanSVM.Verify.OfferCallWorks
import Percolator.Core.Proofs.TradeTable
import Percolator.Core.Audit.Positions
import LeanSVM.Verify.OfferCallModel
import LeanSVM.Verify.PromiseHandler

/-!
# The checks of an `OfferCall` pass, and the call succeeds

For Op 11, Op 15 and Op 23: the accounts that pass (`spec_ok`, `admit_ok`), the records that are found (`find_ok`), and
that all of them are in passed markets (`covered_ok`). `call_ok` goes from the model to the call, for a program that
asks no one.
-/
set_option autoImplicit false

namespace Percolator.Core.Proofs.CheckedCall

open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.VerifiedHandler
open LeanSVM.Verify.OfferCall (OfferCall Join.covered_ok Join.recorded Join.isFound Join.usedIn)
open LeanSVM.Verify.OfferCall.OfferCall (inUse)
open Percolator Percolator.Core Percolator.Core.Audit
open Percolator.Core.Impl.TradeRecords (holdings portfolioSpec dexSpec marketSpec)
open Percolator.Core.Proofs.TradeTable (find_some find_none inUse_iff key_eq)

/-! ### The accounts -/

section Accounts
variable {ι : Type} {x : Query.Inputs ι} {i : ι}

/-- An account of the program with this size and this mark passes. -/
theorem spec_ok {writable : Bool} {size : UInt64} {tag : UInt32} (owner : (x.acct i).owner = x.pid)
    (sized : (x.acct i).data.size = size.toNat) (marked : byteArrayReadU32 (x.acct i).data 0 = tag)
    (there : (x.acct i).lamports ≠ 0) (written : writable = true → x.writable i = true) :
    AccountSpec.Sat x i
      { writable, owner := .program, minSize := size, exactSize := some size, tag := some (0, tag) } where
  writable := written
  signer no := nomatch no
  owner := owner
  minSize _ := by
    rw [sized, UInt64.ofNat_toNat]
    exact UInt64.le_refl _
  magic _ _ no := nomatch no
  tag _ _ is := by
    cases is
    exact marked
  lamports _ := there
  exactSize _ is := by
    cases is
    rw [sized, UInt64.ofNat_toNat]

theorem portfolio_ok {c : Chain} {dex k : Pubkey} (is : PortfolioOf c x.pid dex k) (acct : x.acct i = c.acctOrEmpty k)
    (there : (c.acctOrEmpty k).lamports ≠ 0) (written : x.writable i = true) :
    AccountSpec.Sat x i portfolioSpec :=
  spec_ok (acct ▸ is.1) (acct ▸ is.2.1) (acct ▸ is.2.2.1) (acct ▸ there) fun _ => written

theorem dex_ok {c : Chain} {k : Pubkey} (is : DexOf c x.pid k) (acct : x.acct i = c.acctOrEmpty k)
    (there : (c.acctOrEmpty k).lamports ≠ 0) : AccountSpec.Sat x i dexSpec :=
  spec_ok (acct ▸ is.1) (acct ▸ is.2.1) (acct ▸ is.2.2) (acct ▸ there) nofun

end Accounts

variable {n : Nat} {len : UInt64} {la lr lm ll : Nat} {α M P L A γ σ o ρ τ φ π μ κ : Type}
  {h : OfferCall n len la lr lm ll α M P L A γ σ o ρ τ φ π μ κ}

/-- A passed market passes. -/
theorem admit_ok {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {pid : Pubkey}
    {idx : Fin n → Fin ms.length} {d : Fin n} {e : TrailEntry}
    (market : h.reads.market = marketSpec) (refs : h.reads.backRefs = [(Rec.Market.dexOff, d)])
    (acct : e.acct = c.acctOrEmpty e.key) (once : e.dup = false) (written : e.writable = true)
    (is : MarketOf c pid ((trailingInputs c ms sg ix pid idx n).key d) e.key)
    (there : (c.acctOrEmpty e.key).lamports ≠ 0) : h.admit (trailingInputs c ms sg ix pid idx n) e = .ok () := by
  obtain ⟨owner, size, tag, dex⟩ := is
  change byteArrayReadPubkey (c.acctOrEmpty e.key).data Rec.Market.dexOff.toNat = _ at dex
  rw [← acct] at owner size tag dex there
  have sat : (marketSpec (ι := Option (Fin n))).Sat ((trailingInputs c ms sg ix pid idx n).extend e) none :=
    spec_ok (x := (trailingInputs c ms sg ix pid idx n).extend e) (i := none) owner size tag there fun _ => written
  have back : byteArrayReadPubkey e.acct.data Rec.Market.dexOff.toNat = (trailingInputs c ms sg ix pid idx n).key d :=
    dex
  unfold OfferCall.admit
  rw [once, market, refs, (AccountSpec.check_eval_ok_iff (l := len.toNat) none marketSpec _).mpr sat]
  simp only [Bool.false_eq_true, ↓reduceIte, back, bne_self_eq_false, List.forIn_cons, List.forIn_nil]
  rfl

/-! ### The records -/

/-- The used records `d` of a portfolio are in the markets `l`. -/
structure Listed (h : OfferCall n len la lr lm ll α M P L A γ σ o ρ τ φ π μ κ) (d : ByteArray)
    (l : List TrailEntry) : Prop where
  ids : (l.map h.idOf).Nodup
  one : ∀ i < 8, ∀ j < 8, (positionIn d i).active ≠ 0 → (positionIn d j).active ≠ 0 →
    (positionIn d i).marketId = (positionIn d j).marketId → i = j
  there : ∀ j < 8, (positionIn d j).active ≠ 0 →
    ∃ e ∈ l, (positionIn d j).marketId = h.idOf e ∧ (positionIn d j).market = e.key

section Records
variable {d : ByteArray} {l : List TrailEntry} (listed : Listed h d l) {a : Fin n}
include listed

/-- The record with the number of a passed market names that market. -/
theorem Listed.key {e : TrailEntry} (mem : e ∈ l) {j : Nat} (lt : j < 8) (used : (positionIn d j).active ≠ 0)
    (id : (positionIn d j).marketId = h.idOf e) : (positionIn d j).market = e.key := by
  obtain ⟨f, at_, same, key⟩ := listed.there j lt used
  rcases List.mem_iff_getElem.mp at_ with ⟨i, hi, rfl⟩
  rcases List.mem_iff_getElem.mp mem with ⟨k, hk, rfl⟩
  have : i = k := (listed.ids.getElem_inj (hi := by simpa using hi) (hj := by simpa using hk)).mp (by
    rw [List.getElem_map, List.getElem_map]
    exact same.symm.trans id)
  subst this
  exact key

theorem Listed.find_ok {e : TrailEntry} (mem : e ∈ l) : ∃ r, h.find (holdings a) d (h.idOf e) e.key = .ok r := by
  unfold OfferCall.find
  split
  · exact ⟨_, rfl⟩
  · next i first =>
    have is := List.find?_some first
    rw [Bool.and_eq_true, inUse_iff, beq_iff_eq, TradeTable.id_eq] at is
    have key := listed.key mem (List.mem_range.mp (List.mem_of_find?_eq_some first)) is.1 is.2
    rw [ite_eq_left (by rw [key_eq, key, beq_self_eq_true])]
    exact ⟨_, rfl⟩

/-- The record of a passed market is found. -/
theorem Listed.finds {e : TrailEntry} (mem : e ∈ l) {j : Nat} (lt : j < 8) (used : (positionIn d j).active ≠ 0)
    (id : (positionIn d j).marketId = h.idOf e) :
    h.find (holdings a) d (h.idOf e) e.key = .ok (some j) := by
  obtain ⟨r, found⟩ := listed.find_ok (a := a) mem
  cases r with
  | none => exact absurd id (find_none found j lt used)
  | some i =>
    have f := find_some found
    rw [found, listed.one i f.1 j lt f.2.1 used (f.2.2.1.trans id.symm)]

omit listed in
/-- Every record is in a passed market: the check of the program. -/
theorem covered_ok {x : Query.Inputs (Fin n)} (listed : Listed h (x.acct a).data x.rest) :
    h.covered x (holdings a) = .ok () := by
  refine (Join.covered_ok h fun e mem => listed.find_ok mem).mpr ?_
  let found : TrailEntry → Option Nat := fun e =>
    match h.find (holdings a) (x.acct a).data (h.idOf e) e.key with
    | .ok r => r
    | .error _ => none
  have finds {e : TrailEntry} {i : Nat} (is : found e = some i) :
      h.find (holdings a) (x.acct a).data (h.idOf e) e.key = .ok (some i) := by
    simp only [found] at is
    split at is
    · next r eq => rw [eq, is]
    · cases is
  have left : (x.rest.filterMap found).length = x.rest.countP (Join.recorded h x (holdings a)) := by
    rw [List.length_filterMap_eq_countP]
    refine List.countP_congr fun e _ => ?_
    change (found e).isSome = true ↔ Join.isFound (h.find (holdings a) (x.acct a).data (h.idOf e) e.key) = true
    simp only [found]
    rcases h.find (holdings a) (x.acct a).data (h.idOf e) e.key with _ | _ | _
    all_goals exact Iff.rfl
  have right : ((List.range 8).filter (inUse (holdings a) (x.acct a).data)).length = Join.usedIn x (holdings a) :=
    List.countP_eq_length_filter.symm
  rw [← left, ← right]
  refine List.Perm.length_eq ((List.perm_ext_iff_of_nodup ?_ (List.nodup_range.filter _)).mpr fun j => ?_)
  · refine List.pairwise_filterMap.mpr ((List.pairwise_map.mp listed.ids).imp fun ne i hi k hk same => ne ?_)
    subst same
    exact (find_some (finds hi)).2.2.1.symm.trans (find_some (finds hk)).2.2.1
  · rw [List.mem_filterMap, List.mem_filter, List.mem_range, inUse_iff]
    constructor
    · rintro ⟨e, -, is⟩
      have f := find_some (finds is)
      exact ⟨f.1, f.2.1⟩
    · rintro ⟨lt, used⟩
      obtain ⟨e, mem, id, -⟩ := listed.there j lt used
      refine ⟨e, mem, ?_⟩
      simp only [found, listed.finds mem lt used id]

/-- A place is found for the position in a passed market, if there is one already or a place is free. -/
theorem Listed.place_ok {e : TrailEntry} (mem : e ∈ l)
    (room : (∃ j < 8, (positionIn d j).active ≠ 0 ∧ (positionIn d j).marketId = h.idOf e) ∨
      ∃ j < 8, (positionIn d j).active = 0) : ∃ r, h.place (holdings a) d (h.idOf e) e.key = .ok r := by
  obtain ⟨r, found⟩ := listed.find_ok (a := a) mem
  unfold OfferCall.place
  rw [found]
  cases r with
  | some j => exact ⟨_, rfl⟩
  | none =>
    obtain ⟨j, lt, free⟩ := room.resolve_left fun ⟨j, lt, used, id⟩ => find_none found j lt used id
    change ∃ r, (match (List.range 8).find? fun j => !inUse (holdings a) d j with
      | none => _
      | some j => _) = Except.ok r
    split
    · next no =>
      have := List.find?_eq_none.mp no j (List.mem_range.mpr lt)
      rw [Bool.not_eq_true', Bool.not_eq_false, inUse_iff] at this
      exact absurd free this
    · exact ⟨_, rfl⟩
end Records

/-! ### The call -/

/-- **The call succeeds** if the checks and the calculation do. `runs`: the program runs this handler on this call. -/
theorem call_ok {entry run : Ptr → SolanaM Unit} {op : UInt8} {g : γ} (works : h.WorksDirect run g)
    (d : Attempt entry op n) (runs : entry ACC_MEM_LO d.start = run ACC_MEM_LO d.start)
    (unique : ((d.metas.take n).map TxAccMeta.key).Nodup) (long : len.toNat ≤ d.ix.size)
    {b : OfferCall.Asked α σ} {out : List (Pubkey × ByteArray)}
    (before : h.before (trailingInputs d.c d.metas d.sg d.ix d.pid (prefixIndex n d.enough) n) d.c.slot = .ok b)
    (after : h.after (trailingInputs d.c d.metas d.sg d.ix d.pid (prefixIndex n d.enough) n)
      (trailingInputs d.c d.metas d.sg d.ix d.pid (prefixIndex n d.enough) n) b g = .ok out) : d.ok := by
  classical
  -- a step does not name the state it starts from, so this entry point accepts no other one than `d.start`
  let only : Ptr → SolanaM Unit := fun p s => if s = d.start then run p s else .err 0 s
  obtain ⟨_, _, step, -⟩ := works d.c d.metas d.sg d.ix (Deployment.anyone d.pid only (fun _ => False) fun _ => False)
    d.cpi d.linked d.returns d.policy d.unlinked (ite_eq_left rfl) (fun _ _ => .inl ⟨trivial, id⟩) d.fits d.enough
    unique long b before ⟨out, after⟩
  cases step with
  | ours _ _ _ _ ok _ accepted =>
    change (if _ = d.start then _ else _) = _ at ok
    split at ok
    · next same => exact ⟨_, runs.trans (same ▸ ok), accepted⟩
    · cases ok

end Percolator.Core.Proofs.CheckedCall
