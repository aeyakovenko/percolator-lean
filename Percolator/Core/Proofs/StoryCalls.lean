import LeanSVM.Verify.ConstructiveChainAuto
import LeanSVM.Verify.CpiInvokeAuto
import Percolator.Core.Proofs.StoryWorld
import Percolator.Core.Proofs.InitDex
import Percolator.Core.Proofs.Cranks
import Percolator.Core.Proofs.Price

/-!
# One history of Core: calls that touch one market or one portfolio

Each theorem says: from any world in which this holds, this call leads to that world.
-/
set_option autoImplicit false

namespace Percolator.Core.Proofs.Story

open LeanSVM LeanSVM.Verify LeanSVM.Verify.ConstructiveChainAuto Percolator Percolator.Core Percolator.Core.Audit
open Percolator.Core.Audit.Positions

variable {w w' : World}

/-- No account is longer than a portfolio. -/
def Small (w : World) : Prop := ∀ a ∈ allAccounts w, a.data.size ≤ 968

theorem size_le (small : Small w) (k : Pubkey) : ((chain w).acctOrEmpty k).data.size ≤ 968 := by
  by_cases in_ : k ∈ keys
  · obtain ⟨a, member, rfl⟩ := exists_of (w := w) in_
    rw [holds member]
    exact small a member
  · rw [empty in_]
    exact Nat.zero_le _

theorem setup {metas : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} (small : Small w)
    (few : metas.length ≤ MAX_TX_ACCOUNTS) (short : ix.size ≤ PACKET_DATA_SIZE)
    (once : (metas.map TxAccMeta.key).Nodup) : LocalTxSetup (chain w) metas sg ix program :=
  ⟨fun m _ => Nat.le_trans (size_le small m.key) (by decide), few, short, once⟩

/-- A call in the world `w`. No program that it calls does anything unusual. -/
def call {op : UInt8} {n : Nat} (w : World) (metas : List TxAccMeta) (sg : List Pubkey) (ix : ByteArray)
    (enough : n ≤ metas.length) (opcode : 0 < ix.size ∧ byteArrayRead ix 0 = op)
    (set : LocalTxSetup (chain w) metas sg ix program) : Attempt Percolator.Core.program op n where
  c := chain w
  pid := program
  sg := sg
  ix := ix
  metas := metas
  cpi := defaultCpiHandler
  linked := []
  returns := fun _ _ => none
  enough := enough
  fits := set.bounds
  opcode := opcode
  policy := defaultCpiHandler_satisfies_cpiPolicyNested _
  unlinked := unlinked_nil

/-! ### Op 4: a price -/

def priceData (new : UInt64) : ByteArray := ⟨⟨IxOp.updateOracle :: u64ToLeBytes new⟩⟩

theorem word_in {ba : ByteArray} {off : Nat} {v : UInt64}
    (bytes : ∀ i < 8, (u64ToLeBytes v)[i]? = some (byteArrayRead ba (off + i))) : byteArrayReadU64 ba off = v :=
  InitDex.word_back (serializeTxWithCpi (WitnessAuto.mkChain 0 []) [] [] ByteArray.empty program defaultCpiHandler) ba
    off v bytes

theorem priceData_new (new : UInt64) : byteArrayReadU64 (priceData new) 1 = new :=
  word_in fun i small => match i, small with
    | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ => rfl

/-- From `w` this call, with these signers and this data, leads to `w'`. -/
def Leads (w : World) (metas : List TxAccMeta) (sg : List Pubkey) (ix : ByteArray) (w' : World) : Prop :=
  ∃ calls, EntryStep dep (chain w) (.ours metas sg ix calls) (chain w')

/-- A successful call that leaves exactly `changes` and touches nothing else leaves the next world. -/
theorem committed_changes {entry : Ptr → SolanaM Unit} {op : UInt8} {n : Nat} (d : Attempt entry op n)
    (from_ : d.c = chain w) (ok : d.ok) (changes : List ChainAcct) (only : d.OnlyChanges (changes.map (·.key)))
    (slot : w'.slot = w.slot) (known : ∀ m ∈ d.metas, m.isWritable = true → m.key ∈ keys)
    (kept : ∀ a ∈ allAccounts w', a ∈ allAccounts w ∨ a ∈ changes)
    (new : ∀ a ∈ changes, a ∈ allAccounts w' ∧ d.committed.acctOrEmpty a.key = a) : d.committed = chain w' :=
  committed_is d from_ ok slot known fun a member => by
    by_cases touched : a.key ∈ changes.map (·.key)
    · obtain ⟨b, changed, same⟩ := List.mem_map.mp touched
      obtain ⟨there, now⟩ := new b changed
      obtain rfl : a = b := Option.some.inj ((accts_of member).symm.trans (same ▸ accts_of there))
      exact now
    · rcases kept a member with old | changed
      · exact (only a.key touched).trans (from_ ▸ holds old)
      · exact absurd (List.mem_map_of_mem changed) touched

/-- The same as a step of Core. -/
theorem leads {op : UInt8} {n : Nat} {metas : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray}
    {enough : n ≤ metas.length} {opcode : 0 < ix.size ∧ byteArrayRead ix 0 = op}
    {set : LocalTxSetup (chain w) metas sg ix program} (changes : List ChainAcct)
    (ok : (call w metas sg ix enough opcode set).ok)
    (only : (call w metas sg ix enough opcode set).OnlyChanges (changes.map (·.key)))
    (slot : w'.slot = w.slot) (known : ∀ m ∈ metas, m.isWritable = true → m.key ∈ keys)
    (signers : ∀ k ∈ sg, ed25519IsOffCurve k = false)
    (kept : ∀ a ∈ allAccounts w', a ∈ allAccounts w ∨ a ∈ changes)
    (new : ∀ a ∈ changes, a ∈ allAccounts w' ∧
      (call w metas sg ix enough opcode set).committed.acctOrEmpty a.key = a) :
    Leads w metas sg ix w' :=
  ⟨_, step_of _ rfl rfl signers ok (committed_changes _ rfl ok changes only slot known kept new)⟩

/-- An account that the call leaves with some SOL is the same before the empty accounts are removed. -/
theorem committed_of_new {entry : Ptr → SolanaM Unit} {op : UInt8} {n : Nat} (d : Attempt entry op n)
    (ok : d.ok) (k : Pubkey)
    (rich : (d.after.acctOrEmpty k).lamports ≠ 0) : d.committed.acctOrEmpty k = d.after.acctOrEmpty k := by
  rw [d.after_eq ok] at rich ⊢
  cases get : d.committed.accts k with
  | none => simp only [removeEmptied, Chain.acctOrEmpty, get]
  | some a =>
    by_cases gone : a.lamports = 0 ∧ ¬ SameAcct (d.committed.acctOrEmpty k) (d.c.acctOrEmpty k)
    · refine absurd ?_ rich
      simp only [removeEmptied, Chain.acctOrEmpty, get] at gone ⊢
      rw [ite_eq_left gone]
    · simp only [removeEmptied, Chain.acctOrEmpty, get] at gone ⊢
      rw [ite_eq_right gone]

/-- An account whose data alone changes, from the body `o` to the body `b`. -/
theorem data_now {entry : Ptr → SolanaM Unit} {op : UInt8} {n : Nat} {d : Attempt entry op n} (ok : d.ok) {k : Pubkey}
    {o b : Body} (old : d.c.acctOrEmpty k = o.at_ k)
    (only : d.after.acctOrEmpty k = { d.c.acctOrEmpty k with data := (d.after.acctOrEmpty k).data })
    (like : b.owner = o.owner ∧ b.lamports = o.lamports ∧ b.lamports ≠ 0)
    (data : (d.after.acctOrEmpty k).data = b.data) : d.committed.acctOrEmpty k = b.at_ k := by
  rw [data, old] at only
  have is : d.after.acctOrEmpty k = b.at_ k := by
    rw [only]
    unfold Body.at_
    rw [like.1, like.2.1]
  refine (committed_of_new d ok k ?_).trans is
  rw [is]
  exact like.2.2

/-- The body `b` is a record of the program with this size and marker. -/
def IsBody (b : Body) (size : UInt64) (marker : UInt32) : Prop := b.data.size = size.toNat ∧
  byteArrayReadU32 b.data 0 = marker

theorem market_is {a : ChainAcct} {b : Body} (is : IsRecord a program Rec.Market.size Rec.Market.marker)
    (will : IsBody b Rec.Market.size Rec.Market.marker) (record : Rec.Market.readBytes a.data =
      Rec.Market.readBytes b.data) : a.data = b.data :=
  same_market is.2.2.1 will.1 (is.2.2.2.trans will.2.symm) record

theorem dex_is {a : ChainAcct} {b : Body} (is : IsRecord a program Rec.Dex.size Rec.Dex.marker)
    (will : IsBody b Rec.Dex.size Rec.Dex.marker) (record : Rec.Dex.readBytes a.data = Rec.Dex.readBytes b.data) :
    a.data = b.data :=
  same_dex is.2.2.1 will.1 (is.2.2.2.trans will.2.symm) record

theorem portfolio_is {a : ChainAcct} {b : Body}
    (is : IsRecord a program Rec.Portfolio.accountSize Rec.Portfolio.marker)
    (will : IsBody b Rec.Portfolio.accountSize Rec.Portfolio.marker)
    (record : Rec.Portfolio.readBytes a.data = Rec.Portfolio.readBytes b.data)
    (places : ∀ j < 8, positionIn a.data j = positionIn b.data j) : a.data = b.data :=
  same_portfolio is.2.2.1 will.1 (is.2.2.2.trans will.2.symm) record places

/-- Every account of the next world is one of this world, or a changed one. -/
macro "others" : tactic => `(tactic| (
  intro a member
  simp only [allAccounts, List.mem_cons, List.not_mem_nil, or_false] at member ⊢
  rcases member with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
    | h | h
  all_goals simp only [h, true_or, or_true]))

/-- A changed account stands in the list of the next world. -/
macro "stands" : tactic => `(tactic| simp only [allAccounts, List.mem_cons, true_or, or_true])

/-- The two markets. -/
inductive Which where
  | one | two

def Which.place : Which → Pubkey
  | .one => market
  | .two => second

def World.mkt (w : World) : Which → Body
  | .one => w.market
  | .two => w.second

/-- The world with another account of this market. -/
def World.setMkt (w : World) (x : Which) (b : Body) : World :=
  match x with
  | .one => { w with market := b }
  | .two => { w with second := b }

theorem mkt_in (x : Which) : (w.mkt x).at_ x.place ∈ allAccounts w := by
  cases x
  all_goals
    unfold World.mkt Which.place
    stands

theorem market_in : w.market.at_ market ∈ allAccounts w := mkt_in .one
theorem dex_in : w.dex.at_ dex ∈ allAccounts w := by stands
theorem setMkt_in (x : Which) (b : Body) : b.at_ x.place ∈ allAccounts (w.setMkt x b) := by
  cases x
  all_goals
    unfold World.setMkt Which.place
    stands

theorem setMkt_slot (x : Which) (b : Body) : (w.setMkt x b).slot = w.slot := by
  cases x
  all_goals rfl

theorem setMkt_others (x : Which) (b : Body) :
    ∀ a ∈ allAccounts (w.setMkt x b), a ∈ allAccounts w ∨ a ∈ [b.at_ x.place] := by
  cases x
  all_goals
    unfold World.setMkt Which.place
    others

theorem payer_in : w.payer.at_ payer ∈ allAccounts w := by stands
theorem mint_in : mintBody.at_ mint ∈ allAccounts w := by stands

def priceMetas (x : Which) : List TxAccMeta := [⟨x.place, true⟩, ⟨priceKey, false⟩]

open Percolator.Core.Audit.Cranks in
/-- The price key gives the price `new`, without funding. -/
def priceCall (small : Small w) (x : Which) (new : UInt64) : Price :=
  call w (priceMetas x) [priceKey] (priceData new) (Nat.le_refl 2) ⟨show 0 < 9 by decide, rfl⟩
    (setup small (show 2 ≤ MAX_TX_ACCOUNTS by decide) (show 9 ≤ _ by decide) (by
      cases x
      all_goals decide +kernel))

open Percolator.Core.Audit.Cranks in
theorem price_step (small : Small w) (x : Which) (b : Body) (will : IsBody b Rec.Market.size Rec.Market.marker)
    (like : b.owner = (w.mkt x).owner ∧ b.lamports = (w.mkt x).lamports ∧ b.lamports ≠ 0) (new : UInt64)
    (lim : Audit.Positions.Limits (priceCall small x new).mkt.before)
    (allowed : (priceCall small x new).Allowed)
    (result : let d := priceCall small x new
      { Audit.Positions.rolled d.mkt.before (Audit.Positions.hourOf d.c) with
        markPrice := d.new, lastOracleSlot := d.c.slot
        fundingOwed := UInt64.ofNat (PREM_ZERO.toNat + d.left).toNat
        premiumStood := PREM_ZERO
        kLong := UInt64.ofNat d.kLong.toNat, kShort := UInt64.ofNat d.kShort.toNat
        remLong := UInt64.ofNat d.remLong.toNat, remShort := UInt64.ofNat d.remShort.toNat } =
      Rec.Market.readBytes b.data) :
    Leads w (priceMetas x) [priceKey] (priceData new) (w.setMkt x b) := by
  have ok := (price_works _ lim).mpr allowed
  obtain ⟨record, data, isM, others_⟩ := price_effect _ lim ok
  refine leads [b.at_ x.place] ok others_ (setMkt_slot x b) ?_ (by decide +kernel) (setMkt_others x b)
    fun a member => ?_
  · cases x
    all_goals decide +kernel
  obtain rfl := List.mem_singleton.mp member
  exact ⟨setMkt_in x b, data_now (o := w.mkt x) ok (holds (mkt_in x)) data.2.1 like
    (market_is isM will (record.trans result))⟩

/-! ### Op 5: an empty portfolio -/

/-- The three portfolios. -/
inductive Who where
  | one | two | three

def Who.place : Who → Pubkey
  | .one => ann
  | .two => bob
  | .three => cleo

def Who.key : Who → Pubkey
  | .one => annKey
  | .two => bobKey
  | .three => cleoKey

def World.of (w : World) : Who → Body
  | .one => w.ann
  | .two => w.bob
  | .three => w.cleo

/-- The world with another portfolio of `who`. -/
def World.set (w : World) (who : Who) (b : Body) : World :=
  match who with
  | .one => { w with ann := b }
  | .two => { w with bob := b }
  | .three => { w with cleo := b }

theorem of_in (who : Who) : (w.of who).at_ who.place ∈ allAccounts w := by
  cases who
  all_goals
    unfold World.of Who.place
    stands

theorem set_in (who : Who) (b : Body) : b.at_ who.place ∈ allAccounts (w.set who b) := by
  cases who
  all_goals
    unfold World.set Who.place
    stands

theorem set_others (who : Who) (b : Body) :
    ∀ a ∈ allAccounts (w.set who b), a ∈ allAccounts w ∨ a ∈ [b.at_ who.place] := by
  cases who
  all_goals
    unfold World.set Who.place
    others

open Percolator.Core.Audit.Cranks in
def newCall (small : Small w) (who : Who) : NewPfl :=
  call w [⟨dex, false⟩, ⟨who.place, true⟩, ⟨who.key, false⟩] [who.place, who.key] ⟨⟨[5]⟩⟩ (Nat.le_refl 3)
    ⟨by decide, rfl⟩ (setup small (show 3 ≤ MAX_TX_ACCOUNTS by decide) (by decide) (by
      cases who
      all_goals decide +kernel))

open Percolator.Core.Audit.Cranks in
theorem new_step (small : Small w) (who : Who) (b : Body)
    (will : IsBody b Rec.Portfolio.accountSize Rec.Portfolio.marker)
    (like : b.owner = (w.of who).owner ∧ b.lamports = (w.of who).lamports ∧ b.lamports ≠ 0)
    (allowed : (newCall small who).Allowed)
    (result : { Rec.Portfolio.readBytes ByteArray.empty with dex := dex, owner := who.key } =
      Rec.Portfolio.readBytes b.data)
    (empty : ∀ j < 8, positionIn b.data j = noPosition) :
    Leads w [⟨dex, false⟩, ⟨who.place, true⟩, ⟨who.key, false⟩] [who.place, who.key] ⟨⟨[5]⟩⟩ (w.set who b) := by
  have ok := (init_works _).mpr allowed
  obtain ⟨record, places, isP, data, others_⟩ := init_effect _ ok
  refine leads [b.at_ who.place] ok others_ ?_ ?_ ?_ (set_others who b) fun a member => ?_
  · cases who
    all_goals rfl
  · cases who
    all_goals decide +kernel
  · cases who
    all_goals decide +kernel
  obtain rfl := List.mem_singleton.mp member
  exact ⟨set_in who b, data_now (o := w.of who) ok (holds (of_in who)) data.2.1 like
    (portfolio_is isP will (record.trans result) fun j small => (places j small).trans (empty j small).symm)⟩

end Percolator.Core.Proofs.Story

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Core.Proofs.Story."
