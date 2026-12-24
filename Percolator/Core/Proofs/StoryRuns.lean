import Percolator.Core.Proofs.KernelPut
import Percolator.Core.Proofs.PortfolioRan
import Percolator.Core.Proofs.StoryCalls
import Percolator.Core.Proofs.TakeoverCallWorks
import Percolator.Core.Proofs.TradeRunsOk
import Percolator.Core.Proofs.TradeSignedDone

/-!
# One history of Core: a refresh, a trade and a takeover

What these three write is computed by the model of the handler, on the accounts of a world that is written down.
-/
set_option autoImplicit false

namespace Percolator.Core.Proofs.Story

open LeanSVM LeanSVM.Verify LeanSVM.Verify.ConstructiveChainAuto LeanSVM.Verify.VerifiedHandler LeanSVM.Verify.OfferCall
open LeanSVM.Verify.Query (trailingInputs)
open LeanSVM.Verify.OfferCall (OfferCall)
open LeanSVM.Verify.OfferCall.OfferCall (Replied)
open Percolator Percolator.Core Percolator.Core.Audit

variable {w w' : World}

/-- An account whose data changes: where it is, and what it holds before and after. -/
structure Move where
  (key : Pubkey) (old new : Body)

/-- The account is there, and only its data changes. -/
def Move.Fine (w : World) (m : Move) : Prop :=
  m.old.at_ m.key ∈ allAccounts w ∧ m.new.owner = m.old.owner ∧ m.new.lamports = m.old.lamports

/-- A successful call that writes the new data of these accounts. -/
theorem leads_moves {op : UInt8} {n : Nat} {metas : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray}
    {enough : n ≤ metas.length} {opcode : 0 < ix.size ∧ byteArrayRead ix 0 = op}
    {set : LocalTxSetup (chain w) metas sg ix program} (moves : List Move)
    (ok : (call w metas sg ix enough opcode set).ok)
    (only : (call w metas sg ix enough opcode set).OnlyChanges (moves.map (·.key)))
    (written : ∀ m ∈ moves, (call w metas sg ix enough opcode set).committed.accts m.key =
      some { m.old.at_ m.key with data := m.new.data })
    (fine : ∀ m ∈ moves, m.Fine w) (slot : w'.slot = w.slot)
    (known : ∀ m ∈ metas, m.isWritable = true → m.key ∈ keys) (signers : ∀ k ∈ sg, ed25519IsOffCurve k = false)
    (kept : ∀ a ∈ allAccounts w', a ∈ allAccounts w ∨ a ∈ moves.map fun m => m.new.at_ m.key)
    (new : ∀ a ∈ moves.map fun m => m.new.at_ m.key, a ∈ allAccounts w') : Leads w metas sg ix w' := by
  refine leads (moves.map fun m => m.new.at_ m.key) ok ?_ slot known signers kept fun a member => ⟨new a member, ?_⟩
  · rw [List.map_map]
    exact only
  · obtain ⟨m, mem, rfl⟩ := List.mem_map.mp member
    obtain ⟨-, owner, lamports⟩ := fine m mem
    unfold Chain.acctOrEmpty
    rw [show (m.new.at_ m.key).key = m.key from rfl, written m mem]
    unfold Body.at_
    rw [owner, lamports]

/-- What a handler of the kind `OfferCall` wrote. -/
theorem of_replied {c' : Chain} {out : List (Pubkey × ByteArray)} {moves : List Move}
    (replied : Replied (chain w) (chain w) c' program out)
    (is : out = moves.map fun m => (m.key, m.new.data)) (fine : ∀ m ∈ moves, m.Fine w) :
    (∀ k, k ∉ moves.map (·.key) → c'.acctOrEmpty k = (chain w).acctOrEmpty k) ∧
    ∀ m ∈ moves, c'.accts m.key = some { m.old.at_ m.key with data := m.new.data } := by
  subst is
  refine ⟨fun k no => replied.others k ?_ (Nat.le_add_right _ _), fun m mem => ?_⟩
  · rw [List.map_map]
    exact no
  · exact replied.written (m.key, m.new.data) (List.mem_map_of_mem (f := fun m : Move => (m.key, m.new.data)) mem) _
      (accts_of (fine m mem).1)

theorem few_first {metas : List TxAccMeta} (n : Nat) (once : (metas.map TxAccMeta.key).Nodup) :
    ((metas.take n).map TxAccMeta.key).Nodup := by
  rw [List.map_take]
  exact (List.take_sublist n (metas.map TxAccMeta.key)).nodup once

/-! ### A handler that asks nobody -/

section Direct
variable {n : Nat} {len : UInt64} {la lr lm ll : Nat} {α M P L A γ σ o ρ τ φ π μ κ : Type}
  (h : OfferCall n len la lr lm ll α M P L A γ σ o ρ τ φ π μ κ)

/-- What the handler writes, computed. -/
def outOf (g : γ) (w : World) (metas : List TxAccMeta) (sg : List Pubkey) (ix : ByteArray) (enough : n ≤ metas.length) :
    Option (List (Pubkey × ByteArray)) :=
  let x := trailingInputs (chain w) metas sg ix program (prefixIndex n enough) n
  match h.before x w.slot with
  | .error _ => none
  | .ok b => (h.after x x b g).toOption

variable {h}

/-- If the model of the handler writes the new data of `moves`, the call is a step of the history. -/
theorem direct_step (small : Small w) {g : γ} {run : Ptr → SolanaM Unit} {op : UInt8} (works : h.WorksDirect run g)
    (ran : h.RanDirect run g) (routes : Attempt.Routes Percolator.Core.program op run) {metas : List TxAccMeta}
    {sg : List Pubkey} {ix : ByteArray} (enough : n ≤ metas.length) (opcode : 0 < ix.size ∧ byteArrayRead ix 0 = op)
    (few : metas.length ≤ MAX_TX_ACCOUNTS) (short : ix.size ≤ PACKET_DATA_SIZE)
    (once : (metas.map TxAccMeta.key).Nodup) (long : len.toNat ≤ ix.size) (accounts_ : n < 2 ^ 64) (moves : List Move)
    (computed : outOf h g w metas sg ix enough = some (moves.map fun m => (m.key, m.new.data)))
    (fine : ∀ m ∈ moves, m.Fine w) (slot : w'.slot = w.slot)
    (known : ∀ m ∈ metas, m.isWritable = true → m.key ∈ keys) (signers : ∀ k ∈ sg, ed25519IsOffCurve k = false)
    (kept : ∀ a ∈ allAccounts w', a ∈ allAccounts w ∨ a ∈ moves.map fun m => m.new.at_ m.key)
    (new : ∀ a ∈ moves.map fun m => m.new.at_ m.key, a ∈ allAccounts w') : Leads w metas sg ix w' := by
  let t : Attempt Percolator.Core.program op n := call w metas sg ix enough opcode (setup small few short once)
  unfold outOf at computed
  dsimp only at computed
  split at computed
  · cases computed
  next b before =>
    generalize after : h.after _ _ b g = result at computed
    cases result with
    | error _ => cases computed
    | ok out =>
      have ok : t.ok := CheckedCall.call_ok works t (t.at_start routes) (few_first n once) long before after
      obtain ⟨st, post, same, stack, now, time, calls_, caller, privileges, lens, rent, policy, unlinked, ran_, done_,
        made⟩ := t.ran_routed routes ok
      obtain ⟨_, b', out', before', -, after', replied⟩ := ran t.c t.committed t.metas t.sg t.ix t.pid t.calls
        st.cpiHandler t.fits accounts_ ⟨st, post, rfl, same, stack, now, time, calls_, caller, privileges, lens, rent,
          policy, unlinked, ran_, done_, made⟩
      cases Except.ok.inj (before.symm.trans before')
      cases Except.ok.inj (after.symm.trans after')
      obtain ⟨others_, written⟩ := of_replied replied (Option.some.inj computed) fine
      exact leads_moves moves ok others_ written fine slot known signers kept new

end Direct

/-! ### Op 11: a trade -/

def tradeMetas (buyer seller : Who) (ms : List Which) : List TxAccMeta :=
  [⟨dex, false⟩, ⟨buyer.place, true⟩, ⟨seller.place, true⟩, ⟨buyer.key, false⟩, ⟨seller.key, false⟩] ++
    ms.map fun x => ⟨x.place, true⟩

/-- One order for each market passed, at the mark. With 0 units the market is only looked at. -/
def tradeData (units : List UInt64) : ByteArray :=
  ⟨⟨IxOp.trade :: units.flatMap fun u => [0, 0] ++ u64ToLeBytes u ++ u64ToLeBytes 0⟩⟩

/-- What the trade writes, computed. -/
def tradeOut (w : World) (buyer seller : Who) (ms : List Which) (units : List UInt64) :
    Option (List (Pubkey × ByteArray)) :=
  outOf Impl.Trade.call () w (tradeMetas buyer seller ms) [buyer.key, seller.key] (tradeData units)
    (Nat.le_add_left 5 (ms.map _).length)

theorem trade_step (small : Small w) (buyer seller : Who) (ms : List Which) (units : List UInt64)
    (once : ((tradeMetas buyer seller ms).map TxAccMeta.key).Nodup) (few : ms.length ≤ 2)
    (short : (tradeData units).size ≤ PACKET_DATA_SIZE)
    (moves : List Move) (computed : tradeOut w buyer seller ms units = some (moves.map fun m => (m.key, m.new.data)))
    (fine : ∀ m ∈ moves, m.Fine w) (slot : w'.slot = w.slot)
    (kept : ∀ a ∈ allAccounts w', a ∈ allAccounts w ∨ a ∈ moves.map fun m => m.new.at_ m.key)
    (new : ∀ a ∈ moves.map fun m => m.new.at_ m.key, a ∈ allAccounts w') :
    Leads w (tradeMetas buyer seller ms) [buyer.key, seller.key] (tradeData units) w' := by
  refine direct_step small Impl.Trade.works Impl.Trade.ran Percolator.Core.routes_trade _
    ⟨Nat.succ_pos _, rfl⟩ ?_ short once (Nat.succ_pos _) (by decide) moves computed
    fine slot ?_ ?_ kept new
  · change (ms.map _).length + 5 ≤ _
    rw [List.length_map]
    exact Nat.le_trans (Nat.add_le_add_right few 5) (by decide)
  · intro m member writable
    rcases List.mem_append.mp member with first | later
    · clear member writable
      revert m
      cases buyer
      all_goals
        cases seller
        all_goals decide +kernel
    · obtain ⟨x, _, rfl⟩ := List.mem_map.mp later
      cases x
      all_goals decide +kernel
  · cases buyer
    all_goals
      cases seller
      all_goals decide +kernel

/-! ### Op 15: a takeover -/

def takeoverMetas (loser taker : Who) : List TxAccMeta :=
  [⟨dex, false⟩, ⟨loser.place, true⟩, ⟨taker.place, true⟩, ⟨taker.key, false⟩, ⟨market, true⟩]

def takeoverData (units : UInt64) : ByteArray := ⟨⟨IxOp.takeover :: u64ToLeBytes units⟩⟩

/-- What the takeover writes, computed. -/
def takeoverOut (w : World) (loser taker : Who) (units : UInt64) : Option (List (Pubkey × ByteArray)) :=
  outOf Impl.TakeoverProgram.call () w (takeoverMetas loser taker) [taker.key] (takeoverData units)
    (show 4 ≤ 5 by decide)

theorem takeover_step (small : Small w) (loser taker : Who) (units : UInt64)
    (once : ((takeoverMetas loser taker).map TxAccMeta.key).Nodup) (moves : List Move)
    (computed : takeoverOut w loser taker units = some (moves.map fun m => (m.key, m.new.data)))
    (fine : ∀ m ∈ moves, m.Fine w) (slot : w'.slot = w.slot)
    (kept : ∀ a ∈ allAccounts w', a ∈ allAccounts w ∨ a ∈ moves.map fun m => m.new.at_ m.key)
    (new : ∀ a ∈ moves.map fun m => m.new.at_ m.key, a ∈ allAccounts w') :
    Leads w (takeoverMetas loser taker) [taker.key] (takeoverData units) w' := by
  refine direct_step small Impl.TakeoverProgram.works Impl.TakeoverProgram.ran Percolator.Core.routes_takeover _
    ⟨show 0 < 9 by decide, rfl⟩ (show 5 ≤ MAX_TX_ACCOUNTS by decide) (show 9 ≤ _ by decide) once
    (show 1 ≤ 9 by decide) (by decide) moves computed fine slot ?_ ?_ kept new
  all_goals
    cases loser
    all_goals
      cases taker
      all_goals decide +kernel

/-! ### Op 10, a refresh, and Op 12, which closes broke positions -/

/-- Which of the two. -/
inductive Settling where
  | refresh | close

def Settling.op : Settling → UInt8
  | .refresh => IxOp.refreshLeg
  | .close => IxOp.liquidate

/-- Its handler. -/
def Settling.walk : Settling → PassedWalk.Walk 2 1 Rec.Market.size.toNat Rec.Leg.size.toNat UInt64
    Impl.PortfolioWalk.Seen Impl.PortfolioWalk.Place Impl.PortfolioWalk.Written
  | .refresh => Impl.PortfolioWalk.refresh
  | .close => Impl.PortfolioWalk.closeBroken

theorem Settling.formed (k : Settling) : k.walk.WellFormed := by
  cases k
  · exact Impl.PortfolioProgram.refresh.wellFormed
  · exact Impl.PortfolioProgram.closeBroken.wellFormed

def refreshMetas (who : Who) : List TxAccMeta := [⟨dex, false⟩, ⟨who.place, true⟩, ⟨market, true⟩]

def settleData (k : Settling) : ByteArray := ⟨⟨[k.op]⟩⟩

/-- What it writes, computed. -/
def settleOut (k : Settling) (w : World) (who : Who) : Option (List (Pubkey × ByteArray)) :=
  match k.walk.eval (trailingInputs (chain w) (refreshMetas who) [] (settleData k) program
    (prefixIndex 2 (show 2 ≤ (refreshMetas who).length from (show 2 ≤ 3 by decide))) 2) w.slot with
  | .error _ => none
  | .ok out => some (out.map fun p => (p.1, DslLifecycle.applyWordsBytes ((chain w).acctOrEmpty p.1).data p.2))

/-- Anybody settles a portfolio with a position in the market. -/
theorem settle_step (k : Settling) (small : Small w) (who : Who) (moves : List Move)
    (computed : settleOut k w who = some (moves.map fun m => (m.key, m.new.data)))
    (fine : ∀ m ∈ moves, m.Fine w) (slot : w'.slot = w.slot)
    (kept : ∀ a ∈ allAccounts w', a ∈ allAccounts w ∨ a ∈ moves.map fun m => m.new.at_ m.key)
    (new : ∀ a ∈ moves.map fun m => m.new.at_ m.key, a ∈ allAccounts w') :
    Leads w (refreshMetas who) [] (settleData k) w' := by
  have once : ((refreshMetas who).map TxAccMeta.key).Nodup := by
    cases who
    all_goals decide +kernel
  let t : Attempt Percolator.Core.program k.op 2 := call w (refreshMetas who) [] (settleData k)
    (show 2 ≤ 3 by decide) ⟨show 0 < 1 by decide, rfl⟩
    (setup small (show 3 ≤ MAX_TX_ACCOUNTS by decide) (show 1 ≤ _ by decide) once)
  unfold settleOut at computed
  split at computed
  · cases computed
  next out evaluated =>
    obtain ⟨post, succeeds, -⟩ := PassedWalk.entry_runs k.formed t.fits
      (show 2 ≤ 3 by decide) (few_first 2 once) (st := t.start) rfl rfl rfl evaluated
    have start : Percolator.Core.program ACC_MEM_LO t.start =
        k.walk.entry getClockSlot ACC_MEM_LO t.start := by
      cases k
      · exact (t.at_start PortfolioRan.refresh_routed).trans (by
          rw [Impl.PortfolioProgram.refresh.entry_eq]
          rfl)
      · exact (t.at_start PortfolioRan.close_routed).trans (by
          rw [Impl.PortfolioProgram.closeBroken.entry_eq]
          rfl)
    have ran {d : Attempt Percolator.Core.program k.op 2} (h : d.ok) : RanCalling (k.walk.entry getClockSlot) d.c
        d.metas d.sg d.ix d.pid d.committed d.calls := by
      cases k
      · exact PortfolioRan.refresh_ran h
      · exact PortfolioRan.close_ran h
    have ok : t.ok := ⟨post, start.trans succeeds⟩
    obtain ⟨st, post, same, stack, now, -, -, -, -, -, -, -, -, run, done, -⟩ := ran ok
    obtain ⟨_, out', -, -, -, -, -, evaluated', wrote, -⟩ :=
      k.walk.ran k.formed t.fits ⟨st, post, same, stack, now, run, done⟩
    cases Except.ok.inj (evaluated.symm.trans evaluated')
    have is := Option.some.inj computed
    have names : out.map Prod.fst = moves.map (·.key) := by
      have := congrArg (List.map Prod.fst) is
      rw [List.map_map, List.map_map] at this
      exact this
    refine leads_moves moves ok (fun k no => wrote.others k (names ▸ no)) (fun m mem => ?_) fine slot ?_
      (fun _ no => absurd no List.not_mem_nil) kept new
    · obtain ⟨p, listed, same⟩ := List.mem_map.mp (is ▸ List.mem_map_of_mem mem :
        (m.key, m.new.data) ∈ out.map fun p => (p.1, _))
      obtain ⟨key, data⟩ := Prod.mk.inj same
      have now := wrote.written p listed (m.old.at_ m.key) (key ▸ accts_of (fine m mem).1)
      rw [key] at now data
      refine now.trans (congrArg some ?_)
      have here : (chain w).acctOrEmpty m.key = m.old.at_ m.key := holds (fine m mem).1
      rw [← data, here, TypedRecord.afterWrites_eq]
    · cases who
      all_goals decide +kernel

end Percolator.Core.Proofs.Story

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Core.Proofs.Story."
