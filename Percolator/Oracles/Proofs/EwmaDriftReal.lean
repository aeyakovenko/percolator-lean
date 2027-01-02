import Percolator.Core.Proofs.Price
import Percolator.Oracles.Audit.EwmaDrift
import Percolator.Oracles.Proofs.EwmaCrankPromises

/-!
# Percolator.Oracles.Proofs.EwmaDriftReal

A crank in the drift, with the real Core: after it the market has the crank's price, dated this slot, and an empty sum,
and the oracle holds the crank's remainder.
-/
set_option autoImplicit false

namespace Percolator.Oracles.Proofs.EwmaDriftReal
open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.VerifiedHandler LeanSVM.Verify.HandlerContract
open LeanSVM.Verify.DslBoundCpiExt LeanSVM.Verify.DslPdaQuery LeanSVM.Verify.DslPdaExt LeanSVM.Verify.CallRecord
open LeanSVM.Verify.ConstructiveChainAuto
open Percolator Percolator.Oracle Percolator.EwmaOracle Percolator.Core.Audit
open Percolator.OracleAdapter Percolator.Oracles.Audit Percolator.Oracles.Audit.EwmaCrank
open Percolator.Oracles.Audit.EwmaOracle (oracleAt)
open Percolator.Oracles.Proofs.EwmaHandler Percolator.Oracles.Proofs.EwmaCrankHandler
open Percolator.Oracles.Proofs.EwmaCrankPromises

/-- The call's data: Op 4 and the price. -/
private theorem asked_data {ix : ByteArray} {op : UInt8} {v : UInt64} (data : ix.data.toList = op :: u64ToLeBytes v) :
    byteArrayReadU64 ix 1 = v ∧ 0 < ix.size ∧ byteArrayRead ix 0 = op := by
  obtain rfl : ix = ⟨(op :: u64ToLeBytes v).toArray⟩ := by
    apply ByteArray.ext
    rw [← data, Array.toArray_toList]
  refine ⟨LeanSVM.Verify.MemBytes.byteArrayReadU64_of_word fun k hk => ?_, Nat.succ_pos _, rfl⟩
  have cases : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 := by omega
  rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals rfl

/-- **What Core's price update leaves**: the price, the slot, an empty sum. -/
theorem core_takes {core mkt authority : Pubkey} {o : CrankOut} {c c' : Chain}
    (ran : CalleeRan core Percolator.Core.program (request o) [(mkt, true, false), (authority, false, true)] c c') :
    (marketAt c' mkt).markPrice = o.mark ∧ (marketAt c' mkt).lastOracleSlot = c.slot ∧
      (marketAt c' mkt).premiumStood = PREM_ZERO ∧
      (c'.acctOrEmpty mkt).data.size = (c.acctOrEmpty mkt).data.size := by
  obtain ⟨inner, linked, returns, signers, ix, post, policy, unlinked, data, -, bounds, run, accepted, rfl⟩ := ran
  obtain ⟨priceIs, long, byte⟩ := asked_data data
  let d : Core.Audit.Cranks.Price :=
    ⟨c, core, signers, ix, metasOf [(mkt, true, false), (authority, false, true)], inner, linked, returns,
      (by decide : 2 ≤ 2), bounds, ⟨long, byte⟩, policy, unlinked⟩
  have entry : Percolator.Core.program ACC_MEM_LO d.start = .ok () post := run
  have ok : d.ok := ⟨post, entry, accepted⟩
  have committed : d.committed = commitIx c d.metas signers post := by
    unfold Attempt.committed
    rw [d.result_of_run entry accepted]
  obtain ⟨_, -, effect, ⟨live, only, size⟩, -⟩ := Percolator.Core.Audit.Cranks.price_written d ok
  have stays : (d.after.acctOrEmpty mkt).lamports ≠ 0 := fun none =>
    live ((congrArg (·.lamports) only).symm.trans none)
  have new : d.mkt.new = d.committed.acctOrEmpty mkt := d.after_survivor ok stays
  rw [new] at size
  rw [show metasOf [(mkt, true, false), (authority, false, true)] = d.metas from rfl, ← committed]
  have read : marketAt d.committed mkt = d.mkt.after := by
    change _ = Percolator.Rec.Market.readBytes d.mkt.new.data
    rw [new]
    rfl
  rw [read, effect]
  exact ⟨priceIs, rfl, rfl, size⟩

/-- The crank ran the handler of its kind, with the linked callee. -/
theorem crank_linked (d : Crank) (ok : d.ok) (long : 2 ≤ d.ix.size)
    (distinct : ((d.metas.take 5).map TxAccMeta.key).Nodup) :
    RanLinked d.linked d.cpi (Handler.entry (handler d.kind d.c.unixTimestamp) getClockSlot PErr.aliasedAccounts)
      d.c d.metas d.sg d.ix d.pid d.committed d.calls := by
  obtain ⟨post, run, accepted⟩ := ok
  have committed : d.committed = commitIx d.c d.metas d.sg post := by
    unfold Attempt.committed
    rw [Attempt.result_of_run _ run accepted]
  have calls : d.calls = post.cpiCalls := by
    unfold Attempt.calls
    rw [Attempt.result_of_run _ run accepted]
  rw [d.at_start routedCrank, crank_run (pid := d.pid) (st := d.start) d.fits rfl, ite_eq_left long] at run
  obtain ⟨entry, member, ran⟩ := (CheckedDispatch.selectOp_iff (by decide)).mp run
  have start := (kinds_are _ member).2.start (pid := d.pid) d.cpi d.linked d.returns d.fits d.enough distinct
  replace ran := start.symm.trans ran
  exact ⟨d.start, post, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, d.policy, d.unlinked, ran,
    committed, calls.symm⟩

/-- The crank's call was made, after it wrote its own record. -/
theorem crank_call (d : Crank) (linked : pubkeyToBytes d.core.key ∈ d.linked) (q : Quote)
    (o : CrankOut) (timed : RanLinked d.linked d.cpi
      (Handler.entry (handler d.kind d.c.unixTimestamp) getClockSlot PErr.aliasedAccounts)
      d.c d.metas d.sg d.ix d.pid d.committed d.calls)
    (read : (handler d.kind d.c.unixTimestamp d.c.slot).read.eval
      (trailingInputs d.c d.metas d.sg d.ix d.pid (prefixIndex 5 d.enough) 5) = .ok (viewOf d q))
    (computed : (d.facts q).decides = .ok o) :
    AcceptedAll d.cpi d.core.key (request o) d.asked d.pid [(d.oracle.key, words o)] d.c d.committed := by
  have program : (trailingInputs d.c d.metas d.sg d.ix d.pid (prefixIndex 5 d.enough) 5).key
      updateOracleCall.progSlot = d.core.key := rfl
  have all := Handler.accepted_all (handler d.kind d.c.unixTimestamp) (safe _ _) (bounded _ _ _)
    (spec := updateOracleCall) sized (when_ := fun _ _ _ => true) (fun _ _ _ _ => rfl) rfl d.fits timed d.enough
    read computed rfl (by rw [program]; exact linked)
  dsimp only at all
  rw [program] at all
  exact all

/-- **A successful crank with the real Core.** -/
theorem crank_real (d : Crank) (ok : d.ok)
    (deployed : Deployed d.core.key Percolator.Core.program d.cpi d.linked) (q : Quote) (reads : d.Reads q) :
    ∃ o, d.Room ∧ (d.facts q).decides = .ok o ∧
      (marketAt d.committed d.market.key).markPrice = o.mark ∧
      (marketAt d.committed d.market.key).lastOracleSlot = d.c.slot ∧
      (marketAt d.committed d.market.key).premiumStood = PREM_ZERO ∧
      (oracleAt d.committed d.oracle.key).markHorizonSlots = d.oracle.before.markHorizonSlots ∧
      (oracleAt d.committed d.oracle.key).driftRemainder = o.rem := by
  obtain ⟨o, _, ⟨q', reads', decided'⟩, may, _, _, _, wrote⟩ := did d ok
  have oracle := (oracle_read d ok may wrote).1
  obtain ⟨long, less, unique, -, -, record, same, room, -⟩ := may
  obtain ⟨market_, authority_, -⟩ := core_apart unique
  have distinct : ((d.metas.take 5).map TxAccMeta.key).Nodup := by
    rw [five_keys]
    exact unique
  have read := (read_iff d less).mpr ⟨same, room, q, reads, rfl⟩
  have computed : (d.facts q).decides = .ok o := by
    have same_view : viewOf d q = viewOf d q' :=
      Except.ok.inj (read.symm.trans ((read_iff d less).mpr ⟨same, room, q', reads', rfl⟩))
    obtain rfl : q = q' := congrArg (·.feed) same_view
    exact decided'
  have timed := crank_linked d ok long distinct
  have all := crank_call d deployed.1 q o timed read computed
  obtain ⟨c₁, c₀, after, wrote₁, held, clock, called, holds⟩ :=
    AcceptedAll.ran (accounts := d.asked) (data := request o) deployed all
  obtain ⟨mark, last, fresh, size⟩ := core_takes called
  have listed : (d.market.key, true, false) ∈ d.asked := List.mem_cons_self
  have untouched : ∀ k, k ≠ d.oracle.key → c₁.acctOrEmpty k = d.c.acctOrEmpty k := fun k ne =>
    wrote₁.others k (fun h => ne (by
      simpa using h))
  have start := held _ listed
  have data : (c₀.acctOrEmpty d.market.key).data = (d.c.acctOrEmpty d.market.key).data := by
    have := congrArg (fun s => s.data) start
    simp only [CpiAccountSnapshot.of] at this
    rw [untouched _ market_] at this
    exact ByteArray.ext (Array.toList_inj.mp this)
  have end_ := holds d.market.key false listed (size.trans (congrArg ByteArray.size
      (data.trans (congrArg (·.data) (untouched _ market_)).symm)))
    (by
      rw [untouched _ market_]
      have length := record.2.2.1
      change (d.c.acctOrEmpty d.market.key).data.size = _ at length
      rw [length]
      decide)
  have after_data : (d.committed.acctOrEmpty d.market.key).data = (after.acctOrEmpty d.market.key).data := by
    have := congrArg (fun s => s.data) end_
    simp only [CpiAccountSnapshot.of] at this
    exact ByteArray.ext (Array.toList_inj.mp this)
  have new : marketAt d.committed d.market.key = marketAt after d.market.key := by
    unfold marketAt
    rw [after_data]
  have slots : c₀.slot = d.c.slot := congrArg (·.1) clock
  have oracleRecord := (nothingElse d ok).2.2
  have left : d.committed.acctOrEmpty d.oracle.key = d.oracle.new := (d.after_survivor ok oracleRecord.1).symm
  refine ⟨o, room, computed, ?_, ?_, ?_, ?_, ?_⟩
  · rw [new, mark]
  · rw [new, last, slots]
  · rw [new, fresh]
  · unfold oracleAt
    rw [left, oracle]
  · unfold oracleAt
    rw [left, oracle]

end Percolator.Oracles.Proofs.EwmaDriftReal
