import Percolator.Core.Proofs.ClearPositionRecords
import Percolator.Core.Proofs.PortfolioBooked

/-! # What the markets hold after a refresh -/
set_option autoImplicit false
namespace Percolator.Core.Proofs.PortfolioMarkets
open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.PassedWalk LeanSVM.Verify.VerifiedHandler
open LeanSVM.Verify.HandlerContract LeanSVM.Verify.DslSubWordAndSize LeanSVM.Verify.ConstructiveChainAuto
open Percolator Percolator.Core.Audit Percolator.Core.Impl.Settle Percolator.Core.Impl.Portfolio
open Percolator.Core.Proofs.Words Percolator.Core.Proofs.PortfolioAttempt Percolator.Core.Proofs.PortfolioBooked
open Percolator.Core.Proofs.ClearPosition (clear_of apart_of)
open Percolator.Core.Impl.PortfolioWalk (Written poolWords refresh)

/-- The market `m` with the money `p`. -/
def withPool (m : Market) (p : Pool) : Market :=
  { m with realizedPool := p.cash, insurance := p.insurance, totalPosPnl := p.owed, insFronted := p.lent,
           cumFronted := p.lentEver, cumRepaid := p.repaidEver }

/-- The six words of the refresh change only the market's money. -/
theorem market_pool {d : ByteArray} (size : d.size = 464) (w : Written) :
    Market.readBytes (put d (poolWords w .nil).words) =
      withPool (Market.readBytes d) ⟨w.cash, w.insurance, w.owed, w.lent, w.lentEver, w.repaidEver⟩ := by
  have offs : (poolWords w .nil).words.map (·.1.toNat) = [176, 184, 192, 360, 440, 448] := rfl
  have c (o m : Nat) (h : ∀ a ∈ [176, 184, 192, 360, 440, 448], o + m ≤ a ∨ a + 8 ≤ o) := clear_of offs h
  have u (o : Nat) (h : ∀ a ∈ [176, 184, 192, 360, 440, 448], o + 8 ≤ a ∨ a + 8 ≤ o) := u64_other (c o 8 h) d
  have k (o : Nat) (h : ∀ a ∈ [176, 184, 192, 360, 440, 448], o + 32 ≤ a ∨ a + 8 ≤ o) := key_other (c o 32 h) d
  have v (o : Nat) (h : (∀ a ∈ [176, 184, 192, 360, 440, 448], a = o ∨ o + 8 ≤ a ∨ a + 8 ≤ o) ∧ o + 8 ≤ 464) :=
    u64_put (apart_of offs h.1) (size ▸ h.2)
  svm_struct_congr
    [u32_other (c 0 4 (by decide)) d, byte_other (c 4 1 (by decide)) d, u16_other (c 6 2 (by decide)) d,
      u 8 (by decide), k 16 (by decide), k 48 (by decide), u 80 (by decide), u 88 (by decide), u 96 (by decide),
      u 104 (by decide), u 112 (by decide), u 128 (by decide), u 136 (by decide), u 144 (by decide),
      u 152 (by decide), u 160 (by decide), u 168 (by decide), v 176 (by decide), v 184 (by decide),
      v 192 (by decide), u 200 (by decide), u 208 (by decide), u 216 (by decide), u 224 (by decide),
      u 232 (by decide), u 240 (by decide), u 248 (by decide), u 256 (by decide), u 264 (by decide),
      u 272 (by decide), u 280 (by decide), u 288 (by decide), u 296 (by decide), u 304 (by decide),
      k 312 (by decide), u 344 (by decide), u 352 (by decide), v 360 (by decide), k 368 (by decide),
      u 400 (by decide), k 408 (by decide), v 440 (by decide), v 448 (by decide), u 456 (by decide)]

/-- If the market reads the same afterwards, not a single byte has changed. -/
theorem market_still {d : ByteArray} (size : d.size = 464) {w : Written}
    (same : Market.readBytes (put d (poolWords w .nil).words) = Market.readBytes d) :
    put d (poolWords w .nil).words = d := by
  rw [market_pool size] at same
  refine put_still fun x m => ?_
  change x ∈ [(Market.realizedPoolOff, w.cash), (Market.insuranceOff, w.insurance), (Market.totalPosPnlOff, w.owed),
    (Market.insFrontedOff, w.lent), (Market.cumFrontedOff, w.lentEver), (Market.cumRepaidOff, w.repaidEver)] at m
  simp only [List.mem_cons, List.not_mem_nil, or_false] at m
  rcases m with rfl | rfl | rfl | rfl | rfl | rfl
  · exact congrArg Market.realizedPool same
  · exact congrArg Market.insurance same
  · exact congrArg Market.totalPosPnl same
  · exact congrArg Market.insFronted same
  · exact congrArg Market.cumFronted same
  · exact congrArg Market.cumRepaid same

variable {entry : Ptr → SolanaM Unit} {op : UInt8}

/-- **What a successful refresh computes and what the markets then hold.** The call reads one position for each passed
    market (`mine`). `refreshAll` succeeds for them, and each market holds the money that it gives. Nothing else of a
    market changes. -/
theorem refresh_markets (wf : refresh.WellFormed) (d : Attempt entry op 2)
    (ran : RanCalling (refresh.entry getClockSlot) d.c d.metas d.sg d.ix d.pid d.committed d.calls) (ok : d.ok) :
    ∃ free r, (refreshAll (portfolioRec d.c (d.key 1)).capital (mine d)).eval = .ok (free, r) ∧
      r.length = (d.passed Market.readBytes).length ∧
      ∀ (p : Nat) (lt : p < (d.passed Market.readBytes).length) (lt' : p < r.length),
        let k := (d.passed Market.readBytes)[p].key
        marketRec d.after k = withPool (marketRec d.c k) r[p].pool := by
  obtain ⟨s1, state, settled, free, spare, u, r, first, -, decided, before, second, -, _, length, each⟩ :=
    booked pay_turn (fun h => by
      simp only [Scalar.eval_ok_bind, Scalar.eval_ok_pure] at h
      obtain ⟨_, -, rfl⟩ := h
      rfl) wf d ran ok
  simp only [Scalar.eval_ok_bind, Scalar.eval_ok_pure] at decided
  obtain ⟨_, covers, is⟩ := decided
  rw [← is] at before second
  refine ⟨spare, r, Portfolio.refreshWalk_iff.mp ?_, length, fun p lt lt' => ?_⟩
  · simp only [Portfolio.refreshWalk, Scalar.eval_ok_bind, Scalar.eval_ok_pure]
    exact ⟨_, first, _, covers, _, second, rfl⟩
  · obtain ⟨v, ⟨-, -, _, _, written⟩, -, new⟩ := each p lt (by omega) lt'
    obtain ⟨facts, -⟩ := facts wf d ran
    have member := List.getElem_mem lt
    have size := (facts.market _ member).1.2.1
    obtain ⟨m, -, -, isAt⟩ := mem_passed member
    have data := congrArg (fun a : ChainAcct => Market.readBytes a.data) new
    dsimp only at data ⊢
    rw [afterWrites_eq, market_pool (by rw [isAt]; rw [isAt] at size; exact size), ← written.pool] at data
    rw [isAt] at data ⊢
    exact data

end Percolator.Core.Proofs.PortfolioMarkets
