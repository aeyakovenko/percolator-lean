import Percolator.Core.Proofs.TradeWithMatcher
import Percolator.Core.Audit.TradeOp23

/-!
# Op 23 succeeds if its checks pass and the matcher answers well, as the promise says it (`t.ok`)

`OfferCall.Join.works` says this of a `Deployment`. A page's `Call` asks for the run itself, in the start state.
-/
set_option autoImplicit false

namespace Percolator.Core.Proofs.TradeMatcherRuns
open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.HandlerContract LeanSVM.Verify.VerifiedHandler
open LeanSVM.Verify.ConstructiveChainAuto LeanSVM.Verify.DslLifecycle LeanSVM.Verify.VerifiedCpiHandler
open LeanSVM.Verify.OfferCall LeanSVM.Verify.OfferCall.OfferCall LeanSVM.Verify.OfferCall.Rep
open LeanSVM.Verify.OfferCall.Join

variable {n : Nat} {len : UInt64} {la lr lm ll : Nat} {α M P L A γ σ o ρ τ φ π μ κ : Type}
  [InMemory α] [InMemory σ] [InMemory γ]
  (h : OfferCall n len la lr lm ll α M P L A γ σ o ρ τ φ π μ κ)

theorem main_ok {ask step top : UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → SolanaM Unit}
    {call : (Fin n → AccountView) → UInt64 → UInt64 → SolanaM Unit} {room : Nat} {reserve : UInt64}
    {askWork work : Ptr → Ptr → Ptr → Ptr → Ptr → Ptr → Ptr → SolanaM Unit}
    (k : Compiled h ask step top call room reserve askWork work) {c : Chain} {ms : List TxAccMeta}
    {sg : List Pubkey} {ix : ByteArray} {pid : Pubkey} (cpi : VerifyCpiHandler) (linked : List (List UInt8))
    (returns : Handler.ReturnData) (unlinked : PinnedUnlinked linked) (bounds : AgaveTxBounds c ms sg ix)
    (count : n ≤ ms.length) (unique : ((ms.take n).map TxAccMeta.key).Nodup) (long : len.toNat ≤ ix.size)
    {b : OfferCall.Asked α σ}
    (before : h.before (trailingInputs c ms sg ix pid (prefixIndex n count) n) c.slot = .ok b)
    (notSelf : (trailingInputs c ms sg ix pid (prefixIndex n count) n).key h.asks.program ≠ pid)
    (allowed : ∀ a ∈ h.asks.accounts, a.2 = true →
      (trailingInputs c ms sg ix pid (prefixIndex n count) n).writable a.1 = true ∧
        ((trailingInputs c ms sg ix pid (prefixIndex n count) n).acct a.1).executable = false)
    (accepts : Accepts cpi ((trailingInputs c ms sg ix pid (prefixIndex n count) n).key h.asks.program)
      (h.callData b c.slot).data.toList (h.callAccounts (trailingInputs c ms sg ix pid (prefixIndex n count) n)) c)
    (good : ∀ c₂, AfterCall cpi ((trailingInputs c ms sg ix pid (prefixIndex n count) n).key h.asks.program)
        (h.callData b c.slot).data.toList (h.callAccounts (trailingInputs c ms sg ix pid (prefixIndex n count) n))
        c c₂ →
      (∀ p ∈ h.asks.answerSpecs, p.2.Sat (trailingInputs c₂ ms sg ix pid (prefixIndex n count) n) p.1) ∧
        ∃ g out, (h.asks.answer b.read).eval (trailingInputs c₂ ms sg ix pid (prefixIndex n count) n) = .ok g ∧
          h.after (trailingInputs c ms sg ix pid (prefixIndex n count) n)
            (trailingInputs c₂ ms sg ix pid (prefixIndex n count) n) b g = .ok out) :
    ∃ post, main h ask step top call room LeanSVM.getClockSlot ACC_MEM_LO
      (Handler.start c ms sg ix pid cpi linked returns) = .ok () post := by
  let S : StrictInput.Prefix n c ms sg ix pid := ⟨bounds, unique⟩
  have full : ∀ j : Fin n, (canonical (ix := ix) (sg := sg) bounds pid).nonDup (prefixIndex n count j) = true :=
    fun j => S.full _ j.isLt
  let st : SvmState := Handler.start c ms sg ix pid cpi linked returns
  obtain ⟨a, asked, pre, all, rfl⟩ :=
    (before_ok_iff h (ctx (ix := ix) (sg := sg) bounds pid count (frameAt h room)) _ _).mp before
  have start := to_call h k bounds count full long (st := st) rfl rfl rfl rfl pre
  dsimp only at start
  rw [show askAll h (ctx (ix := ix) (sg := sg) bounds pid count (frameAt h room)) a st.slot = _ from all]
    at start
  obtain ⟨base, s₁, route, shape, begins, rep, asks⟩ := start
  have handler : base.cpiHandler = cpi := congrArg SvmState.cpiHandler shape
  obtain ⟨mid, sent⟩ := Send.send_runs h unique long k.reserveAligned k.reserveHolds k.callIs k.fits begins
    (congrArg SvmState.txDataAllocated shape) (congrArg SvmState.cpiBaselineMem shape) rep asks c.slot notSelf allowed
    (handler.symm ▸ accepts)
    (fun c₂ called => by
      rw [handler] at called
      obtain ⟨sat, g, _, answer, -⟩ := good c₂ called
      exact ⟨sat, g, answer⟩)
  obtain ⟨t, g, -, called, -, -, sat, answer, rep₂, high⟩ :=
    Send.send_ran h unique long k.reserveAligned k.reserveHolds k.callIs k.fits begins rep asks c.slot sent
  rw [handler] at called
  obtain ⟨-, g', out, answer', model⟩ := good _ called
  obtain rfl : g = g' := by
    have both := answer.symm.trans answer'
    cases both
    rfl
  have pass := from_call h k bounds count full pre all called sat rep₂ high
  dsimp only at pass
  rw [show h.after (ctx (ix := ix) (sg := sg) bounds pid count (frameAt h room)).x _ _ _ = _ from model]
    at pass
  obtain ⟨⟨⟩, last, ends, -⟩ := pass
  exact ⟨last, route.trans ((CheckedDispatch.bind_ok sent).trans ends)⟩

end Percolator.Core.Proofs.TradeMatcherRuns
