import Percolator.Core.Proofs.TradeSigned
import Percolator.Core.Audit.TradeOp11
import Percolator.Core.Proofs.Program

/-!
# Op 11 succeeds if its checks and its calculation do

`Join.worksDirect` of lean-svm says it of a deployed program; this says it of the call of a promise (`t.ok`), with the
same proof.
-/
set_option autoImplicit false

namespace Percolator.Core.Proofs.TradeRuns

open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.OfferCall LeanSVM.Verify.OfferCall.Join
open LeanSVM.Verify.VerifiedHandler LeanSVM.Verify.HandlerContract LeanSVM.Verify.OfferCall.Rep LeanSVM.Verify.OfferCall.OfferCall
open LeanSVM.Verify.OfferCall (OfferCall)
open Percolator Percolator.Core
open Percolator.Core.Audit.TradeOp11
open Percolator.Core.Impl.Trade (call askLoop stepLoop topLoop askWork stepWork)

variable {n : Nat} {len : UInt64} {la lr lm ll : Nat} {α M P L A γ σ o ρ τ φ π μ κ : Type}
  [InMemory α] [InMemory σ] [InMemory γ]
  (h : OfferCall n len la lr lm ll α M P L A γ σ o ρ τ φ π μ κ)
  {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {pid : Pubkey}

/-- What an instance with no quoter shows. -/
theorem mainDirect_ok {ask step top : UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → SolanaM Unit} {room : Nat}
    {askWork work : Ptr → Ptr → Ptr → Ptr → Ptr → Ptr → Ptr → SolanaM Unit}
    (k : Direct h ask step top room askWork work) (g : γ) (only : ∀ g' : γ, g' = g) {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {pid : Pubkey}
    (cpi : VerifyCpiHandler) (linked : List (List UInt8)) (returns : Handler.ReturnData)
    (bounds : AgaveTxBounds c ms sg ix) (count : n ≤ ms.length) (unique : ((ms.take n).map TxAccMeta.key).Nodup)
    (long : len.toNat ≤ ix.size) {b : OfferCall.Asked α σ}
    (before : h.before (trailingInputs c ms sg ix pid (prefixIndex n count) n) c.slot = .ok b)
    {out : List (Pubkey × ByteArray)}
    (after : h.after (trailingInputs c ms sg ix pid (prefixIndex n count) n)
      (trailingInputs c ms sg ix pid (prefixIndex n count) n) b g = .ok out) :
    ∃ post, mainDirect h ask step top room getClockSlot ACC_MEM_LO (Handler.start c ms sg ix pid cpi linked returns) = .ok () post := by
  let S : StrictInput.Prefix n c ms sg ix pid := ⟨bounds, unique⟩
  have full : ∀ j : Fin n, (canonical (ix := ix) (sg := sg) bounds pid).nonDup (prefixIndex n count j) = true :=
    fun j => S.full _ j.isLt
  let st : SvmState := Handler.start c ms sg ix pid cpi linked returns
  obtain ⟨a, asked, pre, all, rfl⟩ :=
    (before_ok_iff h (ctx (ix := ix) (sg := sg) bounds pid count (frameAt h room)) _ _).mp before
  have start := to_reply h k.toLoops (fun _ _ _ _ => Pure.pure ()) bounds count full long (st := st) rfl rfl pre
  dsimp only at start
  rw [show askAll h (ctx (ix := ix) (sg := sg) bounds pid count (frameAt h room)) a st.slot = _ from all]
    at start
  obtain ⟨base, s₁, route, shape, -, rep, cl, -⟩ := start
  have onStack := rep.fixed.onStack
  have big := (stackSize_ge h).1
  have at40 : (frameAt h room).toNat + 40 ≤ STACK_MEM_HI.toNat := by
    change (frameAt h room).toNat + _ + _ ≤ _ at onStack
    omega
  have pass := from_reply h k bounds count full pre all rep cl
  dsimp only at pass
  rw [← only (InMemory.read (s₁.writeU64 (frameAt h room + 32) 0) (frameAt h room + 288))] at after
  have model : h.after (trailingInputs c ms sg ix pid (prefixIndex n count) n)
      (trailingInputs c ms sg ix pid (prefixIndex n count) n) asked.asked
      (InMemory.read (s₁.writeU64 (frameAt h room + 32) 0) (frameAt h room + 288)) = .ok out := after
  rw [model] at pass
  obtain ⟨⟨⟩, last, ends, -⟩ := pass
  refine ⟨last, ?_⟩
  exact route.trans ((direct_route at40 _).trans ends)

theorem attempt_ok (t : Call) (count : 5 ≤ t.metas.length) (unique : ((t.metas.take 5).map TxAccMeta.key).Nodup)
    (long : (1 : UInt64).toNat ≤ t.ix.size) {b : OfferCall.Asked Impl.TradeRecords.Read Impl.TradeRecords.St}
    (before : call.before (trailingInputs t.c t.metas t.sg t.ix t.pid (prefixIndex 5 count) 5) t.c.slot = .ok b)
    {out : List (Pubkey × ByteArray)}
    (after : call.after (trailingInputs t.c t.metas t.sg t.ix t.pid (prefixIndex 5 count) 5)
      (trailingInputs t.c t.metas t.sg t.ix t.pid (prefixIndex 5 count) 5) b () = .ok out) : t.ok := by
  obtain ⟨post, run⟩ := mainDirect_ok call Impl.Trade.direct () (fun _ => rfl) t.start.cpiHandler t.start.linkedCalleeProgs
    t.start.cpiReturnDataHandler t.fits count unique long before after
  refine ⟨post, ?_⟩
  exact (t.at_start Percolator.Core.routes_trade).trans
    ((congrFun (congrFun Impl.Trade.entry_is ACC_MEM_LO) t.start).trans run)

end Percolator.Core.Proofs.TradeRuns

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Core.Proofs.TradeRuns."
