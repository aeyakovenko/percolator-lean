import LeanSVM.Verify.OfferCallDirect

/-!
# The checks and the calculation succeed, so the run does

`OfferCall.Join.worksDirect` says this of a `Deployment`. A page's `Call` asks for the run itself, in the start state.
This belongs in lean-svm, next to `worksDirect`.
-/
set_option autoImplicit false

namespace LeanSVM.Verify.OfferCall.Join
open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.HandlerContract LeanSVM.Verify.VerifiedHandler
open LeanSVM.Verify.OfferCall.OfferCall LeanSVM.Verify.OfferCall.Rep

variable {n : Nat} {len : UInt64} {la lr lm ll : Nat} {α M P L A γ σ o ρ τ φ π μ κ : Type}
  [InMemory α] [InMemory σ] [InMemory γ]
  (h : OfferCall n len la lr lm ll α M P L A γ σ o ρ τ φ π μ κ)
  {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {pid : Pubkey}

theorem runDirect {ask step top : UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → SolanaM Unit} {room : Nat}
    {askWork work : Ptr → Ptr → Ptr → Ptr → Ptr → Ptr → Ptr → SolanaM Unit}
    (k : Direct h ask step top room askWork work) (g : γ) (only : ∀ g' : γ, g' = g)
    (cpi : VerifyCpiHandler) (linked : List (List UInt8)) (returns : Handler.ReturnData)
    (bounds : AgaveTxBounds c ms sg ix) (count : n ≤ ms.length) (unique : ((ms.take n).map TxAccMeta.key).Nodup)
    (long : len.toNat ≤ ix.size) (b : Asked α σ)
    (before : h.before (trailingInputs c ms sg ix pid (prefixIndex n count) n) c.slot = .ok b)
    (good : ∃ out, h.after (trailingInputs c ms sg ix pid (prefixIndex n count) n)
      (trailingInputs c ms sg ix pid (prefixIndex n count) n) b g = .ok out) :
    ∃ post, mainDirect h ask step top room getClockSlot ACC_MEM_LO
      (Handler.start c ms sg ix pid cpi linked returns) = .ok () post := by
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
  obtain ⟨out, model⟩ := good
  rw [← only (InMemory.read (s₁.writeU64 (frameAt h room + 32) 0) (frameAt h room + 288))] at model
  rw [model] at pass
  obtain ⟨⟨⟩, last, ends, -⟩ := pass
  exact ⟨last, route.trans ((direct_route at40 _).trans ends)⟩

end LeanSVM.Verify.OfferCall.Join
