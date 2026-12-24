import Percolator.Audit.ChecksInside

/-! # `ChecksInside` for the entries that create an account or sign a call

Both are `Handler.entryPda` with a handler that checks and writes as the declared one. -/
set_option autoImplicit false

namespace Percolator.ChecksInside
open LeanSVM LeanSVM.Verify LeanSVM.Verify.DslPdaExt LeanSVM.Verify.DslBoundCpiExt
open LeanSVM.Verify.DslMultiWrite

theorem create {k n : Nat} {len : UInt64} {α β : Type} (new : CreateCall (Fin n) α β)
    (h : UInt64 → VerifiedHandlerN k (Fin n) len α β) (dupErr : UInt64)
    (bounded : ∀ slot, (h slot).toUpdateN.Bounded) : ChecksInside (Handler.createEntry new h dupErr) :=
  .signed new.address.gate (fun signer now => { h now with after := new.run signer }) dupErr new.owned
    fun _ now => bounded now

theorem signedCall {k n : Nat} {len : UInt64} {α β : Type} (authority : PdaGate (Fin n))
    (h : UInt64 → VerifiedHandlerN k (Fin n) len α β) (call : BoundCpiSpecExt (Fin n) α β)
    (when_ : α → UInt64 → β → Bool) (dupErr : UInt64) (owned : authority.seeds.prog = .program)
    (unsigned : ∀ a slot b, call.signer a slot b = none) (bounded : ∀ slot, (h slot).toUpdateN.Bounded) :
    ChecksInside (Handler.signedEntry authority h call when_ dupErr owned unsigned) :=
  .signed authority (fun signer now =>
    { h now with
      after := fun a slot b p => if when_ a slot b then call.toAfterSigned signer a slot b p else pure () })
    dupErr owned fun _ now => bounded now

end Percolator.ChecksInside
