import LeanSVM.Verify.HandlerMeets
import LeanSVM.Verify.HandlerMeetsCreate
set_option autoImplicit false

namespace LeanSVM.Verify
open LeanSVM LeanSVM.Verify ConstructiveChainAuto HandlerContract TxForward TxCommitFrame
open LeanSVM.Verify.Query LeanSVM.Verify.VerifiedHandler LeanSVM.Verify.DslMultiWrite LeanSVM.Verify.CallRecord
open LeanSVM.Verify.DslBoundCpiExt LeanSVM.Verify.DslPdaExt LeanSVM.Verify.DslStageRunKit

namespace Handler
variable {c c' : Chain} {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {pid : Pubkey}
theorem entryPda_long {k n : Nat} {len : UInt64} {α β : Type} {check : PdaGate (Fin n)}
    {h : PdaSigner (Fin n) → UInt64 → Handler k (Fin n) len α β} {dupErr : UInt64}
    {owned : check.seeds.prog = .program} {calls : List CpiCall} (bounds : AgaveTxBounds c ms sg ix)
    (success : RanCalling (entryPda check h dupErr owned) c ms sg ix pid c' calls) (fits : n < 2 ^ 64 := by decide) :
    len.toNat ≤ ix.size := by
  obtain ⟨_, _, same, stack, now, _, _, _, _, _, _, _, _, run, _, _⟩ := success
  obtain ⟨_, b, _, _, _, _, _, _, _, _, _, _, _, _, _, run⟩ := entryPda_checked h bounds same stack now run fits
  unfold Handler.run at run
  obtain ⟨_, _, enough, _⟩ := (LeanSVM.Verify.bind_ok_iff ..).mp run
  have le := of_decide_eq_true ((require_ok_iff ..).mp enough).1
  rw [ge_iff_le, UInt64.le_iff_toNat_le] at le
  exact b.ixSlice_len_toNat ▸ le

end Handler
namespace Attempt
variable {entryPoint : Ptr → SolanaM Unit} {op : UInt8} {n : Nat} (d : Attempt entryPoint op n) {k : Nat} {len : UInt64} {α β : Type} {rows : CheckedDispatch.OpcodeRows} {bad dupErr tooMany : UInt64}
  (g : UInt64 → VerifiedHandlerN k (Fin n) len α β) {authority : PdaGate (Fin n)}
  {call : BoundCpiSpecExt (Fin n) α β} {when_ : α → UInt64 → β → Bool} {owned : authority.seeds.prog = .program}
  {unsigned : ∀ a slot b, call.signer a slot b = none}
include g in
theorem signed_long (table : entryPoint = CheckedDispatch.dispatchRows rows bad)
    (member : (op, CheckedDispatch.exactly n
      (Handler.signedEntry authority g call when_ dupErr owned unsigned) tooMany) ∈ rows)
    (ok : d.ok) (fits : n < 2 ^ 64 := by decide) (unique : (rows.map Prod.fst).Nodup := by decide) :
    len.toNat ≤ d.ix.size := by
  obtain ⟨_, ran⟩ := RanCalling.exactly d.fits (d.ran_routed (Routes.of_rows table member unique) ok) fits
  unfold Handler.signedEntry at ran
  exact Handler.entryPda_long d.fits ran fits

end Attempt
end LeanSVM.Verify
