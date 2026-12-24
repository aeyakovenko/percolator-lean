import LeanSVM.Verify.CalleeWrites
import LeanSVM.Verify.CalleeModel
import Percolator.Core.Proofs.TradeOp11Chain
import Percolator.Core.Proofs.TradeOp23RunsOk

/-!
# Op 23: a matcher, the chain of the example, and the calculation on it

The markets and the taker are those of `TradeOp11Chain`. The maker has named the matcher account (key 41) of the
program 40. The taker buys 2 in market A and 1 in market B, only reducing there; market C is passed. The matcher
answers number 4, price 101 for the first and 99 for the second, at the asked size.
-/
set_option autoImplicit false

namespace Percolator.Core.Audit.TradeOp23.Example
open LeanSVM LeanSVM.Verify Percolator Percolator.Core Percolator.Core.Audit Percolator.Core.Audit.Positions
open Percolator.Core.Audit.TradeOp11.Example
open Percolator.Core.Audit.TradeText
open LeanSVM.Verify.OfferCall LeanSVM.Verify.OfferCall.OfferCall Percolator.Core.Proofs.KernelPut
open Percolator.Core.Impl.TradeWithMatcher (call)

/-! ### The matcher -/

def ans : List UInt8 := u64 MAGIC_MRET.toUInt64 ++ u64 4 ++ u64 101000000 ++ u64 2000000 ++ u64 99000000 ++
  u64 1000000 ++ Percolator.Core.Audit.TradeOp11.Example.zeros 96

def mm : Pubkey := key 40

/-- The matcher writes `ans` over its account of 144 bytes, the first of the three that it is given. -/
def quote : CalleeAnswer := fun mem inv =>
  match inv.infos with
  | [ctx, _, _] =>
    if cpiMetaAllowsWrite mem inv ctx = true ∧ memReadBytes mem ctx.ownerPtr 32 = pubkeyToBytes mm ∧ ctx.dataLen = 144
    then some (LeanSVM.Verify.overwrite mem ctx.dataPtr ans) else none
  | _ => none

/-! ### The chain -/

def instr : Pubkey := DslIxSysvar.sysvarInstructionsId

def maker : ChainAcct :=
  ⟨key 21, key 1, 1, ⟨⟨[0x50, 0x46, 0x4C, 0x4F, 0, 0, 0, 0] ++ pk 10 ++ pk 31 ++ pk 41 ++ u64 100000000 ++
    u64 5000000 ++ u64 5000000 ++ u64 10000000 ++ leg SIDE_LONG 1 11 1000000 0 5000000 10000000 5000000 ++
    Percolator.Core.Audit.TradeOp11.Example.zeros 672⟩⟩, false⟩

def program : ChainAcct := ⟨mm, key 2, 1, ByteArray.empty, true⟩

def ctxData : ByteArray := ⟨⟨u64 0 ++ u64 3 ++ Percolator.Core.Audit.TradeOp11.Example.zeros 128⟩⟩

def ctx (data : ByteArray) : ChainAcct := ⟨key 41, mm, 1, data, false⟩

def sysvar : ChainAcct := ⟨instr, key 0, 1, ByteArray.empty, false⟩

def accounts23 (ctxd : ByteArray) : List ChainAcct :=
  [dex, buyer, maker, market 11 1 1000000 1000000 2 0 0, market 12 2 1000000 1000000 2 0 0,
    market 13 3 0 0 1 20000000 20000000, program, ctx ctxd, sysvar]

def chain23 : Chain := WitnessAuto.mkChain 1 (accounts23 ctxData)

/-- Only reduce, the taker buys, quantity, limit. -/
def order23 (only buys : UInt8) (qty limit : UInt64) : List UInt8 := [only, buys] ++ u64 qty ++ u64 limit

def data23 : ByteArray := ⟨⟨[IxOp.tradeWithMatcher] ++ order23 0 1 2000000 101000000 ++
  order23 1 1 1000000 99000000 ++ order23 0 0 0 0⟩⟩

def metas23 : List TxAccMeta :=
  [⟨key 10, false⟩, ⟨key 20, true⟩, ⟨key 30, false⟩, ⟨key 21, true⟩, ⟨mm, false⟩, ⟨key 41, true⟩, ⟨instr, false⟩,
    ⟨key 11, true⟩, ⟨key 12, true⟩, ⟨key 13, true⟩]

def signers23 : List Pubkey := [key 30]

/-! ### The calculation -/

def inputs23 (c : Chain) : LeanSVM.Verify.Query.Inputs (Fin 7) :=
  LeanSVM.Verify.Query.trailingInputs c metas23 signers23 data23 (key 1)
    (LeanSVM.Verify.VerifiedHandler.prefixIndex 7 (by decide : 7 ≤ metas23.length)) 7

/-- The chain as the matcher leaves it. -/
def answeredChain : Chain := WitnessAuto.mkChain 1 (accounts23 ⟨⟨ans⟩⟩)

/-- The answer is checked and the new data computed, on the chain as the matcher leaves it. -/
def written23 : Option (List (Pubkey × ByteArray)) :=
  match OfferCall.before call (inputs23 chain23) chain23.slot with
  | .error _ => none
  | .ok b =>
    match (call.asks.answer b.read).eval (inputs23 answeredChain) with
    | .error _ => none
    | .ok g => (OfferCall.after call (inputs23 chain23) (inputs23 answeredChain) b g).toOption

/-- The chain with the answer and the new data. -/
def afterOf23 (o : List (Pubkey × ByteArray)) : Chain :=
  WitnessAuto.mkChain 1 ((accounts23 ⟨⟨ans⟩⟩).map fun a => { a with data := (o.lookup a.key).getD a.data })

def good23 (o : List (Pubkey × ByteArray)) : Bool :=
  decide (o.map Prod.fst = [key 11, key 12, key 20, key 21] ∧
    cash (afterOf23 o) (key 20) < TradeText.initialMargins (afterOf23 o) (key 20))

theorem checkedB : written23.any good23 = true := by
  unfold written23
  delta OfferCall.OfferCall.after OfferCall.OfferCall.stepOne OfferCall.OfferCall.place
    OfferCall.OfferCall.topBoth OfferCall.OfferCall.topOne
  simp only [put_fast]
  decide +kernel

theorem checked : ∃ b o, OfferCall.before call (inputs23 chain23) chain23.slot = .ok b ∧
    (call.asks.answer b.read).eval (inputs23 answeredChain) = .ok () ∧
    OfferCall.after call (inputs23 chain23) (inputs23 answeredChain) b () = .ok o ∧
    o.map Prod.fst = [key 11, key 12, key 20, key 21] ∧
    cash (afterOf23 o) (key 20) < TradeText.initialMargins (afterOf23 o) (key 20) := by
  have all := checkedB
  unfold written23 at all
  cases first : OfferCall.before call (inputs23 chain23) chain23.slot with
  | error _ =>
    rw [first] at all
    cases all
  | ok b =>
    rw [first] at all
    dsimp only at all
    cases mid : (call.asks.answer b.read).eval (inputs23 answeredChain) with
    | error _ =>
      rw [mid] at all
      cases all
    | ok g =>
      rw [mid] at all
      dsimp only at all
      cases g
      cases last : OfferCall.after call (inputs23 chain23) (inputs23 answeredChain) b () with
      | error _ =>
        rw [last] at all
        cases all
      | ok o =>
        rw [last] at all
        have is := of_decide_eq_true (show good23 o = true from all)
        exact ⟨b, o, rfl, mid, last, is⟩

end Percolator.Core.Audit.TradeOp23.Example
