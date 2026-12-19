import Percolator.Verify.PromiseWindDown
import LeanSVM.Verify.HandlerStore
import LeanSVM.Verify.WitnessAuto
import LeanSVM.Verify.ConstructiveExitAuto
import Percolator.Verify.AbstractSimpleSpecs
namespace Percolator.Verify.PromiseCoreWindDownCranksFwd
open LeanSVM.Verify.ExitViewAuto
open LeanSVM.Verify.HandlerContract
open Percolator.Verify.WindDown

open LeanSVM LeanSVM.Verify TxForward ConstructiveChainAuto TxCommitFrame Percolator Percolator.TypedAccounts
open Percolator.Verify.TypedChainComposition

local notation "dp₀" S => AccountView.dataPtr (TxSlotBundle.slotPtr (LocalTxSetup.slots S) 0)

variable {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {pid : Pubkey}

/-- `Core.dispatch` on a serialized transaction is the route table at the first instruction byte. -/
theorem dispatch_route (S : LocalTxSetup c metas signers ix pid) (len : 0 < ix.size) :
    Core.dispatch ACC_MEM_LO S.slots.sPre = route (byteArrayRead ix 0) ACC_MEM_LO S.slots.sPre := by
  have byte := S.ixByte 0 len
  rw [u64_add_0] at byte
  rw [dispatch_eq_route (fwd_parseIxOnly S.slots).run (S.ixLen ▸ len), byte]
  rfl

/-- Op 14 accounts: the market, writable. No signer is listed. -/
def windDownMetas (mktKey : Pubkey) : List TxAccMeta := [⟨mktKey, true⟩]

section Op14

variable {mktKey : Pubkey} {a : ChainAcct}

local notation "M₁" => windDownMetas mktKey

open Core.SimpleOps

local notation "marketInput" f:max => Query.inputs c metas signers ix pid (fun _ : Unit => ⟨0, f⟩)

/-- Op 14 reads only the first account. The signer list and all writable flags are arbitrary. -/
theorem windDown_verified (S : LocalTxSetup c metas signers ix pid) (first : 0 < metas.length)
    (tag : 0 < ix.size ∧ byteArrayRead ix 0 = IxOp.startWindDown) :
    Verified (windDownAction.model (marketInput first) c.slot) (fun _ _ => False) ⟨pid, metas, signers⟩ c S.slots.sPre
      (Core.dispatch ACC_MEM_LO) (dirtyData S.slots [⟨0, first⟩])
      (windDownAction.Written (marketInput first) c.slot (dp₀ S) S.slots.sPre) := by
  refine windDownAction.verify layout bounded S (fun _ => ⟨0, first⟩) STACK_MEM_HI
    ((fwd_clock_of Core.Kernels.getClockSlot) _ (S.room (by decide))
      (show STACK_MEM_HI.toNat % 8 = 0 by decide)).1 ?_
  have h := TxForward.fwd_unpack1 S.slots PErr.aliasedAccounts first (fun _ _ => rfl)
  refine (dispatch_route S tag.1).trans ((congrArg (route · ACC_MEM_LO S.slots.sPre) tag.2).trans ?_)
  change handleStartWindDown ACC_MEM_LO S.slots.sPre = _
  unfold handleStartWindDown
  rw [CheckedDispatch.bind_ok h.run]
  rfl

theorem windDown_refines (S : LocalTxSetup c metas signers ix pid) (first : 0 < metas.length)
    (tag : 0 < ix.size ∧ byteArrayRead ix 0 = IxOp.startWindDown) :
    (windDownAction.model (marketInput first) c.slot).Outcome (fun _ _ => False) ⟨pid, metas, signers⟩ c
      (Contract.succeeded (Core.dispatch ACC_MEM_LO S.slots.sPre))
      (executeChainTxn c pid Core.dispatch metas signers ix).accts :=
  Contract.refines (prog := Core.dispatch) (ix := ix) (windDown_verified S first tag).valid

/-- **Op 14, forward.** On any chain where the market is active and its oracle is stale, compiled
`Core.dispatch` succeeds on a `StartWindDown` transaction with an empty signer list, the transaction is a
`ProgramAgaveStep`, and the committed market record differs only in `status = STATUS_WINDDOWN`. -/
theorem op14_startWindDown_constructive {P : AgavePolicy} (S : LocalTxSetup c M₁ [] ix pid)
    (funded : Funded c M₁)
    (tag : 0 < ix.size ∧ byteArrayRead ix 0 = IxOp.startWindDown) (ha : c.accts mktKey = some a)
    (ho : a.owner = pid) (hs : a.data.size = Market.size.toNat)
    (hm : (Market.readBytes a.data).magic = MAGIC_MARKET)
    (active : (Market.readBytes a.data).status = STATUS_ACTIVE)
    (stale : (Market.readBytes a.data).lastOracleSlot.toNat + (Market.readBytes a.data).maxStaleness.toNat <
      c.slot.toNat) :
    ∃ t a', Core.dispatch ACC_MEM_LO (serializeTx c M₁ [] ix pid) = .ok () t ∧
      P.Step pid Core.dispatch c (commitTx c M₁ [] t) [] ∧ (commitTx c M₁ [] t).accts mktKey = some a' ∧
      Market.readBytes a'.data = { Market.readBytes a.data with status := STATUS_WINDDOWN } := by
  have wr := S.metaWritable ⟨0, Nat.one_pos⟩ rfl
  have lookup : c.acctOrEmpty mktKey = a := acctOrEmpty_of_lookup ha
  have live : (c.acctOrEmpty mktKey).lamports ≠ 0 := funded ⟨0, Nat.one_pos⟩ wr
  have ok := (permissionless ix ha ho (lookup ▸ live) hs hm active stale).1
  obtain ⟨⟨⟩, t, cert, _⟩ := (windDown_verified S Nat.one_pos tag).forward ok
  have p := constructive_local_step (P := P) S (fun _ h => nomatch h) cert.run cert.mem (by svm_slots_writable) funded
  have run := cert.run
  rw [dispatch_route S tag.1, tag.2] at run
  obtain ⟨b, _, _, post, _⟩ := AbstractSimpleSpecs.startWindDown_checked S.slots.hB run
  have old : b.mktAcct = a := Option.some.inj (b.mkt_some.symm.trans ha)
  obtain ⟨a', found, read⟩ := p.readStruct wr mktKey (svm_codec Market) (Nat.le_of_eq (hs.symm.trans
    (congrArg (fun x => x.data.size) lookup.symm)))
  exact ⟨t, a', cert.run, p.step, found, read.trans (old ▸ post)⟩

end Op14
end Percolator.Verify.PromiseCoreWindDownCranksFwd
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.PromiseCoreWindDownCranksFwd."
