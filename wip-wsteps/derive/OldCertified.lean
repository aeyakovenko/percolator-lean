import Percolator.Verify.TypedCertifiedOracleAdapter
import Percolator.Oracles.Proofs.AdapterCrankProgram
import Percolator.Oracles.Proofs.AdapterInit

/-!
# The three certified adapter theorems of `Verify/TypedCertifiedOracleAdapter`

The new leaves of the same names give the page sentences, which speak of runs of the dispatch. Joined here to the
certified run, for the input that Solana gives the program for a transaction:

* `certified_oracleAdapter_init_sound`: `init_certified`. The pins of this run: marker, feed type, program, market and
  feed id (the old statement asked for the id only when the pin flag is set).
* `certified_oracleAdapter_crank_sound`: `crank_certified`. The pins of this run: the program and the market that the
  adapter names. The Pyth feed id is no longer checked by a crank, which reads no feed (decided split: Record reads,
  `pinned_pyth_id`).
* `certified_oracleAdapter_unknown_opcode_rejects`: the leaf of the same name, from opcode 3 (opcode 2 is Record).

The old statements took any memory state with the runtime obligations. These take the states that are a transaction:
`s = d.start` for Init, `Loaded` for the crank.
-/
set_option autoImplicit false

/-! From `wip-wdead/derive/OldAdapter.lean`, where the whole old file is. -/
namespace Percolator.Oracles.Proofs.AdapterOldPromises
open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query Percolator Percolator.Oracle Percolator.OracleAdapter

/-- `oracleAdapter_crank_respects_pin_and_auth`, the accounts: an accepted crank is for the program
and the market that the adapter names. -/
theorem crank_respects_accounts (c c' : Chain) (ms : List TxAccMeta) (sg : List Pubkey) (ix : ByteArray)
    (pid : Pubkey) (calls : List CpiCall) (bounds : AgaveTxBounds c ms sg ix)
    (ran : RanCalling crankAdapter c ms sg ix pid c' calls) :
    ∃ x : Query.Inputs (Fin 4), Saw x c ms sg ix pid ∧
      x.key 3 = (Key.field 0 Rec.Adapter.percProgOff).get x ∧ x.key 1 = (Key.field 0 Rec.Adapter.marketOff).get x := by
  obtain ⟨x, _, _, saw, _, _, _, prog, market, _⟩ :=
    AdapterCrankProgram.cranked c c' ms sg ix pid calls bounds ran
  exact ⟨x, saw, prog, market⟩

/-- `oracleAdapter_init_pins_feed_and_market`. -/
theorem init_pins_feed_and_market (d : Percolator.Oracles.Audit.AdapterInit.Init) (ok : d.ok) :
    byteArrayReadU32 d.adapter.new.data 0 = Percolator.Oracle.Rec.Adapter.marker ∧
    ∃ bump, d.adapter.after = d.record bump ∧ (d.record bump).feedType = byteArrayRead d.ix 2 ∧
      (d.record bump).percProg = d.core.key ∧ (d.record bump).market = d.market.key ∧
      (d.record bump).feedId = byteArrayReadPubkey d.ix 28 := by
  obtain ⟨⟨bump, _, after⟩, marked, _⟩ := AdapterInit.effect d ok
  exact ⟨marked, bump, after, rfl, rfl, rfl, rfl⟩

end Percolator.Oracles.Proofs.AdapterOldPromises

namespace WstepsOldCertified

open LeanSVM LeanSVM.Input LeanSVM.Verify LeanSVM.Verify.Query Percolator Percolator.Oracle Percolator.OracleAdapter
open LeanSVM.Verify.CheckedDispatch
open Percolator.Verify.TypedCertifiedOracleAdapter

variable (art : CheckedArtifact expectedElfSize expectedSha256Hex) {lowerPriv : Input → Ptr → Prop}
  {x : Input} {s post : SvmState}

theorem init_certified (obs : CheckedCursorRuntimeObligations art Oracle.Adapter.dispatch lowerPriv x s)
    (hEntry : Oracle.Adapter.entrypoint x.ptr s = (0, post))
    (d : Percolator.Oracles.Audit.AdapterInit.Init) (at_ : x.ptr = ACC_MEM_LO) (input : s = d.start) :
    (∃ (a : LoadedArtifact) (z : Output), CheckedElfWitness art x 0 post a z ∧
      (∀ y, ACC_MEM_LO.toNat ≤ y.toNat → (machineSvmState z).mem y = post.mem y)) ∧
    byteArrayReadU32 d.adapter.new.data 0 = Percolator.Oracle.Rec.Adapter.marker ∧
    ∃ bump, d.adapter.after = d.record bump ∧ (d.record bump).feedType = byteArrayRead d.ix 2 ∧
      (d.record bump).percProg = d.core.key ∧ (d.record bump).market = d.market.key ∧
      (d.record bump).feedId = byteArrayReadPubkey d.ix 28 := by
  obtain ⟨a, z, witness, mem, _⟩ := certified_oracleAdapter_init_sound art obs hEntry
  have ran := entry_ok_iff.mp hEntry
  rw [at_, input] at ran
  exact ⟨⟨a, z, witness, mem⟩,
    Percolator.Oracles.Proofs.AdapterOldPromises.init_pins_feed_and_market d ⟨post, ran⟩⟩

/-- `s` is the input of the transaction: the memory, clock and privileges that Solana gives the program. -/
structure Loaded (s : SvmState) (c : Chain) (ms : List TxAccMeta) (sg : List Pubkey) (ix : ByteArray)
    (pid : Pubkey) : Prop where
  mem : s.mem = (serializeTx c ms sg ix pid).mem
  stack : s.stackSp = STACK_MEM_HI
  slot : s.slot = c.slot
  time : s.unixTimestamp = c.unixTimestamp
  calls : s.cpiCalls = []
  caller : s.callerProgramId = pubkeyToBytes pid
  privileges : s.callerSlotPrivileges = (serializeTx c ms sg ix pid).callerSlotPrivileges
  lengths : s.callerSlotOrigDataLens = (serializeTx c ms sg ix pid).callerSlotOrigDataLens
  rent : s.rent = c.rent
  policy : CpiPolicyNested pid s.cpiHandler
  unlinked : PinnedUnlinked s.linkedCalleeProgs

theorem crank_certified (obs : CheckedCursorRuntimeObligations art Oracle.Adapter.dispatch lowerPriv x s)
    (hOp : OpcodeInput 1 x.ptr s) (hEntry : Oracle.Adapter.entrypoint x.ptr s = (0, post))
    {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {pid : Pubkey}
    (at_ : x.ptr = ACC_MEM_LO) (input : Loaded s c ms sg ix pid) (bounds : AgaveTxBounds c ms sg ix) :
    (∃ (a : LoadedArtifact) (z : Output), CheckedElfWitness art x 0 post a z ∧
      (∀ y, ACC_MEM_LO.toNat ≤ y.toNat → (machineSvmState z).mem y = post.mem y)) ∧
    ∃ i : Query.Inputs (Fin 4), Saw i c ms sg ix pid ∧ i.key 3 = (Key.field 0 Rec.Adapter.percProgOff).get i ∧
      i.key 1 = (Key.field 0 Rec.Adapter.marketOff).get i := by
  obtain ⟨a, z, witness, mem, _⟩ := certified_oracleAdapter_crank_sound art obs hEntry
  have ran := entry_ok_iff.mp hEntry
  rw [dispatch_eq_of_opcode hOp] at ran
  have crank : Oracle.crankAdapter x.ptr s = .ok () post := by simpa [rows, selectOp] using ran
  rw [at_] at crank
  exact ⟨⟨a, z, witness, mem⟩, Percolator.Oracles.Proofs.AdapterOldPromises.crank_respects_accounts c
    (commitIx c ms sg post) ms sg ix pid post.cpiCalls bounds
    ⟨s, post, input.mem, input.stack, input.slot, input.time, input.calls, input.caller, input.privileges,
      input.lengths, input.rent, input.policy, input.unlinked, crank, rfl, rfl⟩⟩

#print axioms init_certified
#print axioms crank_certified
#check @certified_oracleAdapter_unknown_opcode_rejects

end WstepsOldCertified
