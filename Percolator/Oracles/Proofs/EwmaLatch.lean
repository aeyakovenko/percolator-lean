import LeanSVM.Verify.HandlerCpiWriteback
import LeanSVM.Verify.HandlerCpiValidate
import Percolator.Oracles.Audit.EwmaLatch
import Percolator.Oracles.Proofs.EwmaCrankProgram
import Percolator.Oracles.Proofs.EwmaSettle

/-!
# Percolator.Oracles.Proofs.EwmaLatch

From the sentences about one crank and one settlement to every history.
-/

set_option autoImplicit false

namespace Percolator.Oracles.Proofs.EwmaLatch

open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query Percolator Percolator.EwmaOracle HandlerContract
open Percolator.Oracles.Audit.EwmaLatch
open Percolator.Oracles.Audit.EwmaCrankProgram (Cranked CrankOfKind)

theorem patched_magic (w : UInt64) (st : UInt8) : (patchStateWord0 w st).toUInt32 = w.toUInt32 := by
  have mask : ∀ i < 32, (0xFFFFFF00FFFFFFFF : UInt64).toBitVec.getLsbD i = true := by decide
  apply UInt32.toBitVec_inj.mp
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have h64 : i < 64 := by omega
  unfold patchStateWord0
  have ones : (4294967295#32 : BitVec 32)[i] = true := by
    have all : ∀ j < 32, (4294967295#32 : BitVec 32).getLsbD j = true := by decide
    simpa [BitVec.getLsbD_eq_getElem hi] using all i hi
  simp [UInt64.toBitVec_shiftLeft, hi, h64, ones]

theorem patched_state (w : UInt64) (st : UInt8) : (patchStateWord0 w st >>> 32).toUInt8 = st := by
  have mask : ∀ i < 8, (0xFFFFFF00FFFFFFFF : UInt64).toBitVec.getLsbD (32 + i) = false := by decide
  apply UInt8.toBitVec_inj.mp
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have h1 : 32 + i < 64 := by omega
  unfold patchStateWord0
  have zero : (18446742978492891135#64 : BitVec 64)[32 + i] = false := by
    simpa [BitVec.getLsbD_eq_getElem h1] using mask i hi
  simp [UInt64.toBitVec_shiftLeft, UInt64.toBitVec_shiftRight, hi, h1, zero]

/-- The four words of a crank leave the size, the magic number and the settle price, and set the
state byte. -/
theorem crank_words {a : ChainAcct} {slot mark live : UInt64} {st : UInt8}
    (size : a.data.size = EwoOff.size.toNat) :
    let data := afterWrites a (Writes.nil
      |>.put EwoOff.lastCrankSlot slot |>.put EwoOff.ewmaPrice mark |>.put EwoOff.lastLivePrice live
      |>.put 0 (patchStateWord0 (byteArrayReadU64 a.data 0) st)).words
    data.size = a.data.size ∧
    byteArrayReadU32 data 0 = byteArrayReadU32 a.data 0 ∧
    byteArrayRead data 4 = st ∧
    byteArrayReadU64 data EwoOff.settledPrice.toNat = byteArrayReadU64 a.data EwoOff.settledPrice.toNat := by
  intro data
  have shape : data =
      patch (patch (patch (patch a.data 0 (u64ToLeBytes (patchStateWord0 (byteArrayReadU64 a.data 0) st)))
        368 (u64ToLeBytes live)) 336 (u64ToLeBytes mark)) 352 (u64ToLeBytes slot) := by
    simp only [data, afterWrites, Writes.put, Writes.nil, Contract.words, Contract.apply, ↓reduceIte]
    rfl
  have size' : a.data.size = 376 := size
  have word : byteArrayReadU64 data 0 = patchStateWord0 (byteArrayReadU64 a.data 0) st := by
    rw [shape, LeanSVM.Verify.HandlerCpiWriteback.byteArrayReadU64_patch_disjoint (by (try simp only [HandlerContract.patch_size]); omega) (by omega),
      LeanSVM.Verify.HandlerCpiWriteback.byteArrayReadU64_patch_disjoint (by (try simp only [HandlerContract.patch_size]); omega) (by omega),
      LeanSVM.Verify.HandlerCpiWriteback.byteArrayReadU64_patch_disjoint (by (try simp only [HandlerContract.patch_size]); omega) (by omega),
      Contract.byteArrayReadU64_patch_u64 (by omega)]
  refine ⟨by rw [shape]; simp only [HandlerContract.patch_size], ?_, ?_, ?_⟩
  · rw [byteArrayReadU32_eq_u64_toUInt32, byteArrayReadU32_eq_u64_toUInt32 a.data, word, patched_magic]
  · have keep : ∀ (d : ByteArray) (off : Nat) (v : UInt64), 4 < off → 4 < d.size →
        byteArrayRead (patch d off (u64ToLeBytes v)) 4 = byteArrayRead d 4 := by
      intro d off v far long
      rw [HandlerContract.patch_byte long, ite_eq_right (by omega)]
      simp [byteArrayRead, long]
    rw [shape, keep _ 352 _ (by omega) (by (try simp only [HandlerContract.patch_size]); omega),
      keep _ 336 _ (by omega) (by (try simp only [HandlerContract.patch_size]); omega),
      keep _ 368 _ (by omega) (by (try simp only [HandlerContract.patch_size]); omega),
      HandlerContract.patch_byte (by omega), ite_eq_left (by omega)]
    exact patched_state _ _
  · change byteArrayReadU64 data 344 = byteArrayReadU64 a.data 344
    rw [shape, LeanSVM.Verify.HandlerCpiWriteback.byteArrayReadU64_patch_disjoint (by (try simp only [HandlerContract.patch_size]); omega) (by omega),
      LeanSVM.Verify.HandlerCpiWriteback.byteArrayReadU64_patch_disjoint (by (try simp only [HandlerContract.patch_size]); omega) (by omega),
      LeanSVM.Verify.HandlerCpiWriteback.byteArrayReadU64_patch_disjoint (by (try simp only [HandlerContract.patch_size]); omega) (by omega),
      LeanSVM.Verify.HandlerCpiWriteback.byteArrayReadU64_patch_disjoint (by (try simp only [HandlerContract.patch_size]); omega) (by omega)]

/-- One accepted instruction of the program, other than Init, keeps the latch. -/
theorem ours {c c' : Chain} {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {pid key : Pubkey}
    {calls : List CpiCall} {price : UInt64} (bounds : AgaveTxBounds c ms sg ix)
    (ran : RanCalling dispatch c ms sg ix pid c' calls) (op : byteArrayRead ix 0 ≠ 0)
    (latched : Latched pid key price c) : Latched pid key price c' := by
  obtain ⟨a, get, own, size, lam, magic, live, settled⟩ := latched
  have found : c.acctOrEmpty key = a := by
    unfold Chain.acctOrEmpty
    rw [get]
  have opcode : byteArrayRead ix 0 = 1 ∨ byteArrayRead ix 0 = 2 := by
    have r := ran
    rw [EwmaCrankProgram.dispatch_eq] at r
    obtain ⟨_, h, member, _⟩ := RanCalling.row bounds r
    simp only [EwmaCrankProgram.rows, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at member
    rcases member with ⟨e, _⟩ | ⟨e, _⟩ | ⟨e, _⟩
    · exact absurd e op
    · exact .inl e
    · exact .inr e
  rcases opcode with one | two
  · have crank : ∀ (kind st : UInt8) (quoted), CrankOfKind kind st quoted → byteArrayRead ix 1 = kind →
        (st = STATE_LIVE ∨ st = STATE_SETTLING) → Latched pid key price c' := by
      intro kind st quoted sentence is which
      obtain ⟨x, saw, rest⟩ := sentence c c' ms sg ix pid calls bounds ran one is
      obtain ⟨_, _, _, _, state, _, _, _, _, mktMagic, q, o, made, _, computed, _, _, wrote⟩ := rest
      have notPassed : key ∉ [x.key 1] := by
        intro m
        rw [List.mem_singleton] at m
        have : x.acct 1 = a := by rw [saw.acct 1, ← m, found]
        rw [this, show MktOff.magic.toNat = 0 from rfl] at mktMagic
        rw [show EwoOff.magic.toNat = 0 from rfl] at magic
        rw [magic] at mktMagic
        exact absurd mktMagic (by decide)
      by_cases target : x.key 0 = key
      · have acct : x.acct 0 = a := by rw [saw.acct 0, target, found]
        rw [acct] at state wrote
        have settling : st = STATE_SETTLING := which.resolve_left fun h => live (state.trans h)
        have after := wrote.written _ (List.mem_singleton.mpr rfl) (target ▸ notPassed) a (target ▸ get)
        rw [target] at after
        obtain ⟨sized, magic', state', settled'⟩ := crank_words (slot := c.slot) (mark := o.mark)
          (live := o.lastLive) (st := if o.done then STATE_TERMINATED else st) size
        refine ⟨_, after, own, sized.trans size, lam, magic'.trans magic, ?_, settled'.trans settled⟩
        refine fun h => absurd (state'.symm.trans h) ?_
        rw [settling]
        cases o.done <;> decide
      · refine ⟨a, wrote.kept key a get ?_ notPassed, own, size, lam, magic, live, settled⟩
        simpa using Ne.symm target
    rcases (EwmaCrankProgram.onlyKinds c c' ms sg ix pid calls bounds ran one).2 with k | k | k | k | k
    · exact crank _ _ _ EwmaCrankProgram.custom k (.inl rfl)
    · exact crank _ _ _ EwmaCrankProgram.pyth k (.inl rfl)
    · exact crank _ _ _ EwmaCrankProgram.chainlink k (.inl rfl)
    · exact crank _ _ _ EwmaCrankProgram.switchboard k (.inl rfl)
    · exact crank _ _ _ EwmaCrankProgram.settling k (.inr rfl)
  · have settle : ∀ (kind : UInt8) (quoted), Audit.EwmaSettle.SettleOfKind kind quoted →
        byteArrayRead ix 1 = kind → Latched pid key price c' := by
      intro kind quoted sentence is
      obtain ⟨x, saw, rest⟩ := sentence c c' ms sg ix pid calls bounds ran two is
      obtain ⟨_, _, _, _, state, _, _, _, _, _, _, _, q, _, _, _, _, _, _, wrote⟩ := rest
      have target : x.key 0 ≠ key := by
        intro m
        have acct : x.acct 0 = a := by rw [saw.acct 0, m, found]
        rw [acct] at state
        exact live state
      refine ⟨a, wrote.kept key a get ?_, own, size, lam, magic, live, settled⟩
      simpa using Ne.symm target
    rcases (EwmaSettle.onlyKinds c c' ms sg ix pid calls bounds ran two).2 with k | k | k | k
    · exact settle _ _ EwmaSettle.custom k
    · exact settle _ _ EwmaSettle.pyth k
    · exact settle _ _ EwmaSettle.chainlink k
    · exact settle _ _ EwmaSettle.switchboard k

/-- One entry of a history, other than Init of this program, keeps the latch. -/
theorem one_entry {d : Deployment} (entry : d.entrypoint = dispatch) {c c' : Chain} {e : TxEntry} {key : Pubkey}
    {price : UInt64} (step : EntryStep d c e c') (ok : e.Allowed fun _ _ ix => byteArrayRead ix 0 ≠ 0)
    (before : Latched d.progId key price c) : Latched d.progId key price c' := by
  cases e with
  | ours ms sg ix calls =>
    obtain ⟨bounds, ran⟩ := step.ranCalling
    rw [entry] at ran
    exact ours bounds ran ok before
  | other p =>
    cases step with
    | other notOurs rules _ =>
      obtain ⟨a, get, own, size, lam, rest⟩ := before
      obtain ⟨lam', more, get'⟩ := rules.ownerRule key a get (by
        rw [own]
        exact fun h => notOurs h.symm)
      refine ⟨_, get', own, size, fun z => lam (UInt64.toNat_inj.mp ?_), rest⟩
      change lam' = 0 at z
      rw [z] at more
      exact Nat.le_zero.mp more

theorem settlePriceIsFinal : SettlePriceIsFinal := by
  intro d entry c c' history key price run allowed start
  induction run with
  | nil _ => exact start
  | entry step _ ih =>
    exact ih (fun x member => allowed x (List.mem_cons_of_mem _ member))
      (one_entry entry step (allowed _ List.mem_cons_self) start)
  | reap _ ih =>
    obtain ⟨a, get, own, size, lam, rest⟩ := start
    exact ih allowed ⟨a, reapZeroLamportAccounts_accts_some.mpr ⟨get, lam⟩, own, size, lam, rest⟩
  | time _ accts _ ih =>
    obtain ⟨a, get, rest⟩ := start
    exact ih allowed ⟨a, accts ▸ get, rest⟩

end Percolator.Oracles.Proofs.EwmaLatch
