import LeanSVM.Verify.ChainExt
import Percolator.Matchers.Proofs.PropAmmInitViews
import Percolator.Oracles.Audit.EwmaOracle
import Percolator.Oracles.Proofs.EwmaLatch

/-!
# Percolator.Oracles.Proofs.EwmaPost

What one crank or settlement leaves in the accounts after the transaction: the fields of the config
that are fixed at Init, the settle price under a crank, and every account it did not write.
-/

set_option autoImplicit false

namespace Percolator.Oracles.Proofs

open LeanSVM LeanSVM.Verify LeanSVM.Verify.HandlerContract LeanSVM.Verify.Query
open Percolator Percolator.EwmaOracle Percolator.Oracles.Audit
open Percolator.Matchers.Proofs.PropAmmInit (commitTx_at)

private theorem ewo_ba_u16_eq {a b : ByteArray} {off : Nat}
    (h : ∀ k, k < 2 → byteArrayRead a (off + k) = byteArrayRead b (off + k)) :
    Audit.byteArrayReadU16 a off = Audit.byteArrayReadU16 b off := by
  unfold Audit.byteArrayReadU16
  have h0 := h 0 (by decide)
  rw [Nat.add_zero] at h0
  rw [h0, h 1 (by decide)]

private theorem ewo_ba_u32_eq {a b : ByteArray} {off : Nat}
    (h : ∀ k, k < 4 → byteArrayRead a (off + k) = byteArrayRead b (off + k)) :
    byteArrayReadU32 a off = byteArrayReadU32 b off := by
  unfold byteArrayReadU32
  have h0 := h 0 (by decide)
  rw [Nat.add_zero] at h0
  rw [h0, h 1 (by decide), h 2 (by decide), h 3 (by decide)]

private theorem ewo_ba_u64_eq {a b : ByteArray} {off : Nat}
    (h : ∀ k, k < 8 → byteArrayRead a (off + k) = byteArrayRead b (off + k)) :
    byteArrayReadU64 a off = byteArrayReadU64 b off := by
  have hLo : byteArrayReadU32 a off = byteArrayReadU32 b off :=
    ewo_ba_u32_eq fun k hk => h k (by omega)
  have hHi : byteArrayReadU32 a (off + 4) = byteArrayReadU32 b (off + 4) :=
    ewo_ba_u32_eq fun k hk => by
      have := h (4 + k) (by omega)
      rw [← Nat.add_assoc] at this
      exact this
  unfold byteArrayReadU64
  rw [hLo, hHi]

private theorem ewo_ba_pk_eq {a b : ByteArray} {off : Nat}
    (h : ∀ k, k < 32 → byteArrayRead a (off + k) = byteArrayRead b (off + k)) :
    byteArrayReadPubkey a off = byteArrayReadPubkey b off := by
  unfold byteArrayReadPubkey
  congr 1
  · exact ewo_ba_u64_eq fun k hk => h k (by omega)
  · exact ewo_ba_u64_eq fun k hk => by
      have := h (8 + k) (by omega)
      rw [← Nat.add_assoc] at this
      exact this
  · exact ewo_ba_u64_eq fun k hk => by
      have := h (16 + k) (by omega)
      rw [← Nat.add_assoc] at this
      exact this
  · exact ewo_ba_u64_eq fun k hk => by
      have := h (24 + k) (by omega)
      rw [← Nat.add_assoc] at this
      exact this

theorem ewmaImmutableEq_of_bytes {d1 d0 : ByteArray}
    (h0 : ∀ off, off < 4 → byteArrayRead d1 off = byteArrayRead d0 off)
    (h1 : ∀ off, 5 ≤ off → off < 336 → byteArrayRead d1 off = byteArrayRead d0 off)
    (h2 : ∀ off, 360 ≤ off → off < 368 → byteArrayRead d1 off = byteArrayRead d0 off) :
    EwmaImmutableEq (readEwma d1) (readEwma d0) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ewo_ba_u32_eq fun k hk => h0 _ (by
      rw [show EwoOff.magic.toNat = 0 from rfl]
      omega)
  · exact h1 5 (by decide) (by decide)
  · exact h1 6 (by decide) (by decide)
  · exact h1 7 (by decide) (by decide)
  · exact h1 8 (by decide) (by decide)
  · exact h1 9 (by decide) (by decide)
  · exact ewo_ba_u16_eq fun k hk => h1 _ (by
      rw [show EwoOff.ahBandBps.toNat = 10 from rfl]
      omega) (by
      rw [show EwoOff.ahBandBps.toNat = 10 from rfl]
      omega)
  · exact ewo_ba_pk_eq fun k hk => h1 _ (by
      rw [show EwoOff.percProg.toNat = 16 from rfl]
      omega) (by
      rw [show EwoOff.percProg.toNat = 16 from rfl]
      omega)
  · exact ewo_ba_pk_eq fun k hk => h1 _ (by
      rw [show EwoOff.market.toNat = 48 from rfl]
      omega) (by
      rw [show EwoOff.market.toNat = 48 from rfl]
      omega)
  · exact ewo_ba_pk_eq fun k hk => h1 _ (by
      rw [show EwoOff.liveFeed.toNat = 80 from rfl]
      omega) (by
      rw [show EwoOff.liveFeed.toNat = 80 from rfl]
      omega)
  · exact ewo_ba_pk_eq fun k hk => h1 _ (by
      rw [show EwoOff.liveFeedOwner.toNat = 112 from rfl]
      omega) (by
      rw [show EwoOff.liveFeedOwner.toNat = 112 from rfl]
      omega)
  · exact ewo_ba_pk_eq fun k hk => h1 _ (by
      rw [show EwoOff.liveFeedId.toNat = 144 from rfl]
      omega) (by
      rw [show EwoOff.liveFeedId.toNat = 144 from rfl]
      omega)
  · exact ewo_ba_pk_eq fun k hk => h1 _ (by
      rw [show EwoOff.settleFeed.toNat = 176 from rfl]
      omega) (by
      rw [show EwoOff.settleFeed.toNat = 176 from rfl]
      omega)
  · exact ewo_ba_pk_eq fun k hk => h1 _ (by
      rw [show EwoOff.settleFeedOwner.toNat = 208 from rfl]
      omega) (by
      rw [show EwoOff.settleFeedOwner.toNat = 208 from rfl]
      omega)
  · exact ewo_ba_pk_eq fun k hk => h1 _ (by
      rw [show EwoOff.settleFeedId.toNat = 240 from rfl]
      omega) (by
      rw [show EwoOff.settleFeedId.toNat = 240 from rfl]
      omega)
  · exact ewo_ba_u64_eq fun k hk => h1 _ (by
      rw [show EwoOff.maxFeedAge.toNat = 272 from rfl]
      omega) (by
      rw [show EwoOff.maxFeedAge.toNat = 272 from rfl]
      omega)
  · exact ewo_ba_u64_eq fun k hk => h1 _ (by
      rw [show EwoOff.maxConfBps.toNat = 280 from rfl]
      omega) (by
      rw [show EwoOff.maxConfBps.toNat = 280 from rfl]
      omega)
  · exact ewo_ba_u64_eq fun k hk => h1 _ (by
      rw [show EwoOff.markHorizonSlots.toNat = 288 from rfl]
      omega) (by
      rw [show EwoOff.markHorizonSlots.toNat = 288 from rfl]
      omega)
  · exact ewo_ba_u64_eq fun k hk => h1 _ (by
      rw [show EwoOff.expirySlot.toNat = 296 from rfl]
      omega) (by
      rw [show EwoOff.expirySlot.toNat = 296 from rfl]
      omega)
  · exact ewo_ba_u64_eq fun k hk => h1 _ (by
      rw [show EwoOff.minSettlePrice.toNat = 304 from rfl]
      omega) (by
      rw [show EwoOff.minSettlePrice.toNat = 304 from rfl]
      omega)
  · exact ewo_ba_u64_eq fun k hk => h1 _ (by
      rw [show EwoOff.maxSettlePrice.toNat = 312 from rfl]
      omega) (by
      rw [show EwoOff.maxSettlePrice.toNat = 312 from rfl]
      omega)
  · exact ewo_ba_u64_eq fun k hk => h1 _ (by
      rw [show EwoOff.settleMaxAge.toNat = 320 from rfl]
      omega) (by
      rw [show EwoOff.settleMaxAge.toNat = 320 from rfl]
      omega)
  · exact ewo_ba_u64_eq fun k hk => h1 _ (by
      rw [show EwoOff.settleMaxConfBps.toNat = 328 from rfl]
      omega) (by
      rw [show EwoOff.settleMaxConfBps.toNat = 328 from rfl]
      omega)
  · exact ewo_ba_u64_eq fun k hk => h2 _ (by
      rw [show EwoOff.decaySlots.toNat = 360 from rfl]
      omega) (by
      rw [show EwoOff.decaySlots.toNat = 360 from rfl]
      omega)

/-- Words written at 0 (all but its state byte), from 336 to 359 and from 368 leave the fields
fixed at Init. -/
private theorem keeps {a : ChainAcct} {data : ByteArray}
    (same : ∀ i, i ≠ 4 → (i < 336 ∨ (360 ≤ i ∧ i < 368)) →
      byteArrayRead data i = byteArrayRead a.data i) :
    EwmaImmutableEq (readEwma data) (readEwma a.data) :=
  ewmaImmutableEq_of_bytes (fun off h => same off (by omega) (.inl (by omega)))
    (fun off low high => same off (by omega) (.inl high))
    (fun off low high => same off (by omega) (.inr ⟨low, high⟩))

private theorem past_patch {d : ByteArray} {off i : Nat} {v : UInt64} (size : d.size = 376)
    (inside : i < 376) (out : i < off ∨ off + 8 ≤ i) :
    byteArrayRead (patch d off (u64ToLeBytes v)) i = byteArrayRead d i := by
  rw [HandlerContract.patch_byte (size.symm ▸ inside)]
  have get : byteArrayRead d i = d[i]'(size.symm ▸ inside) := by
    simp [byteArrayRead, size, inside]
  rw [get]
  split
  · have long : (u64ToLeBytes v).length ≤ i - off := by
      rw [show (u64ToLeBytes v).length = 8 from rfl]
      omega
    rw [List.getElem?_eq_none long, Option.getD_none]
  · rfl

private theorem byte_of_word (d : ByteArray) (i : Nat) (low : i < 8) :
    byteArrayRead d i = (byteArrayReadU64 d 0 >>> UInt64.ofNat (8 * i)).toUInt8 := by
  have cases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
  rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    apply UInt8.toBitVec_inj.mp
    apply BitVec.eq_of_getLsbD_eq
    intro j bound
    have over : ∀ (x : UInt8) (n : Nat), 8 ≤ n → x.toNat.testBit n = false := fun x n h =>
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le x.toNat_lt (Nat.pow_le_pow_right (by decide) h))
    have jc : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 := by omega
    rcases jc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals
      simp [byteArrayReadU64, byteArrayReadU32, BitVec.toNat_umod,
        BitVec.getLsbD]
      try simp only [show (256 : Nat) = 2 ^ 8 from rfl, show (4294967296 : Nat) = 2 ^ 32 from rfl,
        show (18446744073709551616 : Nat) = 2 ^ 64 from rfl, Nat.testBit_mod_two_pow,
        Nat.testBit_shiftLeft, Nat.testBit_shiftRight, Nat.testBit_or]
      try simp [over]

/-- The state byte aside, `patchStateWord0` keeps every byte of word 0. -/
private theorem patched_word {d : ByteArray} {st : UInt8} {i : Nat} (size : d.size = 376)
    (low : i < 8) (other : i ≠ 4) :
    byteArrayRead (patch d 0 (u64ToLeBytes (patchStateWord0 (byteArrayReadU64 d 0) st))) i =
      byteArrayRead d i := by
  have word : byteArrayReadU64 (patch d 0 (u64ToLeBytes (patchStateWord0 (byteArrayReadU64 d 0) st))) 0 =
      patchStateWord0 (byteArrayReadU64 d 0) st := Contract.byteArrayReadU64_patch_u64 (by omega)
  have mask : ∀ j < 64, j < 32 ∨ 40 ≤ j → (0xFFFFFF00FFFFFFFF : UInt64).toBitVec.getLsbD j = true := by
    decide
  have kept : ∀ j < 64, j < 32 ∨ 40 ≤ j →
      (patchStateWord0 (byteArrayReadU64 d 0) st).toBitVec.getLsbD j =
        (byteArrayReadU64 d 0).toBitVec.getLsbD j := by
    intro j small out
    unfold patchStateWord0
    have one := mask j small out
    have none : (st.toUInt64 <<< 32).toBitVec.getLsbD j = false := by
      rcases out with h | h
      · simp [UInt64.toBitVec_shiftLeft, h]
      · simp [UInt64.toBitVec_shiftLeft, BitVec.getLsbD_of_ge st.toBitVec (j - 32) (by omega)]
    rw [UInt64.toBitVec_or, BitVec.getLsbD_or, UInt64.toBitVec_and, BitVec.getLsbD_and, one, none,
      Bool.and_true, Bool.or_false]
  rw [byte_of_word _ i low, byte_of_word d i low, word]
  apply UInt8.toBitVec_inj.mp
  apply BitVec.eq_of_getLsbD_eq
  intro j bound
  have shift : (UInt64.ofNat (8 * i)).toNat = 8 * i := by
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
  have small : (8 * i) % 64 = 8 * i := by omega
  have at_ : 8 * i + j < 64 := by omega
  have out : 8 * i + j < 32 ∨ 40 ≤ 8 * i + j := by omega
  simp only [UInt64.toBitVec_toUInt8, BitVec.getLsbD_setWidth, UInt64.toBitVec_shiftRight,
    BitVec.ushiftRight_eq', BitVec.getLsbD_ushiftRight, BitVec.toNat_umod,
    UInt64.toNat_toBitVec, shift]
  rw [show BitVec.toNat (64 : BitVec 64) = 64 from rfl, small, kept _ at_ out]

/-- A crank keeps the fields fixed at Init and the settle price, and sets the state byte. -/
theorem crank_keeps {a : ChainAcct} {slot mark live : UInt64} {st : UInt8} (size : a.data.size = 376) :
    let data := afterWrites a (Writes.nil
      |>.put EwoOff.lastCrankSlot slot |>.put EwoOff.ewmaPrice mark |>.put EwoOff.lastLivePrice live
      |>.put 0 (patchStateWord0 (byteArrayReadU64 a.data 0) st)).words
    EwmaImmutableEq (readEwma data) (readEwma a.data) := by
  intro data
  have shape : data =
      patch (patch (patch (patch a.data 0 (u64ToLeBytes (patchStateWord0 (byteArrayReadU64 a.data 0) st)))
        368 (u64ToLeBytes live)) 336 (u64ToLeBytes mark)) 352 (u64ToLeBytes slot) := by
    simp only [data, afterWrites, Writes.put, Writes.nil, Contract.words, Contract.apply, ↓reduceIte]
    rfl
  refine keeps fun i other where_ => ?_
  have inside : i < 376 := by omega
  rw [shape, past_patch (by simp only [HandlerContract.patch_size, size]) inside (by omega),
    past_patch (by simp only [HandlerContract.patch_size, size]) inside (by omega),
    past_patch (by simp only [HandlerContract.patch_size, size]) inside (by omega)]
  by_cases low : i < 8
  · exact patched_word size low other
  · exact past_patch size inside (by omega)

/-- A settlement keeps the fields fixed at Init. -/
theorem settle_keeps {a : ChainAcct} {price : UInt64} {st : UInt8} (size : a.data.size = 376) :
    let data := afterWrites a (Writes.nil
      |>.put EwoOff.settledPrice price |>.put 0 (patchStateWord0 (byteArrayReadU64 a.data 0) st)).words
    EwmaImmutableEq (readEwma data) (readEwma a.data) := by
  intro data
  have shape : data =
      patch (patch a.data 0 (u64ToLeBytes (patchStateWord0 (byteArrayReadU64 a.data 0) st)))
        344 (u64ToLeBytes price) := by
    simp only [data, afterWrites, Writes.put, Writes.nil, Contract.words, Contract.apply, ↓reduceIte]
    rfl
  refine keeps fun i other where_ => ?_
  have inside : i < 376 := by omega
  rw [shape, past_patch (by simp only [HandlerContract.patch_size, size]) inside (by omega)]
  by_cases low : i < 8
  · exact patched_word size low other
  · exact past_patch size inside (by omega)

/-- An account that is owned by a program and has the size of a config existed before. -/
private theorem existed {c : Chain} {k : Pubkey} (size : (c.acctOrEmpty k).data.size = 376) :
    c.accts k = some (c.acctOrEmpty k) := by
  cases get : c.accts k with
  | some a => simp [Chain.acctOrEmpty, get]
  | none =>
    rw [show (c.acctOrEmpty k).data.size = 0 by simp [Chain.acctOrEmpty, get]] at size
    cases size

/-- After a transaction in which the instruction wrote at most `target` and accounts in `passed`,
every other account is as before. -/
private theorem others_kept {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey} {post : SvmState}
    {k : Pubkey} (live : EwmaLive c ms)
    (kept : ∀ a, c.accts k = some a → (commitIx c ms sg post).accts k = some a)
    (empty : (commitIx c ms sg post).acctOrEmpty k = c.acctOrEmpty k) :
    (commitTx c ms sg post).accts k = c.accts k := by
  rcases commitTx_accts_cases c ms sg post k with same | ⟨_, _, _, writable, _⟩
  · exact same
  have alive := live k writable
  rw [commitTx_at alive]
  cases found : c.accts k with
  | some a => simp [kept a found, beq_false_of_ne (alive a found)]
  | none =>
    cases after : (commitIx c ms sg post).accts k with
    | none => rfl
    | some b =>
      simp only [Chain.acctOrEmpty, after, found] at empty
      subst empty
      rfl

/-- The written config, after the transaction. -/
private theorem config_after {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey} {post : SvmState}
    {k : Pubkey} {a : ChainAcct} {data : ByteArray} (live : EwmaLive c ms) (get : c.accts k = some a)
    (written : (commitIx c ms sg post).accts k = some { a with data := data })
    (fixed : EwmaImmutableEq (readEwma data) (readEwma a.data)) :
    ∃ a', (commitTx c ms sg post).accts k = some a' ∧
      EwmaImmutableEq (readEwma a'.data) (readEwma a.data) := by
  rcases commitTx_accts_cases c ms sg post k with same | ⟨_, _, _, writable, _⟩
  · refine ⟨a, same.trans get, ?_⟩
    unfold EwmaImmutableEq
    simp only [and_self]
  have nonzero := live k writable a get
  refine ⟨{ a with data := data }, ?_, fixed⟩
  rw [commitTx_at (live k writable), written]
  simp [beq_false_of_ne nonzero]

/-- **One crank or settlement, after its transaction.** The first account is the config and keeps the
fields fixed at Init. Only it and, under a crank, the second account can differ. -/
theorem ewmaPost_of_ran {c : Chain} {pid : Pubkey} {ms : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {post : SvmState} {calls : List CpiCall} (bounds : AgaveTxBounds c ms sg ix)
    (ran : RanCalling dispatch c ms sg ix pid (commitIx c ms sg post) calls) (live : EwmaLive c ms)
    (op : byteArrayRead ix 0 = 1 ∨ byteArrayRead ix 0 = 2) :
    ∃ cfg rest, ms = cfg :: rest ∧
      (∃ a', (commitTx c ms sg post).accts cfg.key = some a' ∧
        EwmaImmutableEq (readEwma a'.data) (readEwma (c.acctOrEmpty cfg.key).data)) ∧
      (∀ k, k ≠ cfg.key → (byteArrayRead ix 0 = 1 → ∀ m, ms[1]? = some m → k ≠ m.key) →
        (commitTx c ms sg post).accts k = c.accts k) := by
  rcases op with one | two
  · have crank : ∀ (kind st : UInt8) (quoted), Audit.EwmaCrankProgram.CrankOfKind kind st quoted →
        byteArrayRead ix 1 = kind → ∃ cfg rest, ms = cfg :: rest ∧
          (∃ a', (commitTx c ms sg post).accts cfg.key = some a' ∧
            EwmaImmutableEq (readEwma a'.data) (readEwma (c.acctOrEmpty cfg.key).data)) ∧
          (∀ k, k ≠ cfg.key → (byteArrayRead ix 0 = 1 → ∀ m, ms[1]? = some m → k ≠ m.key) →
            (commitTx c ms sg post).accts k = c.accts k) := by
      intro kind st quoted sentence is
      obtain ⟨x, saw, rest⟩ := sentence c _ ms sg ix pid calls bounds ran one is
      obtain ⟨_, _, size, magic, _, _, _, _, _, mktMagic, _, _, _, _, _, _, _, wrote⟩ := rest
      have keys := saw.keys
      rcases ms with _ | ⟨cfg, _ | ⟨mkt, more⟩⟩
      · simp at keys
      · simp at keys
      simp only [List.take_succ_cons, List.map_cons, List.ofFn_succ, List.cons.injEq] at keys
      obtain ⟨k0, k1, _⟩ := keys
      have k1' : mkt.key = x.key 1 := k1
      rw [saw.acct 0, ← k0] at size magic wrote
      rw [saw.acct 1] at mktMagic
      have long : (c.acctOrEmpty cfg.key).data.size = 376 := by
        have h := congrArg UInt64.toNat size
        rw [UInt64.toNat_ofNat'] at h
        have small := bounds.2.1 cfg (List.mem_cons_self ..)
        have bound : (c.acctOrEmpty cfg.key).data.size < 2 ^ 64 := by omega
        rwa [Nat.mod_eq_of_lt bound] at h
      have get := existed long
      have apart : cfg.key ∉ [x.key 1] := by
        intro m
        rw [List.mem_singleton] at m
        rw [← m, show MktOff.magic.toNat = 0 from rfl] at mktMagic
        rw [show EwoOff.magic.toNat = 0 from rfl] at magic
        rw [magic] at mktMagic
        exact absurd mktMagic (by decide)
      have written := wrote.written _ (List.mem_singleton.mpr rfl) apart _ get
      refine ⟨cfg, _, rfl, config_after live get written (crank_keeps long), fun k other away => ?_⟩
      have notMkt : k ∉ [x.key 1] := by
        rw [List.mem_singleton, ← k1']
        exact away one mkt rfl
      exact others_kept live (fun a found => wrote.kept k a found (by simpa using other) notMkt)
        (wrote.others k (by simpa using other) notMkt)
    rcases (EwmaCrankProgram.onlyKinds c _ ms sg ix pid calls bounds ran one).2 with k | k | k | k | k
    · exact crank _ _ _ EwmaCrankProgram.custom k
    · exact crank _ _ _ EwmaCrankProgram.pyth k
    · exact crank _ _ _ EwmaCrankProgram.chainlink k
    · exact crank _ _ _ EwmaCrankProgram.switchboard k
    · exact crank _ _ _ EwmaCrankProgram.settling k
  · have settle : ∀ (kind : UInt8) (quoted), Audit.EwmaSettle.SettleOfKind kind quoted →
        byteArrayRead ix 1 = kind → ∃ cfg rest, ms = cfg :: rest ∧
          (∃ a', (commitTx c ms sg post).accts cfg.key = some a' ∧
            EwmaImmutableEq (readEwma a'.data) (readEwma (c.acctOrEmpty cfg.key).data)) ∧
          (∀ k, k ≠ cfg.key → (byteArrayRead ix 0 = 1 → ∀ m, ms[1]? = some m → k ≠ m.key) →
            (commitTx c ms sg post).accts k = c.accts k) := by
      intro kind quoted sentence is
      obtain ⟨x, saw, rest⟩ := sentence c _ ms sg ix pid calls bounds ran two is
      obtain ⟨_, size, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, wrote⟩ := rest
      have keys := saw.keys
      rcases ms with _ | ⟨cfg, more⟩
      · simp at keys
      simp only [List.take_succ_cons, List.map_cons, List.ofFn_succ, List.cons.injEq] at keys
      obtain ⟨k0, _⟩ := keys
      rw [saw.acct 0, ← k0] at size wrote
      have long : (c.acctOrEmpty cfg.key).data.size = 376 := by
        have h := congrArg UInt64.toNat size
        rw [UInt64.toNat_ofNat'] at h
        have small := bounds.2.1 cfg (List.mem_cons_self ..)
        have bound : (c.acctOrEmpty cfg.key).data.size < 2 ^ 64 := by omega
        rwa [Nat.mod_eq_of_lt bound] at h
      have get := existed long
      have written := wrote.written _ (List.mem_singleton.mpr rfl) _ get
      refine ⟨cfg, _, rfl, config_after live get written (settle_keeps long), fun k other _ => ?_⟩
      exact others_kept live (fun a found => wrote.kept k a found (by simpa using other))
        (wrote.others k (by simpa using other))
    rcases (EwmaSettle.onlyKinds c _ ms sg ix pid calls bounds ran two).2 with k | k | k | k
    · exact settle _ _ EwmaSettle.custom k
    · exact settle _ _ EwmaSettle.pyth k
    · exact settle _ _ EwmaSettle.chainlink k
    · exact settle _ _ EwmaSettle.switchboard k

end Percolator.Oracles.Proofs
