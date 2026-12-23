import Percolator.Core.Audit.AdminAndOracle
import Percolator.Core.Proofs.SaneStep
import Percolator.Core.Proofs.Words

/-! # UpdateOracle (Core Op 4) keeps what is always true in a DEX

The run of the call is taken from the refinement statement of the handler (the first half of
`UpdateOracleAuthAndBudget`), which is a hypothesis here. -/
namespace Percolator.Core.Proofs.SaneOracle
open LeanSVM LeanSVM.Verify LeanSVM.Verify.ConstructiveChainAuto
open Percolator Percolator.Core Percolator.Core.Impl Percolator.Core.Audit
open Percolator.Core.Audit.Positions

theorem capped : ∀ (a p e : UInt64), (DslArith.mulDivCeil a p POS_SCALE >>= fun q => Query.Scalar.require (decide
    (q ≤ MAX_MKT_NOTIONAL)) e).eval = .ok () → a.toNat * p.toNat ≤ MAX_MKT_NOTIONAL.toNat * POS_SCALE.toNat := by
  intro a p e h
  obtain ⟨q, hq, hr⟩ := Query.Scalar.eval_ok_bind.mp h
  rw [Query.Scalar.eval_ok_require, decide_eq_true_eq] at hr
  have := (DslArith.mulDivCeil_exact hq).2.2.2.1
  exact Nat.le_trans this (Nat.mul_le_mul_right _ (UInt64.le_iff_toNat_le.mp hr))

theorem capped2 : ∀ (a p e : UInt64), (DslBranch.condScalar (decide (a > 0)) (DslArith.mulDivCeil a p POS_SCALE >>=
    fun q => Query.Scalar.require (decide (q ≤ MAX_MKT_NOTIONAL)) e) (Query.Scalar.pure ())).eval = .ok () →
    a.toNat * p.toNat ≤ MAX_MKT_NOTIONAL.toNat * POS_SCALE.toNat := by
  intro a p e h
  by_cases z : a > 0
  · simp only [DslBranch.condScalar, z, decide_true, ite_true] at h
    exact capped _ _ _ h
  · have : a = 0 := UInt64.le_antisymm (UInt64.not_lt.mp z) UInt64.zero_le
    subst this; simp

theorem umax : ∀ (a b : UInt64), (if a > b then a else b).toNat = max a.toNat b.toNat := by
  intro a b
  grind

theorem app : ∀ (k : Pubkey) (db : HandlerContract.AccountDb) (ws : HandlerContract.Contract.Words),
    (HandlerContract.Contract.words k ws).apply db k = { db k with data := Proofs.Words.put (db k).data ws } := by
  intro k
  intro db
  intro ws
  induction ws generalizing db with
  | nil => rfl
  | cons w ws ih =>
    refine (ih _).trans ?_
    simp [HandlerContract.Contract.apply, Proofs.Words.put]

/-- What a successful call does to the market: five words, and what it checked about the new price and average. -/
theorem updateOracle_market (R : RefinesEv IxOp.updateOracle updateOracleHandler Chain.slot)
    (c : Chain) (pid : Pubkey) (mkt oracleAuth : TxAccMeta) (rest : List TxAccMeta) (sg : List Pubkey)
    (ix : ByteArray) (S : LocalTxSetup c (mkt :: oracleAuth :: rest) sg ix pid)
    (live : Live c (mkt :: oracleAuth :: rest)) (pos : 0 < ix.size) (op : byteArrayRead ix 0 = IxOp.updateOracle)
    (ok : coreOk c pid (mkt :: oracleAuth :: rest) sg ix = true) :
    let m := marketRec c mkt.key
    let price := byteArrayReadU64 ix 1
    ∃ kL kS, marketRec (runCore c pid (mkt :: oracleAuth :: rest) sg ix) mkt.key =
        { m with kLong := kL, kShort := kS, markPrice := price, lastOracleSlot := c.slot,
                 premiumEwma := oraclePremiumPure (m.oiLong == 0 && m.oiShort == 0 && m.rawBasisLong == 0 &&
                   m.rawBasisShort == 0) m.fundingCfg (c.slot - m.lastOracleSlot) m.premiumEwma } ∧
      0 < price ∧ price ≤ MAX_PRICE ∧
      max m.oiLong.toNat m.oiShort.toNat * price.toNat ≤ MAX_MKT_NOTIONAL.toNat * POS_SCALE.toNat := by
  intro m
  intro price
  obtain ⟨enabled, now⟩ := R c pid _ sg ix (by simp) (by simp) S pos op
  rw [ok] at enabled now
  have en := enabled.mp rfl
  dsimp only [DslEvent.VerifiedHandlerEv.model, DslEvent.UpdateEv.model] at en now
  cases run : updateOracleHandler.toUpdateEv.eval (Query.inputs c (mkt :: oracleAuth :: rest) sg ix pid
      (VerifiedHandler.prefixIndex 2 (by simp))) c.slot with
  | error e => simp [DslEvent.UpdateEv.evalWords, run, Query.Update.contract, HandlerContract.Contract.Enabled]
      at en
  | ok out => ?_
  simp [DslEvent.UpdateEv.evalWords, run, Query.Update.contract] at en now
  obtain ⟨_, a, rd, b, cm, fs, _⟩ := (DslEvent.UpdateEv.eval_ok_iff _ _ _ out.1 out.2).mp run
  simp only [DslEvent.VerifiedHandlerEv.toUpdateEv, updateOracleHandler] at rd cm fs
  open LeanSVM.Verify.Query in svm_query_ok [VerifiedHandler.guardedRead, Query.pure] at rd
  obtain ⟨_, _, _, _, _, ha⟩ := rd
  subst ha
  open LeanSVM.Verify.Query in svm_query_ok [oracleCompute] at cm
  obtain ⟨-, price, c1, max, rest⟩ := cm
  rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at price
  obtain ⟨h, h1⟩ := price
  rename_i rest1 h2 h3 h4 h5 h6 h7 h8
  have n := capped2 _ _ _ max
  refine ⟨b.1, b.2.1, ?_, h, h1, ?_⟩
  · have acc : (runCore c pid (mkt :: oracleAuth :: rest1) sg ix).acctOrEmpty mkt.key = { c.acctOrEmpty mkt.key
      with data := Words.put (c.acctOrEmpty mkt.key).data out.1 } := ?_
    · rw [marketRec, acc, show m = Market.readBytes (c.acctOrEmpty mkt.key).data from rfl, ← fs]
      simp only [LeanSVM.Writes.put, LeanSVM.Writes.nil, Market.readBytes]
      have big : (c.acctOrEmpty mkt.key).data.size = Market.size.toNat := ?_
      simp (config := {decide := true}) [Proofs.Words.u32_other, Proofs.Words.u16_other, Proofs.Words.byte_other,
          Proofs.Words.key_other, Proofs.Words.u64_other, Proofs.Words.u64_put, Proofs.Words.Clear,
          Proofs.Words.last, big, Market.size]
      · obtain ⟨x, ⟨h9, ⟨x1, ⟨h10, ⟨x2, ⟨h11, ⟨x3, ⟨h12, ⟨x4, ⟨h13, rfl⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩ := rest
        constructor
        · rfl
        · rfl
      · have small := S.bounds.2.1 mkt List.mem_cons_self
        have z : UInt64.ofNat (c.acctOrEmpty mkt.key).data.size = Market.size := h5
        rw [← z, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.le_add_right _ _) small)]
    · apply TxCommitAuto.acctOrEmpty_eq
      rw [now, HandlerContract.Contract.commit]
      rw [← fs] at en ⊢
      simp only [LeanSVM.Writes.put, LeanSVM.Writes.nil, HandlerContract.Contract.words,
          HandlerContract.Contract.Enabled] at en
      have w : metaIsWritable (mkt :: oracleAuth :: rest1) mkt.key = true := en.1.1
      have lam : (c.acctOrEmpty mkt.key).lamports ≠ 0 := ?_
      rw [if_pos w, if_neg]
      · exact congrArg some (app _ _ _)
      · rw [HandlerContract.Contract.words_lamports]
        simpa using lam
      · cases hk : c.accts mkt.key with
        | none =>
          have sz := en.1.2.2
          simp [Chain.acctOrEmpty, Query.inputs, VerifiedHandler.prefixIndex,
              DslEvent.VerifiedHandlerEv.toUpdateEv, updateOracleHandler, hk, Market.lastOracleSlotOff,
              u64ToLeBytes] at sz
        | some a => simpa [Chain.acctOrEmpty, hk] using live mkt.key w a hk
  · exact (umax _ _) ▸ n

theorem shrink : ∀ (x n dt : UInt64), x.toNat ≤ 10 ^ 6 → n.toNat ≤ 65535 → dt < n → (x * (n - dt) / n).toNat ≤
    x.toNat := by
  intro x n dt hx hn hdt
  have le : (n - dt).toNat ≤ n.toNat := by rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_of_lt hdt)]; omega
  have prod : x.toNat * (n - dt).toNat ≤ x.toNat * n.toNat := Nat.mul_le_mul_left _ le
  have small : x.toNat * n.toNat ≤ 10 ^ 6 * 65535 := Nat.mul_le_mul hx hn
  rw [UInt64.toNat_div, UInt64.toNat_mul, Nat.mod_eq_of_lt (by omega)]
  exact Nat.div_le_of_le_mul (by rw [Nat.mul_comm n.toNat]; exact prod)

theorem band : ∀ (e : Bool) (cfg dt s : UInt64), PREM_ZERO.toNat ≤ s.toNat + 10 ^ 6 → s.toNat ≤ PREM_ZERO.toNat +
    10 ^ 6 → PREM_ZERO.toNat ≤ (oraclePremiumPure e cfg dt s).toNat + 10 ^ 6 ∧ (oraclePremiumPure e cfg dt s).toNat
    ≤ PREM_ZERO.toNat + 10 ^ 6 := by
  intro e
  intro cfg
  intro dt
  intro s
  intro h
  intro h1
  constructor
  · unfold oraclePremiumPure; dsimp only; repeat' split
    · omega
    · assumption
    · omega
    · have P : PREM_ZERO.toNat = 4611686018427387904 := rfl
      have n16 : (cfg >>> 48 &&& 65535).toNat ≤ 65535 := by rw [UInt64.toNat_and]; exact Nat.and_le_right
      rename_i z ge
      have lt : dt < cfg >>> 48 &&& 65535 := UInt64.not_le.mp (fun c => z (by simp [c]))
      have x : (s - PREM_ZERO).toNat = s.toNat - PREM_ZERO.toNat := UInt64.toNat_sub_of_le _ _ ge
      have q := shrink (s - PREM_ZERO) _ dt (by omega) n16 lt
      have ge' := UInt64.le_iff_toNat_le.mp ge
      rw [UInt64.toNat_add, Nat.mod_eq_of_lt (by omega)]; omega
    · have P : PREM_ZERO.toNat = 4611686018427387904 := rfl
      have n16 : (cfg >>> 48 &&& 65535).toNat ≤ 65535 := by rw [UInt64.toNat_and]; exact Nat.and_le_right
      rename_i z ge
      have lt : dt < cfg >>> 48 &&& 65535 := UInt64.not_le.mp (fun c => z (by simp [c]))
      have le : s ≤ PREM_ZERO := UInt64.le_of_lt (UInt64.not_le.mp ge)
      have x : (PREM_ZERO - s).toNat = PREM_ZERO.toNat - s.toNat := UInt64.toNat_sub_of_le _ _ le
      have q := shrink (PREM_ZERO - s) _ dt (by omega) n16 lt
      have le' := UInt64.le_iff_toNat_le.mp le
      rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega))]; omega
  · unfold oraclePremiumPure; dsimp only; repeat' split
    · omega
    · assumption
    · omega
    · have P : PREM_ZERO.toNat = 4611686018427387904 := rfl
      have n16 : (cfg >>> 48 &&& 65535).toNat ≤ 65535 := by rw [UInt64.toNat_and]; exact Nat.and_le_right
      rename_i z ge
      have lt : dt < cfg >>> 48 &&& 65535 := UInt64.not_le.mp (fun c => z (by simp [c]))
      have x : (s - PREM_ZERO).toNat = s.toNat - PREM_ZERO.toNat := UInt64.toNat_sub_of_le _ _ ge
      have q := shrink (s - PREM_ZERO) _ dt (by omega) n16 lt
      have ge' := UInt64.le_iff_toNat_le.mp ge
      rw [UInt64.toNat_add, Nat.mod_eq_of_lt (by omega)]; omega
    · have P : PREM_ZERO.toNat = 4611686018427387904 := rfl
      have n16 : (cfg >>> 48 &&& 65535).toNat ≤ 65535 := by rw [UInt64.toNat_and]; exact Nat.and_le_right
      rename_i z ge
      have lt : dt < cfg >>> 48 &&& 65535 := UInt64.not_le.mp (fun c => z (by simp [c]))
      have le : s ≤ PREM_ZERO := UInt64.le_of_lt (UInt64.not_le.mp ge)
      have x : (PREM_ZERO - s).toNat = PREM_ZERO.toNat - s.toNat := UInt64.toNat_sub_of_le _ _ le
      have q := shrink (PREM_ZERO - s) _ dt (by omega) n16 lt
      have le' := UInt64.le_iff_toNat_le.mp le
      rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega))]; omega

/-- The market that the call writes is within the program's limits afterwards. -/
theorem updateOracle_keeps_limits (R : RefinesEv IxOp.updateOracle updateOracleHandler Chain.slot)
    (c : Chain) (pid : Pubkey) (mkt oracleAuth : TxAccMeta) (rest : List TxAccMeta) (sg : List Pubkey)
    (ix : ByteArray) (S : LocalTxSetup c (mkt :: oracleAuth :: rest) sg ix pid)
    (live : Live c (mkt :: oracleAuth :: rest)) (pos : 0 < ix.size) (op : byteArrayRead ix 0 = IxOp.updateOracle)
    (ok : coreOk c pid (mkt :: oracleAuth :: rest) sg ix = true) (before : Limits (marketRec c mkt.key)) :
    Limits (marketRec (runCore c pid (mkt :: oracleAuth :: rest) sg ix) mkt.key) := by
  obtain ⟨kL, kS, now, up, cap, notional⟩ := updateOracle_market R _ _ _ _ _ _ _ S live pos op ok
  rw [now]
  unfold Limits
  constructor
  · intro h
    exact before.1 h
  · obtain ⟨-, a, b, c1, d1, e, f, -, g1, g2, g3, g4, g5, g6, -, -, lo, hi⟩ := before
    refine ⟨a, b, c1, d1, e, f, notional, g1, g2, g3, g4, g5, g6, up, cap, ?_⟩
    apply Percolator.Core.Proofs.SaneOracle.band <;> first | assumption | omega

end Percolator.Core.Proofs.SaneOracle
