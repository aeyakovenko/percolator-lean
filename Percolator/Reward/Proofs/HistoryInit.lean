import LeanSVM.Verify.DslCalleeCompRouterInv
import Percolator.Reward.Proofs.HistoryInv

/-!
# Percolator.Reward.Proofs.HistoryInit

`InitReward` in a history: the only op that makes a config, and it records another program than this one as Core.
-/
set_option autoImplicit false

namespace Percolator.Reward.Proofs.History

open LeanSVM LeanSVM.Verify LeanSVM.Verify.ConstructiveChainAuto
open Percolator Percolator.RewardModule Percolator.Reward.Audit.History
open Percolator.Reward.Audit.InitReward LeanSVM.Verify.DslCalleeCompRouterInv

/-- No account of the program looks like a DEX of Core, and no config of it names it as its Core. -/
def Inv (pid : Pubkey) (c : Chain) : Prop :=
  ∀ k, NoDex c pid k ∧ (Looks c pid k → (rewardAt c k).percProg ≠ pid)

theorem read_middle (pre mid post : List UInt8) (i : Nat) (hi : i < mid.length) :
    byteArrayRead ⟨(pre ++ mid ++ post).toArray⟩ (pre.length + i) = mid[i] := by
  have size : (⟨(pre ++ mid ++ post).toArray⟩ : ByteArray).size = pre.length + mid.length + post.length := by
    change (pre ++ mid ++ post).length = _
    rw [List.length_append, List.length_append]
  unfold byteArrayRead
  rw [dite_eq_left (by omega)]
  change (pre ++ mid ++ post)[pre.length + i]'(by
    rw [List.length_append, List.length_append]
    omega) = _
  rw [List.getElem_append_left (by
    rw [List.length_append]
    omega), List.getElem_append_right (by omega)]
  congr 1
  omega

theorem readPubkey_middle (pre post : List UInt8) (p : Pubkey) :
    byteArrayReadPubkey ⟨(pre ++ pubkeyToBytes p ++ post).toArray⟩ pre.length = p := by
  have length : (pubkeyToBytes p).length = 32 := rfl
  have word : ∀ (j : Nat) (v : UInt64) (hj : j + 8 ≤ 32),
      (∀ k (hk : k < 8), (pubkeyToBytes p)[j + k]'(by omega) = u64Byte v k) →
      byteArrayReadU64 ⟨(pre ++ pubkeyToBytes p ++ post).toArray⟩ (pre.length + j) = v := by
    intro j v hj bytes
    refine DslCalleeCompRouterInv.byteArrayReadU64_of_word fun k hk => ?_
    rw [Nat.add_assoc, read_middle _ _ _ _ (by omega)]
    exact bytes k hk
  have each : ∀ k < 8, k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 := fun k hk => by omega
  obtain ⟨w0, w1, w2, w3⟩ := p
  have first := word 0 w0 (by decide) fun k hk => by
    rcases each k hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals rfl
  have second := word 8 w1 (by decide) fun k hk => by
    rcases each k hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals rfl
  have third := word 16 w2 (by decide) fun k hk => by
    rcases each k hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals rfl
  have fourth := word 24 w3 (by decide) fun k hk => by
    rcases each k hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals rfl
  rw [Nat.add_zero] at first
  unfold byteArrayReadPubkey
  rw [first, second, third, fourth]

/-- The Core that the record names is the one that `InitReward` wrote. -/
theorem percProg_record (bump q t : UInt8) (core dex market quoteMint quoteVault targetMint targetEscrow token : Pubkey)
    (epochSlots minBatch rate marketId : UInt64) :
    byteArrayReadPubkey ⟨(Audit.InitReward.record bump q t core dex market quoteMint quoteVault targetMint targetEscrow
      token epochSlots minBatch rate marketId).toArray⟩ 8 = core := by
  unfold Audit.InitReward.record
  simp only [List.append_assoc (_ ++ pubkeyToBytes core)]
  exact readPubkey_middle (u32ToLeBytes MAGIC_REWARD ++ [bump, 0, q, t]) _ core

theorem record_head (bump q t : UInt8) (core dex market quoteMint quoteVault targetMint targetEscrow token : Pubkey)
    (epochSlots minBatch rate marketId : UInt64) :
    let data : ByteArray := ⟨(Audit.InitReward.record bump q t core dex market quoteMint quoteVault targetMint
      targetEscrow token epochSlots minBatch rate marketId).toArray⟩
    data.size = Reward.Rec.Reward.size.toNat ∧ byteArrayReadU32 data 0 = Reward.Rec.Reward.marker := by
  intro data
  have l32 : ∀ v : UInt32, (u32ToLeBytes v).length = 4 := fun _ => rfl
  have l64 : ∀ v : UInt64, (u64ToLeBytes v).length = 8 := fun _ => rfl
  have lpk : ∀ p : Pubkey, (pubkeyToBytes p).length = 32 := fun _ => rfl
  obtain ⟨rest, split, long⟩ : ∃ rest, Audit.InitReward.record bump q t core dex market quoteMint quoteVault targetMint
      targetEscrow token epochSlots minBatch rate marketId = u32ToLeBytes MAGIC_REWARD ++ rest ∧ rest.length = 404 := by
    unfold Audit.InitReward.record
    simp only [List.append_assoc]
    refine ⟨_, rfl, ?_⟩
    simp only [List.length_append, List.length_cons, List.length_nil, l64, lpk]
  have is : data = ⟨(u32ToLeBytes MAGIC_REWARD ++ rest).toArray⟩ := by
    change (⟨(Audit.InitReward.record _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).toArray⟩ : ByteArray) = _
    rw [split]
  have size : data.size = 408 := by
    rw [is]
    change (u32ToLeBytes MAGIC_REWARD ++ rest).length = 408
    rw [List.length_append, long, l32]
  refine ⟨size, ?_⟩
  have at_ : ∀ i (h : i < 4), byteArrayRead data i = (u32ToLeBytes MAGIC_REWARD)[i]'h := fun i h => by
    rw [is]
    have := read_middle [] (u32ToLeBytes MAGIC_REWARD) rest i h
    simpa using this
  unfold byteArrayReadU32
  rw [at_ 0 (by decide), at_ (0 + 1) (by decide), at_ (0 + 2) (by decide), at_ (0 + 3) (by decide)]
  decide

theorem init_fine (d : Call) (ok : d.ok) (inv : Inv d.pid d.c) (k : Pubkey) : Fine d.pid d.c d.committed k := by
  have only := InitReward.nothingElseChanges d ok
  by_cases is : k = d.config.key
  case neg => exact fine_same (only.2.1 k (by simpa using is))
  subst is
  have once := InitReward.setUpOnce d ok
  have market := InitReward.marketPaysThisReward d ok
  have other : d.core.key ≠ d.pid := fun self =>
    (inv d.dex.key).1 (market.1.trans self) market.2.2.1
  obtain ⟨bump, -, bytes⟩ := InitReward.configRecords d ok
  have live : (d.c.acctOrEmpty d.config.key).lamports ≠ 0 := by
    obtain ⟨a, r⟩ := InitReward.ran d ok
    exact (r.sat _ (List.mem_cons_self ..)).lamports rfl
  have committed : d.committed.acctOrEmpty d.config.key =
      { d.c.acctOrEmpty d.config.key with data := d.config.committed.data } := only.1
  have lamports : (d.committed.acctOrEmpty d.config.key).lamports ≠ 0 := by
    rw [committed]
    exact live
  have owner : (d.committed.acctOrEmpty d.config.key).owner = d.pid := by
    rw [committed]
    exact once.2.2.1
  have run : d.after = LeanSVM.Verify.removeEmptied d.c d.committed := by
    obtain ⟨post, run⟩ := ok
    unfold Attempt.after
    rw [run]
  have now : d.config.after = (d.committed.acctOrEmpty d.config.key).data := by
    change (d.after.acctOrEmpty d.config.key).data = _
    rw [run]
    unfold Chain.acctOrEmpty at lamports
    unfold Chain.acctOrEmpty LeanSVM.Verify.removeEmptied
    cases get : d.committed.accts d.config.key with
    | none =>
      rw [get] at lamports
      exact absurd rfl lamports
    | some a =>
      rw [get] at lamports
      simp only [get, show a.lamports ≠ 0 from lamports, false_and, ↓reduceIte]
  have data : (d.committed.acctOrEmpty d.config.key).data =
      ⟨(Audit.InitReward.record bump (decimals d.quoteMint.old) (decimals d.targetMint.old) d.core.key d.dex.key
        d.market.key d.quoteMint.key d.quoteVault.key d.targetMint.key d.targetEscrow.key d.token.key d.epochSlots
        d.minBatch d.rate d.market.before.marketId).toArray⟩ := by
    rw [← now]
    apply ByteArray.ext
    rw [← bytes, Array.toArray_toList]
  have size : (d.committed.acctOrEmpty d.config.key).data.size = Reward.Rec.Reward.size.toNat := by
    rw [data]
    exact (record_head ..).1
  have marker : byteArrayReadU32 (d.committed.acctOrEmpty d.config.key).data 0 = Reward.Rec.Reward.marker := by
    rw [data]
    exact (record_head ..).2
  have core : (rewardAt d.committed d.config.key).percProg = d.core.key := by
    have field : ∀ b : ByteArray, (Reward.Rec.Reward.readBytes b).percProg = byteArrayReadPubkey b 8 := fun _ => rfl
    unfold rewardAt
    rw [field, data, percProg_record]
  exact fine_new once.2.2.2.2 ⟨lamports, owner, size, marker⟩ (core ▸ other)

end Percolator.Reward.Proofs.History
