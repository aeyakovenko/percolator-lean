import Percolator.Core.Proofs.PayInRuns
import Percolator.Insurance.Proofs.DepositArrives

/-!
Op 1 `Deposit`, sentence 1b: if Core would pay and a call that would succeed does succeed (`AnswersIfRuns`), an
allowed deposit succeeds. That the payment would succeed is Core's own promise (`PayIn.runs`).
-/
set_option autoImplicit false

namespace Percolator.Insurance.Proofs.DepositSucceeds

open LeanSVM LeanSVM.Verify LeanSVM.Verify.ConstructiveChainAuto
open Percolator Percolator.InsuranceModule Percolator.InsuranceModule.Rec Percolator.Insurance.Audit
open Percolator.Core.Audit.PayIn (Call)
open DepositArrives DepositPromises WithdrawArrives
open Percolator.Core.Audit.Payment (TokenProgramAllowed)

theorem coreAccepts (d : Audit.Deposit) (may : d.Allowed) (would : d.CoreWouldPay) (answers : d.CoreAnswers) :
    d.CoreAccepts := by
  obtain ⟨⟨count, _, distinct, signed, _, _, ⟨_, _, _, _, _, apart⟩, ⟨_, _, _, mktW, srcW, vaultW⟩, token⟩,
    ⟨_, _, active, _⟩, minted, _⟩ := may
  obtain ⟨dexRec, mktRec, sameDex, atVault, atMint, srcLives, vaultLives, room, ready, plain, other, sizes⟩ := would
  refine ⟨plain, fun c₁ others same => ?_⟩
  have different (i j : Fin 10) (ne : i ≠ j) : d.key i ≠ d.key j := d.apart_of_distinct count distinct ne
  have kept (i : Fin 10) (ne : i ≠ 0 ∧ i ≠ 1) : c₁.acctOrEmpty (d.key i) = d.c.acctOrEmpty (d.key i) :=
    others _ (different _ _ ne.1) (different _ _ ne.2)
  let ix : ByteArray := ⟨d.request.toArray⟩
  have data : ix.data.toList = d.request := by simp [ix]
  have code : d.request = (goalOf d.kind).op :: u64ToLeBytes (byteArrayReadU64 d.ix 1) := by
    unfold Audit.Deposit.request Audit.Deposit.kind
    split
    all_goals rfl
  obtain ⟨amount, nonEmpty, opcode⟩ := askedIs (data.trans code)
  have long : ix.size = 9 := by
    change d.request.toArray.size = 9
    rw [List.size_toArray, code]
    rfl
  have small : ∀ m ∈ metasOf d.asked, (c₁.acctOrEmpty m.key).data.size ≤ MAX_PERMITTED_DATA_LENGTH := by
    intro m member
    obtain ⟨a, listed, rfl⟩ := List.mem_map.mp member
    exact (same a.1).2.symm ▸ sizes a listed
  have keys : ((metasOf d.asked).map TxAccMeta.key).Nodup := by
    change [d.key 3, d.key 4, d.key 2, d.key 5, d.key 6, d.key 7, d.key 8].Nodup
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, not_false_eq_true,
      List.nodup_nil, and_true]
    refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩
    all_goals exact different _ _ (by decide)
  have packet : ix.size ≤ PACKET_DATA_SIZE := by
    rw [long]
    decide
  have few : (metasOf d.asked).length ≤ MAX_TX_ACCOUNTS := by
    change 7 ≤ MAX_TX_ACCOUNTS
    decide
  let core : Call (goalOf d.kind) :=
    { c := c₁
      pid := d.core.key
      sg := [d.owner.key]
      ix := ix
      metas := metasOf d.asked
      cpi := defaultCpiHandler
      linked := []
      returns := fun _ _ => none
      enough := Nat.le_refl 7
      fits := TxBuilderAuto.agaveTxBounds_of_slot_sizes few packet small
      opcode := ⟨nonEmpty, opcode⟩
      policy := defaultCpiHandler_satisfies_cpiPolicyNested _
      unlinked := unlinked_nil }
  have dexOld : core.dex.old = d.dex.old := kept 3 (by decide)
  have mktOld : core.goal.old = d.mkt.old := kept 4 (by decide)
  have srcOld : core.source.old = d.src.old := kept 5 (by decide)
  have mintOld : core.mint.old = d.mint.old := kept 6 (by decide)
  have vaultOld : core.vault.old = d.vault.old := kept 7 (by decide)
  have dexRead : core.dex.before = Percolator.Rec.Dex.readBytes d.dex.old.data := by
    change Percolator.Rec.Dex.readBytes core.dex.old.data = _
    rw [dexOld]
  have paid : core.amount = UInt64.ofNat d.amount := amount.trans UInt64.ofNat_toNat.symm
  have nat : (UInt64.ofNat d.amount).toNat = d.amount := by
    rw [show UInt64.ofNat d.amount = byteArrayReadU64 d.ix 1 from UInt64.ofNat_toNat]
    rfl
  have some_ : 0 < d.amount := by
    refine Nat.pos_of_ne_zero fun none => ?_
    unfold Audit.Deposit.minted at minted
    rw [none] at minted
    split at minted
    all_goals simp at minted
  have holds : ((goalOf d.kind).holds d.mkt.old.data).toNat = d.cash := by
    unfold Audit.Deposit.cash Audit.Deposit.kind
    split
    all_goals rfl
  have takes : (goalOf d.kind).Takes d.mkt.old d.core.key d.dex.key := by
    have is : IsRecord d.mkt.old d.core.key Percolator.Rec.Market.size Percolator.Rec.Market.marker ∧
        (Percolator.Rec.Market.readBytes d.mkt.old.data).dex = d.dex.key ∧
        ((Percolator.Rec.Market.readBytes d.mkt.old.data).status = STATUS_ACTIVE ∨
          (Percolator.Rec.Market.readBytes d.mkt.old.data).status = STATUS_WINDDOWN) :=
      ⟨mktRec, sameDex, .inl active⟩
    cases d.kind
    all_goals exact is
  have writes (k : Pubkey) (listed : (⟨k, true⟩ : TxAccMeta) ∈ metasOf d.asked) :
      metaIsWritable (metasOf d.asked) k = true :=
    List.any_eq_true.mpr ⟨_, listed, by simp⟩
  have allowed : core.Allowed := by
    refine ⟨rfl, keys, Nat.le_of_eq long.symm, writes d.mkt.key ?_, writes d.src.key ?_, writes d.vault.key ?_,
      dexOld.symm ▸ dexRec, mktOld.symm ▸ takes, List.mem_singleton_self _, dexRead ▸ atVault, dexRead ▸ atMint,
      ?_, srcOld.symm ▸ srcLives, vaultOld.symm ▸ vaultLives, ?_, ?_⟩
    · exact .tail _ (.head _)
    · exact .tail _ (.tail _ (.tail _ (.head _)))
    · exact .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
    · change TokenProgramAllowed d.token.key
      rw [token]
    · rw [paid, UInt64.lt_iff_toNat_lt, nat]
      exact some_
    · rw [mktOld, paid, holds, nat]
      exact room
  have tokens : core.TokensReady := by
    unfold Percolator.Core.Audit.PayIn.Call.TokensReady
    rw [dexRead, paid, srcOld, vaultOld, mintOld]
    exact ready
  have run := Percolator.Core.Audit.PayIn.runs core allowed tokens ⟨small, few, packet, keys⟩ (caller := d.pid)
    (by exact other) (accounts := d.asked) rfl (fun key => by
      change key ∈ [d.owner.key] ↔ _
      simp [Audit.Deposit.asked])
  rw [show core.pid = d.core.key from rfl, show core.ix.data.toList = d.request from data,
    show core.c = c₁ from rfl] at run
  exact answers c₁ others same apart run

theorem succeeds : Deposit.SucceedsWithTheRealCore := fun d may would answers =>
  works_if d may (coreAccepts d may would answers)

end Percolator.Insurance.Proofs.DepositSucceeds

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Insurance.Proofs.DepositSucceeds."
