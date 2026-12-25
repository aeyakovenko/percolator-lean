import LeanSVM.Verify.DslAuto
import LeanSVM.Verify.DslPdaQueryCore
import LeanSVM.Verify.TransactionHandlerWorks
import Percolator.Reward.Proofs.ClaimQuotePromises

/-!
# Percolator.Reward.Proofs.ClaimQuoteWorks

Op 4 `ClaimQuote`: it succeeds only when allowed, and an allowed claim whose transfer can go through succeeds.
-/
set_option autoImplicit false

namespace Percolator.Reward.Proofs.ClaimQuote

open LeanSVM LeanSVM.Verify LeanSVM.Verify.VerifiedHandler LeanSVM.Verify.VerifiedCpiHandler
open LeanSVM.Verify.HandlerContract LeanSVM.Verify.ConstructiveChainAuto
open scoped LeanSVM.Verify LeanSVM.Verify.Query
open Percolator Percolator.Reward Percolator.Reward.Handlers Percolator.Reward.Records
open Percolator.Reward.Audit.ClaimQuote
open Percolator.Reward.Proofs.Scalar (ofNat_eq_iff)

/-- What the checks read from an allowed call. -/
def readOf (d : Call) : ClaimRead :=
  { pot := epQuotePot d.epochData, virtBids := epVirtBids d.epochData, total := epTotalBids d.epochData,
    bid := bidAmount (d.receiptData d.c), pending := rewPending (d.cfgData d.c), epochId := epEpochId d.epochData,
    decimals := byteArrayRead (d.cfgData d.c) Rec.Reward.quoteDecimalsOff.toNat,
    bump := byteArrayRead (d.cfgData d.c) Rec.Reward.pdaBumpOff.toNat }

private theorem read_ok {d : Call} (A : d.Allowed) {x : Query.Inputs (Fin 9)} (saw : Saw x d.c d.metas d.sg d.ix d.pid)
    (named : Keys d x) : claimRead.eval x = .ok (readOf d) := by
  have cfg : (x.acct Claim.config).data = d.cfgData d.c := by
    rw [saw.acct, named.config]
    rfl
  have epoch : (x.acct Claim.epoch).data = d.epochData := by
    rw [saw.acct, named.epoch]
    rfl
  have receipt : (x.acct Claim.receipt).data = d.receiptData d.c := by
    rw [saw.acct, named.receipt]
    rfl
  have parent : epCfg d.epochData = d.config.key := A.epoch.2.1
  have settled : epSettled d.epochData = 1 := A.epoch.2.2
  have reward : bidCfg (d.receiptData d.c) = d.config.key := A.receipt.2.1
  have epochAcc : bidEpochAcc (d.receiptData d.c) = d.epoch.key := A.receipt.2.2.1
  have bidder : bidBidder (d.receiptData d.c) = d.bidder.key := A.receipt.2.2.2.1
  have number : bidEpochId (d.receiptData d.c) = epEpochId d.epochData := A.receipt.2.2.2.2
  have vault : d.vault.key = rewQuoteVault (d.cfgData d.c) := A.accounts.1
  have mint : d.quoteMint.key = rewQuoteMint (d.cfgData d.c) := A.accounts.2.1
  have token : d.token.key = splTokenProgId := A.accounts.2.2
  unfold claimRead
  svm_query_ok [LeanSVM.Verify.DslPubkeyQuery.readKey, LeanSVM.Verify.DslPubkeyQuery.pubkeyField]
  simp only [cfg, epoch, receipt, named.config, named.epoch, named.bidder, named.vault, named.quoteMint,
    named.token]
  refine ⟨decide_eq_true parent, settled, decide_eq_true reward, decide_eq_true epochAcc,
    decide_eq_true bidder, number, decide_eq_true vault, decide_eq_true mint, ?_, rfl⟩
  rw [token]
  exact (LeanSVM.Verify.DslArith.pubkeyEq4_eq_true_iff _ _).mpr rfl

private theorem plan_ok {d : Call} (A : d.Allowed) : ∃ b, (claimPlan (readOf d) d.c.slot).eval = .ok b ∧
    b.pay.toNat = d.pay := by
  have virt : (epTotalBids d.epochData).toNat + (epVirtBids d.epochData).toNat < 2 ^ 64 := A.owed.1
  have owed : d.pay ≤ (rewPending (d.cfgData d.c)).toNat := A.owed.2
  have small : d.pay < 2 ^ 64 := Nat.lt_of_le_of_lt owed (UInt64.toNat_lt _)
  have sum : ((epTotalBids d.epochData) + (epVirtBids d.epochData)).toNat =
      (epTotalBids d.epochData).toNat + (epVirtBids d.epochData).toNat := by
    rw [UInt64.toNat_add, Nat.mod_eq_of_lt virt]
  have added : (Query.Scalar.add (readOf d).total (readOf d).virtBids).eval =
      .ok ((epTotalBids d.epochData) + (epVirtBids d.epochData)) := by
    change (if (epTotalBids d.epochData).toNat + (epVirtBids d.epochData).toNat < 2 ^ 64 then _ else _) = _
    exact ite_eq_left virt
  have paid : (Query.Scalar.ite ((readOf d).total == 0) (Query.Scalar.pure 0)
      (Query.Scalar.mulDiv (readOf d).pot (readOf d).bid
        ((epTotalBids d.epochData) + (epVirtBids d.epochData)))).eval = .ok (UInt64.ofNat d.pay) := by
    by_cases none : epTotalBids d.epochData = 0
    · have zero : d.pay = 0 := ite_eq_left none
      rw [show ((readOf d).total == 0) = true from beq_iff_eq.mpr none, zero]
      rfl
    · have share : d.pay = d.share := ite_eq_right none
      have positive : (epTotalBids d.epochData) + (epVirtBids d.epochData) ≠ 0 := fun h => by
        have least : (epTotalBids d.epochData).toNat ≠ 0 := fun z => none (UInt64.toNat_inj.mp z)
        have := congrArg UInt64.toNat h
        rw [sum, UInt64.toNat_zero] at this
        omega
      have quotient : (epQuotePot d.epochData).toNat * (bidAmount (d.receiptData d.c)).toNat /
          ((epTotalBids d.epochData) + (epVirtBids d.epochData)).toNat = d.pay := by
        rw [sum, share]
        rfl
      rw [show ((readOf d).total == 0) = false from beq_eq_false_iff_ne.mpr none]
      change (if ((epTotalBids d.epochData) + (epVirtBids d.epochData)) ≠ 0 ∧
        (epQuotePot d.epochData).toNat * (bidAmount (d.receiptData d.c)).toNat /
          ((epTotalBids d.epochData) + (epVirtBids d.epochData)).toNat < 2 ^ 64 then _ else _) = _
      have fits : (epQuotePot d.epochData).toNat * (bidAmount (d.receiptData d.c)).toNat /
          ((epTotalBids d.epochData) + (epVirtBids d.epochData)).toNat < 2 ^ 64 := quotient.symm ▸ small
      rw [ite_eq_left (And.intro positive fits)]
      exact congrArg (fun n => Except.ok (UInt64.ofNat n)) quotient
  have value : (UInt64.ofNat d.pay).toNat = d.pay := by rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt small]
  have least : UInt64.ofNat d.pay ≤ (readOf d).pending := UInt64.le_iff_toNat_le.mpr (value.symm ▸ owed)
  have left : (Query.Scalar.sub (readOf d).pending (UInt64.ofNat d.pay)).eval =
      .ok ((readOf d).pending - UInt64.ofNat d.pay) := by
    change (if UInt64.ofNat d.pay ≤ (readOf d).pending then _ else _) = _
    exact ite_eq_left least
  refine ⟨⟨UInt64.ofNat d.pay, (readOf d).pending - UInt64.ofNat d.pay⟩, ?_, value⟩
  unfold claimPlan
  exact Query.Scalar.eval_ok_bind.mpr ⟨_, added, Query.Scalar.eval_ok_bind.mpr ⟨_, paid,
    Query.Scalar.eval_ok_bind.mpr ⟨_, left, rfl⟩⟩⟩

theorem works : Works := by
  intro d A grants tokens
  have count : 9 ≤ d.metas.length := d.enough
  let x := Query.trailingInputs d.c d.metas d.sg d.ix d.pid (prefixIndex 9 count) 9
  have saw : Saw x d.c d.metas d.sg d.ix d.pid := by
    have s := Saw.of_inputs (c := d.c) (ms := d.metas) (sg := d.sg) (ix := d.ix) (pid := d.pid) count
    exact ⟨s.keys, s.acct, s.writable, s.signer, s.data, s.program⟩
  have keys : (d.metas.take 9).map TxAccMeta.key = List.ofFn x.key := saw.keys
  have named : Keys d x :=
    ⟨(d.key_eq saw Claim.config).symm, (d.key_eq saw Claim.epoch).symm, (d.key_eq saw Claim.receipt).symm,
      (d.key_eq saw Claim.bidder).symm, (d.key_eq saw Claim.authority).symm, (d.key_eq saw Claim.vault).symm,
      (d.key_eq saw Claim.bidderTok).symm, (d.key_eq saw Claim.quoteMint).symm, (d.key_eq saw Claim.token).symm⟩
  have unique : ((d.metas.take 9).map TxAccMeta.key).Nodup := by
    rw [List.take_of_length_le (Nat.le_of_eq A.count)]
    exact A.distinct
  have acct : ∀ i, x.acct i = d.c.acctOrEmpty (x.key i) := saw.acct
  have flag : ∀ i : Fin 9, x.key i ∈ [d.config.key, d.receipt.key, d.bidder.key, d.vault.key] → x.writable i = true :=
    fun i listed => (saw.writable i).trans (by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at listed
      rcases listed with h | h | h | h
      · rw [h]
        exact A.writable.1
      · rw [h]
        exact A.writable.2.1
      · rw [h]
        exact A.writable.2.2.1
      · rw [h]
        exact A.writable.2.2.2)
  have exactly : ∀ (i : Fin 9) (w : UInt64), (x.acct i).data.size = w.toNat → UInt64.ofNat (x.acct i).data.size = w :=
    fun i w h => by rw [h, UInt64.ofNat_toNat]
  have aConfig : x.acct Claim.config = d.c.acctOrEmpty d.config.key := by rw [acct, named.config]
  have aEpoch : x.acct Claim.epoch = d.c.acctOrEmpty d.epoch.key := by rw [acct, named.epoch]
  have aReceipt : x.acct Claim.receipt = d.c.acctOrEmpty d.receipt.key := by rw [acct, named.receipt]
  have aVault : x.acct Claim.vault = d.c.acctOrEmpty d.vault.key := by rw [acct, named.vault]
  have configSize : UInt64.ofNat (x.acct Claim.config).data.size = Rec.Reward.size :=
    exactly _ _ (by rw [aConfig]; exact A.config.2.2.1)
  have epochSize : UInt64.ofNat (x.acct Claim.epoch).data.size = Rec.Epoch.size :=
    exactly _ _ (by rw [aEpoch]; exact A.epoch.1.2.2.1)
  have receiptSize : UInt64.ofNat (x.acct Claim.receipt).data.size = Rec.Bid.size :=
    exactly _ _ (by rw [aReceipt]; exact A.receipt.1.2.2.1)
  have sat : ∀ q ∈ (claimQuote d.c.slot).specs, q.2.Sat x q.1 := by
    refine List.forall_mem_cons.2 ⟨
      { signer := fun h => (nomatch h), magic := fun _ _ h => (nomatch h)
        writable := fun _ => flag _ (named.config ▸ List.mem_cons_self ..)
        owner := by
          change (x.acct Claim.config).owner = x.pid
          rw [aConfig, saw.program]
          exact A.config.2.1
        minSize := fun _ => by
          change Rec.Reward.size ≤ UInt64.ofNat (x.acct Claim.config).data.size
          rw [configSize]
          exact UInt64.le_refl _
        tag := fun _ _ h => by
          cases h
          rw [aConfig]
          exact A.config.2.2.2
        lamports := fun _ => by
          rw [aConfig]
          exact A.config.1
        exactSize := fun _ h => by
          cases h
          exact configSize },
      List.forall_mem_cons.2 ⟨
      { writable := fun h => (nomatch h), signer := fun h => (nomatch h), magic := fun _ _ h => (nomatch h)
        owner := by
          change (x.acct Claim.epoch).owner = x.pid
          rw [aEpoch, saw.program]
          exact A.epoch.1.2.1
        minSize := fun _ => by
          change Rec.Epoch.size ≤ UInt64.ofNat (x.acct Claim.epoch).data.size
          rw [epochSize]
          exact UInt64.le_refl _
        tag := fun _ _ h => by
          cases h
          rw [aEpoch]
          exact A.epoch.1.2.2.2
        lamports := fun _ => by
          rw [aEpoch]
          exact A.epoch.1.1
        exactSize := fun _ h => by
          cases h
          exact epochSize },
      List.forall_mem_cons.2 ⟨
      { signer := fun h => (nomatch h), magic := fun _ _ h => (nomatch h)
        writable := fun _ => flag _ (named.receipt ▸ List.mem_cons_of_mem _ (List.mem_cons_self ..))
        owner := by
          change (x.acct Claim.receipt).owner = x.pid
          rw [aReceipt, saw.program]
          exact A.receipt.1.2.1
        minSize := fun _ => by
          change Rec.Bid.size ≤ UInt64.ofNat (x.acct Claim.receipt).data.size
          rw [receiptSize]
          exact UInt64.le_refl _
        tag := fun _ _ h => by
          cases h
          rw [aReceipt]
          exact A.receipt.1.2.2.2
        lamports := fun _ => by
          rw [aReceipt]
          exact A.receipt.1.1
        exactSize := fun _ h => by
          cases h
          exact receiptSize },
      List.forall_mem_cons.2 ⟨
      { magic := fun _ _ h => (nomatch h), tag := fun _ _ h => (nomatch h)
        writable := fun _ => flag _ (named.bidder ▸ List.mem_cons_of_mem _ (List.mem_cons_of_mem _
          (List.mem_cons_self ..)))
        signer := fun _ => (saw.signer _).trans (decide_eq_true (named.bidder ▸ A.signed))
        owner := trivial
        minSize := fun h => absurd h (by decide)
        lamports := fun h => (nomatch h)
        exactSize := fun _ h => (nomatch h) },
      List.forall_mem_cons.2 ⟨
      { signer := fun h => (nomatch h), magic := fun _ _ h => (nomatch h), tag := fun _ _ h => (nomatch h)
        writable := fun _ => flag _ (named.vault ▸ List.mem_cons_of_mem _ (List.mem_cons_of_mem _
          (List.mem_cons_of_mem _ (List.mem_cons_self ..))))
        owner := by
          change (x.acct Claim.vault).owner = x.key Claim.token
          rw [aVault, named.token]
          exact A.vault.2.1
        minSize := fun _ => by
          change 165 ≤ UInt64.ofNat (x.acct Claim.vault).data.size
          rw [aVault]
          refine UInt64.le_iff_toNat_le.mpr ?_
          rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt
            (show (d.c.acctOrEmpty d.vault.key).data.size < 2 ^ 64 by
              rw [← named.vault, ← d.key_eq saw Claim.vault]
              exact d.small Claim.vault)]
          exact A.vault.2.2
        lamports := fun _ => by
          rw [aVault]
          exact A.vault.1
        exactSize := fun _ h => (nomatch h) },
      fun _ none => (nomatch none)⟩⟩⟩⟩⟩
  have injective : Function.Injective x.key := by
    have nodup : (List.ofFn x.key).Nodup := keys ▸ unique
    have pairs := List.pairwise_iff_getElem.mp nodup
    intro i j same
    rcases Nat.lt_trichotomy i.val j.val with less | equal | more
    · exact (pairs i.val j.val (by simp) (by simp) less (by
        rw [List.getElem_ofFn, List.getElem_ofFn]
        exact same)).elim
    · exact Fin.ext equal
    · exact (pairs j.val i.val (by simp) (by simp) more (by
        rw [List.getElem_ofFn, List.getElem_ofFn]
        exact same.symm)).elim
  have differ : ∀ {i j : Fin 9}, i ≠ j → x.key i ≠ x.key j := fun ne same => ne (injective same)
  have apart : x.key Claim.config ≠ x.key Claim.receipt := differ (by decide)
  obtain ⟨b, computed, amount⟩ := plan_ok A
  have paysSome : (b.pay != 0) = true → d.pay ≠ 0 := fun h => by
    rw [← amount]
    exact fun zero => (bne_iff_ne.mp h) (UInt64.toNat_inj.mp zero)
  have can : (b.pay != 0) = true → Handler.CanSend claimTransfer x d.sg (readOf d) b := fun some_ => by
    have nonzero := paysSome some_
    obtain ⟨writable, address, size⟩ := grants nonzero
    have value : b.pay = UInt64.ofNat d.pay := by rw [← amount, UInt64.ofNat_toNat]
    refine
      { token := named.token.trans A.accounts.2.2
        facts := ?_
        signs := ?_
        sourceWritable := flag _ (named.vault ▸ List.mem_cons_of_mem _ (List.mem_cons_of_mem _
          (List.mem_cons_of_mem _ (List.mem_cons_self ..))))
        destinationWritable := (saw.writable _).trans (named.bidderTok ▸ writable)
        authoritySize := ?_ }
    · change SplTransferFacts (x.acct Claim.vault) (x.acct Claim.quoteMint) (x.acct Claim.bidderTok)
        (x.key Claim.quoteMint) (x.key Claim.authority) b.pay _
      rw [acct Claim.vault, acct Claim.quoteMint, acct Claim.bidderTok, named.vault, named.quoteMint,
        named.bidderTok, named.authority, value]
      exact tokens nonzero
    · rw [LeanSVM.Verify.DslPdaQuery.pdaMatchesBytes_iff_cryptoPda] at address
      change pdaDerive (pda3SeedsBytes TAG_REW_AUTH (x.key Claim.config) _) (pubkeyToBytes x.pid) =
        pubkeyToBytes (x.key Claim.authority) ∧ ConcreteIsOffCurvePda (x.key Claim.authority)
      rw [named.config, named.authority, saw.program]
      refine ⟨?_, address.2⟩
      rw [← address.1]
      simp only [createProgramAddressBytes, sha256_eq_leanSvm_hash, pdaDerive, pda3SeedsBytes,
        LeanSVM.Verify.DslPdaQuery.flattenSeedBytes, List.foldr_cons, List.foldr_nil, List.append_nil,
        List.append_assoc]
      rfl
    · change (x.acct Claim.authority).data.size ≤ _
      rw [acct, named.authority]
      exact size
  let dep : Deployment :=
    { progId := d.pid, entrypoint := Handler.entry claimQuote LeanSVM.getClockSlot PErr.aliasedAccounts
      isOffCurve := fun _ => False, isProgPda := fun _ => False
      userSigns := fun _ => True, pdaSigns := fun _ => False }
  obtain ⟨_, c', _, moved, post, success, _, committed, shown⟩ :=
    Handler.works_transfer claimQuote (claim_safe _) (claim_bounded _) (spl := claimTransfer)
      (when_ := fun _ _ b => b.pay != 0) (fun _ _ _ _ => rfl) (dupErr := PErr.aliasedAccounts) dep
      (cpi := d.cpi) (linked := d.linked) (returns := d.returns) d.policy d.unlinked rfl
      (fun _ _ => Or.inl ⟨trivial, id⟩) d.fits count unique
      (show 1 ≤ d.ix.size from d.opcode.1) (v := readOf d) (new := b) sat
      (fun q hq => by
        obtain rfl := List.mem_singleton.mp hq
        exact apart) (read_ok A saw named) computed
      (by
        change [Claim.vault, Claim.quoteMint, Claim.bidderTok, Claim.authority].Nodup
        decide)
      (by
        change ∀ i : Fin 2, (claimQuote 0).targets i ≠ Claim.vault ∧ (claimQuote 0).targets i ≠ Claim.quoteMint ∧
          (claimQuote 0).targets i ≠ Claim.bidderTok
        decide)
      can
  have lamports : ∀ k : Pubkey, k = d.bidder.key ∨ k = d.receipt.key →
      ((commitIx d.c d.metas d.sg post).acctOrEmpty k).lamports = (d.c.acctOrEmpty k).lamports ∧
        ((commitIx d.c d.metas d.sg post).acctOrEmpty k).owner = (d.c.acctOrEmpty k).owner := by
    intro k which
    rw [show commitIx d.c d.metas d.sg post = c' from committed.symm]
    have wrote : ∃ passed, (∀ p ∈ passed, p = d.vault.key ∨ p = d.bidderTok.key) ∧ WroteBut d.c c' d.pid
        (List.ofFn fun i => (x.key ((claimQuote d.c.slot).targets i),
          ((claimQuote d.c.slot).fields i (readOf d) d.c.slot b).words)) passed := by
      split at moved
      · refine ⟨_, fun p listed => ?_, moved.2.2⟩
        simp only [List.mem_cons, List.not_mem_nil, or_false] at listed
        exact listed.imp (fun h => h.trans named.vault) (fun h => h.trans named.bidderTok)
      · exact ⟨[], fun _ h => (List.not_mem_nil h).elim, moved.2⟩
    obtain ⟨passed, only, wrote⟩ := wrote
    have mine : ∀ i : Fin 9, i ∈ [Claim.bidder, Claim.receipt] → x.key i ∉ passed := fun i which' listed => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at which'
      rcases only _ listed with same | same
      · rw [← named.vault] at same
        rcases which' with rfl | rfl
        all_goals exact differ (by decide) same
      · rw [← named.bidderTok] at same
        rcases which' with rfl | rfl
        all_goals exact differ (by decide) same
    have free : k ∉ passed := by
      rcases which with rfl | rfl
      · exact named.bidder ▸ mine _ (List.mem_cons_self ..)
      · exact named.receipt ▸ mine _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
    have targets : (List.ofFn fun i => (x.key ((claimQuote d.c.slot).targets i),
        ((claimQuote d.c.slot).fields i (readOf d) d.c.slot b).words)) =
        [(d.config.key, (claimConfigWrites b).words), (d.receipt.key, [])] := by
      rw [← named.config, ← named.receipt]
      rfl
    rw [targets] at wrote
    rcases which with rfl | rfl
    · rw [wrote.others _ (by
        simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false, not_or]
        rw [← named.bidder, ← named.config, ← named.receipt]
        exact ⟨differ (by decide), differ (by decide)⟩) free]
      exact ⟨rfl, rfl⟩
    · have held : (d.c.acctOrEmpty d.receipt.key).lamports ≠ 0 := A.receipt.1.1
      cases found : d.c.accts d.receipt.key with
      | none =>
        unfold Chain.acctOrEmpty at held
        rw [found] at held
        exact absurd rfl held
      | some old =>
        have kept := wrote.written (d.receipt.key, []) (List.mem_cons_of_mem _ (List.mem_cons_self ..)) free old found
        unfold Chain.acctOrEmpty
        rw [kept, found]
        exact ⟨rfl, rfl⟩
  obtain ⟨closed, shut, -, accepted, -⟩ :=
    Handler.works_closes claimQuote 1 Claim.bidder (claim_safe _) (claim_bounded _)
      ⟨_, List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)), rfl, rfl⟩
      ⟨_, List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))), rfl, rfl⟩
      (by change Claim.receipt ≠ Claim.bidder
          decide) (dupErr := PErr.aliasedAccounts) d.fits (cpi := d.cpi) (linked := d.linked)
      (returns := d.returns) d.policy d.unlinked success count
      (.inr ⟨shown.1, shown.2, by
        change ((commitIx d.c d.metas d.sg post).acctOrEmpty d.receipt.key).owner = d.pid
        rw [(lamports _ (Or.inr rfl)).2]
        exact A.receipt.1.2.1⟩)
      (by
        intro y
        have bidder : y.key Claim.bidder = d.bidder.key := named.bidder
        have receipt : y.key Claim.receipt = d.receipt.key := named.receipt
        change ((commitIx d.c d.metas d.sg post).acctOrEmpty (y.key Claim.bidder)).lamports.toNat +
          ((commitIx d.c d.metas d.sg post).acctOrEmpty (y.key Claim.receipt)).lamports.toNat < 2 ^ 64
        rw [bidder, receipt, (lamports _ (Or.inl rfl)).1, (lamports _ (Or.inr rfl)).1]
        exact A.room)
  have same : (Handler.start d.c d.metas d.sg d.ix d.pid d.cpi d.linked d.returns).mem =
    (serializeTx d.c d.metas d.sg d.ix d.pid).mem := rfl
  have run : Handlers.dispatch ACC_MEM_LO d.start = .ok () closed := by
    change Handlers.dispatch ACC_MEM_LO (Handler.start d.c d.metas d.sg d.ix d.pid d.cpi d.linked d.returns) = _
    rw [dispatch_eq d.fits same d.opcode.1 d.opcode.2]
    change CheckedDispatch.exactly Claim.count handleClaimQuote Err.invalidArgument ACC_MEM_LO _ = _
    rw [CheckedDispatch.exactly_run (pid := d.pid) d.fits same, ite_eq_right (by simp [A.count, Claim.count]),
      ite_eq_right (by simp [A.count, Claim.count]), handle_eq]
    exact shut
  exact ⟨closed, run, accepted⟩

theorem all : Promises :=
  ⟨onlyIf, works, paysTheShare, tokensArrive, owesLess, closesTheReceipt, nothingElseChanges⟩

end Percolator.Reward.Proofs.ClaimQuote
