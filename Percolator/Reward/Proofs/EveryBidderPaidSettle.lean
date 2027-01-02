import Percolator.Reward.Proofs.EveryBidderPaidClaim

/-! # Everybody who bid is paid (2): the settlement -/
set_option autoImplicit false

namespace Percolator.Reward.Proofs.EveryBidderPaid
open LeanSVM LeanSVM.Verify LeanSVM.Verify.ConstructiveChainAuto
open Percolator.Reward Percolator.Reward.Audit Percolator.Reward.Audit.History
open Percolator.Reward.Audit.EveryBidderPaid

/-! ### The settlement -/

/-- Every epoch record says that it is open or that it is settled. -/
def Flagged (pid : Pubkey) (c : Chain) : Prop := ∀ e, History.IsEpoch c pid e →
  (epochAt c e).settled = 0 ∨ (epochAt c e).settled = 1

theorem Flagged.outside {pid : Pubkey} {c c' : Chain} {written : List Pubkey} (was : Flagged pid c)
    (out : History.Outside pid c c' written) (new : ∀ k ∈ written, History.IsEpoch c' pid k →
      (epochAt c' k).settled = 0 ∨ (epochAt c' k).settled = 1) : Flagged pid c' := by
  intro e is
  by_cases member : e ∈ written
  · exact new e member is
  have same := out.epoch member
  rw [same.2 (same.1.mp is)]
  exact was e (same.1.mp is)

theorem Flagged.step {dep : Deployment} (same : dep.entrypoint = Percolator.Reward.Handlers.dispatch)
    (notSystem : dep.progId ≠ systemProgId) (program : dep.progId ≠ splTokenProgId) {c c' : Chain} {e : TxEntry}
    (run : EntryStep dep c e c') (inv : History.Inv dep.progId c) (books : History.Books dep.progId c)
    (was : Flagged dep.progId c) : Flagged dep.progId c' := by
  have reward : ∀ {c' : Chain} {k : Pubkey}, IsReward c' dep.progId k → ¬ History.IsEpoch c' dep.progId k :=
    fun is epoch => absurd (History.one_kind is epoch) (by decide)
  cases e with
  | ours ms sg ix calls =>
    revert inv books was
    refine History.ours_cases (P := fun c c' => History.Inv dep.progId c → History.Books dep.progId c →
      Flagged dep.progId c → Flagged dep.progId c') same (entryStepWhere_true.mpr run)
      fun _ => ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro d _ is ok inv books was
      rw [← is] at books was reward ⊢
      have out : History.Outside d.pid d.c d.committed [d.config.key] :=
        History.outside books (History.init_blank d ok) fun k free _ =>
          History.Only.same ((Proofs.InitReward.nothingElseChanges d ok).2.1 k free)
      refine was.outside out fun k member epoch => ?_
      cases List.mem_singleton.mp member
      exact absurd epoch (reward (History.init_record d ok (Proofs.InitReward.configRecords d ok).choose
        (Proofs.InitReward.configRecords d ok).choose_spec.2).1)
    · intro d _ is ok inv books was
      rw [← is] at books was reward ⊢
      have out : History.Outside d.pid d.c d.committed [d.config.key, d.epoch.key] :=
        History.outside books (History.start_blank d ok) fun k free _ => by
          simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at free
          exact History.start_rest d ok k free.1 free.2
      have changes := Proofs.StartEpoch.nothingElseChanges d ok
      have opened := Proofs.StartEpoch.opensTheNextEpoch d ok
      refine was.outside out fun k member epoch => ?_
      simp only [List.mem_cons, List.not_mem_nil, or_false] at member
      rcases member with rfl | rfl
      · refine absurd epoch (reward ?_)
        unfold IsReward
        rw [show d.committed.acctOrEmpty d.config.key = d.config.new from (d.after_survivor ok changes.2.2.1.1).symm]
        exact changes.2.2.1
      · left
        unfold epochAt
        rw [show d.committed.acctOrEmpty d.epoch.key = d.epoch.new from (d.after_survivor ok opened.2.1).symm]
        exact congrArg (·.settled) opened.1
    · intro d _ is _ ok inv books was
      rw [← is] at books was program ⊢
      have out : History.Outside d.pid d.c d.committed [d.epoch.key, d.receipt.key] :=
        History.outside books (History.bid_blank d ok) fun k free own => by
          simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at free
          exact History.bid_rest d ok program k own free.1 free.2
      have allowed := Proofs.SubmitBid.onlyIf.1 d ok
      have counts := Proofs.SubmitBid.countsTheBid d ok
      refine was.outside out fun k member epoch => ?_
      simp only [List.mem_cons, List.not_mem_nil, or_false] at member
      rcases member with rfl | rfl
      · left
        unfold epochAt
        rw [show d.committed.acctOrEmpty d.epoch.key = d.epoch.new from (d.after_survivor ok counts.2.2.2.2.2.1).symm]
        exact (congrArg (·.settled) counts.2.2.2.1).trans allowed.epoch.2.2.1
      · unfold History.IsEpoch at epoch
        rw [show d.committed.acctOrEmpty d.receipt.key = d.receipt.new from
          (d.after_survivor ok counts.2.2.1.1).symm] at epoch
        exact absurd (History.one_kind counts.2.2.1 epoch) (by decide)
    · intro d _ is ok inv books was
      rw [← is] at books was reward program ⊢
      have out : History.Outside d.pid d.c d.committed [d.config.key, d.epoch.key] :=
        History.outside books (History.settle_blank d ok) fun k free own => by
          simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at free
          exact History.settle_rest d ok program k own free.1 free.2
      have changes := Proofs.SettleEpoch.nothingElseChanges d ok
      have settles := Proofs.SettleEpoch.settlesTheEpoch d ok
      refine was.outside out fun k member epoch => ?_
      simp only [List.mem_cons, List.not_mem_nil, or_false] at member
      rcases member with rfl | rfl
      · refine absurd epoch (reward ?_)
        unfold IsReward
        rw [show d.committed.acctOrEmpty d.config.key = d.config.new from (d.after_survivor ok changes.2.2.1.1).symm]
        exact changes.2.2.1
      · right
        unfold epochAt
        rw [show d.committed.acctOrEmpty d.epoch.key = d.epoch.new from (d.after_survivor ok settles.2.2.1).symm]
        exact congrArg (·.settled) settles.1
    · intro d _ is _ ok inv books was
      rw [← is] at books was reward program notSystem ⊢
      have out : History.Outside d.pid d.c d.committed [d.config.key, d.receipt.key] :=
        History.outside books (History.claim_blank d ok) fun k free own => by
          simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at free
          exact History.claim_rest d ok program k own free.1 free.2
      have owes := Proofs.ClaimQuote.owesLess d ok
      have closes := Proofs.ClaimQuote.closesTheReceipt d ok
      refine was.outside out fun k member epoch => ?_
      simp only [List.mem_cons, List.not_mem_nil, or_false] at member
      rcases member with rfl | rfl
      · refine absurd epoch (reward ?_)
        unfold IsReward
        rw [show d.committed.acctOrEmpty d.config.key = d.config.new from (d.after_survivor ok owes.2.2.1).symm]
        exact owes.2.2
      · exact absurd (epoch.2.1.symm.trans closes.1.2.2) notSystem
    · intro d _ is _ _ ok inv books was
      rw [← is] at inv books was ⊢
      have out : History.Outside d.pid d.c d.committed [] :=
        History.outside books (History.collect_blank d ok inv) fun k _ own => History.collect_rest d ok inv k own
      exact was.outside out fun k member _ => nomatch member
  | other p =>
    cases run with
    | other notOurs rules _ =>
      have blank := History.other_blank notSystem notOurs rules
      have out : History.Outside dep.progId c c' [] := History.outside books blank fun k _ own => by
        cases get : c.accts k with
        | none =>
          simp only [Chain.acctOrEmpty, get] at own
          exact absurd own.symm notSystem
        | some a =>
          have before : c.acctOrEmpty k = a := by simp only [Chain.acctOrEmpty, get]
          rw [before] at own
          obtain ⟨lamports, more, now⟩ := rules.ownerRule k a get fun h => notOurs (h.symm.trans own)
          refine ⟨lamports, before ▸ more, ?_⟩
          rw [before]
          simp only [Chain.acctOrEmpty, now]
      exact was.outside out fun k member => absurd member List.not_mem_nil

theorem flagged_of_backed {dep : Deployment} {c : Chain} {cfg : Pubkey} (backed : Backed dep cfg c) :
    Flagged dep.progId c := by
  obtain ⟨same, notSystem, program, c₀, history, _, new, path⟩ := backed
  have fresh := new.unowned
  have none : ∀ k, ¬ History.Tagged c₀ dep.progId k := fun k is => fresh k is.1
  have inv : History.Inv dep.progId c₀ := fun k =>
    ⟨fun own => absurd own (fresh k), fun looks => absurd looks.1 (fresh k)⟩
  have books : History.Books dep.progId c₀ :=
    ⟨fun k is => absurd is (none k), fun r is => absurd is.2.1 (fresh r), fun e is => absurd is.2.1 (fresh e),
      fun e is => absurd is.2.1 (fresh e), fun g is => absurd is.2.1 (fresh g), fun e is => absurd is.2.1 (fresh e),
      fun g is => absurd is.2.1 (fresh g), fun e is => absurd is.2.1 (fresh e),
      fun r is => absurd is.2.1 (fresh r)⟩
  have flagged : Flagged dep.progId c₀ := fun e is => absurd is.2.1 (fresh e)
  replace path := History.path_of_money path
  clear new
  clear none fresh
  induction path with
  | nil => exact flagged
  | entry step _ ih =>
    exact ih (History.inv_of_fine inv (History.step_fine same notSystem program step inv))
      (History.step_books same notSystem program step inv books)
      (flagged.step same notSystem program step inv books)
  | reap _ ih =>
    have calm := History.reap_calm notSystem books
    exact ih (History.inv_of_fine inv (History.reap_fine notSystem _)) (History.reap_books notSystem books)
      (flagged.outside (written := []) ⟨fun k _ => calm k, books.live⟩ fun k member => absurd member List.not_mem_nil)
  | time slot accts _ ih =>
    have calm := fun k => (History.Only.same (History.same_accts accts k)).calm (books.live k)
    exact ih (History.inv_of_fine inv fun k => History.fine_same (History.same_accts accts k))
      (History.books_calm books calm)
      (flagged.outside (written := []) ⟨fun k _ => calm k, books.live⟩ fun k member => absurd member List.not_mem_nil)

/-- The settlement succeeds, and leaves all that the claims need. -/
theorem settles {dep : Deployment} {c : Chain} {cfg authority : Pubkey} {all : Bidders} (backed : Backed dep cfg c)
    (addresses : AuthorityIsOurs dep cfg) (reward : IsReward c dep.progId cfg) (alone : OwnAuthority c dep.progId cfg)
    (signer : IsAuthority c dep.progId cfg authority) (quote : QuoteInOrder c cfg)
    (bids : BidsInOrder c cfg authority) (order : InOrder c cfg authority all)
    (open_ : ∀ b ∈ all, OpenBid c dep.progId cfg b.1) (running : (rewardAt c cfg).activeQuote ≠ 0)
    (over : (epochAt c (rewardAt c cfg).activeEpochAcc).endSlot.toNat ≤ c.slot.toNat) :
    ∃ s : SettleEpoch.Call, s.c = c ∧ s.pid = dep.progId ∧ s.config.key = cfg ∧ s.sg = [] ∧ s.ok ∧
      s.after.slot = c.slot ∧ (∃ m, Good dep.progId cfg authority m s.after) ∧ InOrder s.after cfg authority all ∧
      vaultHolds s.after cfg = vaultHolds c cfg ∧
      ∀ b ∈ all, OpenBid s.after dep.progId cfg b.1 ∧ bidAt s.after b.1 = bidAt c b.1 ∧
        (epochAt s.after (bidAt c b.1).epochAcc).settled = 1 ∧ share s.after b.1 = share c b.1 ∧
        (share c b.1 ≠ 0 → tokens s.after b.2 = tokens c b.2) := by
  obtain ⟨floor, ready⟩ := good backed addresses reward alone signer quote
  obtain ⟨_, funds, books, -, thaw⟩ := History.funds_of_backed backed addresses reward alone
  have sound := ready.before.sound reward
  have program := ready.before.program
  have apart : (rewardAt c cfg).targetMint = InitReward.wrappedSol →
      ∀ b ∈ all, b.1 ≠ SettleEpoch.incinerator ∧ bidder c b.1 ≠ SettleEpoch.incinerator := fun sol b member => by
    refine (bids.incinerator sol).2 b.1 ?_
    rw [show (c.acctOrEmpty cfg).owner = dep.progId from reward.2.1]
    exact (open_ b member).1.1
  obtain ⟨isEpoch, ofCfg, unsettled⟩ := books.current cfg reward running
  let e := (rewardAt c cfg).activeEpochAcc
  let escrow := (rewardAt c cfg).targetEscrow
  let mint := (rewardAt c cfg).targetMint
  let burn := SettleEpoch.burnAccount mint
  have burnSol : mint = InitReward.wrappedSol → burn = SettleEpoch.incinerator := fun h => ite_eq_left h
  have burnMint : ¬ mint = InitReward.wrappedSol → burn = mint := fun h => ite_eq_right h
  let metas : List TxAccMeta := [⟨cfg, true⟩, ⟨e, true⟩, ⟨authority, false⟩, ⟨escrow, true⟩, ⟨burn, true⟩,
    ⟨splTokenProgId, false⟩]
  obtain ⟨auth, isAuth, -, held⟩ := funds.accounts
  have same : auth = authority := authority_unique isAuth signer
  have sizes : ∀ m ∈ metas, (c.acctOrEmpty m.key).data.size ≤ MAX_PERMITTED_DATA_LENGTH := by
    intro m listed
    simp only [metas, List.mem_cons, List.not_mem_nil, or_false] at listed
    rcases listed with rfl | rfl | rfl | rfl | rfl | rfl
    · rw [show (c.acctOrEmpty cfg).data.size = _ from reward.2.2.1]; decide
    · rw [show (c.acctOrEmpty e).data.size = _ from isEpoch.2.2.1]; decide
    · exact order.sizes authority (.inl List.mem_cons_self)
    · rw [show (c.acctOrEmpty escrow).data.size = 165 from held.token.2.1]; decide
    · change (c.acctOrEmpty burn).data.size ≤ _
      by_cases h : mint = InitReward.wrappedSol
      · rw [burnSol h]
        exact (bids.incinerator h).1.2.1
      · rw [burnMint h]
        exact order.sizes mint (.inl (by simp [mint]))
    · exact order.sizes _ (.inl (by simp))
  have setup : LocalTxSetup c metas [] ⟨⟨[3]⟩⟩ dep.progId :=
    { sizes := sizes, count := (by change 6 ≤ _; decide), packet := (by change 1 ≤ _; decide), keys := bids.differ }
  let s : SettleEpoch.Call :=
    { c := c, pid := dep.progId, sg := [], ix := ⟨⟨[3]⟩⟩, metas := metas, cpi := defaultCpiHandler, linked := [],
      returns := fun _ _ => none, enough := Nat.le_refl _, fits := setup.bounds,
      opcode := ⟨by change 0 < 1; decide, rfl⟩, policy := defaultCpiHandler_satisfies_cpiPolicyNested dep.progId,
      unlinked := unlinked_nil }
  have ok : s.ok := by
    refine History.neverStuck dep s backed addresses rfl reward alone running rfl over rfl bids.differ
      ⟨writable_at metas 0 (Nat.succ_pos _) rfl, writable_at metas 1 (by change 1 < 6; decide) rfl,
        writable_at metas 3 (by change 3 < 6; decide) rfl⟩ rfl rfl rfl signer
      (fun some_ => ⟨writable_at metas 4 (by change 4 < 6; decide) rfl, ?_, bids.escrow some_⟩) fun thawed some_ => ?_
    · change (c.acctOrEmpty burn).executable = false
      by_cases h : mint = InitReward.wrappedSol
      · rw [burnSol h]
        exact (bids.incinerator h).1.1
      · rw [burnMint h]
        exact (bids.mint h some_).1
    have counted := (funds.bids e isEpoch ofCfg unsettled).1
    have allowedBy : if (c.acctOrEmpty escrow).splDelegateOpt = 1 ∧ (c.acctOrEmpty escrow).splDelegate = authority
        then s.epoch.before.totalBids ≤ (c.acctOrEmpty escrow).splDelegatedAmount
        else (c.acctOrEmpty escrow).splOwner = authority := by
      rw [ite_eq_right (by rw [held.noDelegate]; exact fun h => absurd h.1 (by decide))]
      exact same ▸ held.owner
    by_cases sol : mint = InitReward.wrappedSol
    · have solS : s.sol := sol
      rw [ite_eq_left solS]
      refine ⟨?_, (bids.incinerator sol).1⟩
      have above := (funds.sol e isEpoch ofCfg unsettled sol).1
      change SplUnwrap.UnwrapReady c escrow burn authority s.epoch.before.totalBids
      rw [burnSol sol]
      exact
        { source := ⟨held.token.1, held.token.2.1, rfl⟩,
          initialized := fun zero => by
            rcases held.token.2.2 with state | state <;>
              exact absurd (state.symm.trans (show (c.acctOrEmpty escrow).splState = 0 from zero)) (by decide),
          native := funds.escrowKind.mpr sol, allowed := allowedBy,
          balance := UInt64.le_iff_toNat_le.mpr counted,
          lamports := ⟨UInt64.le_iff_toNat_le.mpr (Nat.le_of_lt above), (bids.incinerator sol).1.2.2⟩ }
    · have solS : ¬ s.sol := sol
      rw [ite_eq_right solS]
      obtain ⟨mintOwner, mintSize, initialized, -⟩ := (thaw.escrow reward sol).1
      have supply := (bids.mint sol some_).2
      change SplBurn.BurnReady c escrow burn authority s.epoch.before.totalBids
      rw [burnMint sol]
      have plain : (c.acctOrEmpty escrow).splIsNative = 0 :=
        Classical.byContradiction fun native => sol (funds.escrowKind.mp native)
      exact
        { source := ⟨held.token.1, held.token.2.1, held.mint_⟩, mintAccount := ⟨mintOwner, mintSize⟩,
          initialized := ⟨initialized, thawed sol⟩, native := plain, allowed := allowedBy,
          balance := UInt64.le_iff_toNat_le.mpr counted,
          supply := UInt64.le_iff_toNat_le.mpr (Nat.le_trans counted supply) }
  have allowed := Proofs.SettleEpoch.onlyIf s ok
  have changes := Proofs.SettleEpoch.nothingElseChanges s ok
  have settlesIt := Proofs.SettleEpoch.settlesTheEpoch s ok
  have rates := Proofs.SettleEpoch.setsTheNextRate s ok
  have configKey : s.config.key = cfg := rfl; have epochKey : s.epoch.key = e := rfl
  have solIs : s.sol ↔ mint = InitReward.wrappedSol := Iff.rfl
  have burned : ¬ s.sol → s.epoch.before.totalBids ≠ 0 →
      Burned c s.after mint escrow authority s.epoch.before.totalBids := fun notSol some_ => by
    have h := Proofs.SettleEpoch.tokensAreBurned s ok some_
    rw [ite_eq_right notSol] at h
    change Burned c s.after burn escrow authority s.epoch.before.totalBids at h
    rwa [burnMint notSol] at h
  have unwrapped : s.sol → s.epoch.before.totalBids ≠ 0 →
      SplUnwrap.Unwrapped c s.committed escrow burn authority s.epoch.before.totalBids := fun sol some_ => by
    have h := Proofs.SettleEpoch.tokensAreBurned s ok some_
    rwa [ite_eq_left sol] at h
  have untouched : ∀ k, k ≠ cfg → k ≠ e → (s.epoch.before.totalBids ≠ 0 → k ≠ escrow ∧ k ≠ burn) →
      s.committed.acctOrEmpty k = c.acctOrEmpty k := by
    intro k notCfg notE rest
    refine changes.2.2.2 k fun listed => ?_
    simp only [configKey, epochKey, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, notCfg, notE,
      false_or] at listed
    split at listed
    · cases listed
    · next some_ =>
      simp only [List.mem_cons, List.not_mem_nil, or_false] at listed
      exact listed.elim (rest some_).1 (rest some_).2
  -- apart from the two records, the escrow and a burned mint, only the incinerator's lamports can grow
  have drift : ∀ k, k ≠ cfg → k ≠ e → (s.epoch.before.totalBids ≠ 0 → k ≠ escrow ∧ (¬ s.sol → k ≠ mint)) →
      ∃ l : UInt64, s.after.acctOrEmpty k = { c.acctOrEmpty k with lamports := l } ∧
        (c.acctOrEmpty k).lamports.toNat ≤ l.toNat ∧ ((s.sol → k ≠ burn) → l = (c.acctOrEmpty k).lamports) ∧
        s.after.acctOrEmpty k = s.committed.acctOrEmpty k := by
    intro k notCfg notE rest
    by_cases paid : s.sol ∧ s.epoch.before.totalBids ≠ 0 ∧ k = burn
    · obtain ⟨sol, some_, atBurn⟩ := paid
      obtain ⟨l, more, now⟩ := Proofs.SettleEpoch.incinerator_kept s ok sol some_
      change (c.acctOrEmpty burn).lamports.toNat ≤ l.toNat at more
      change s.committed.acctOrEmpty burn = { c.acctOrEmpty burn with lamports := l } at now
      rw [← atBurn] at more now
      have after : s.after.acctOrEmpty k = s.committed.acctOrEmpty k := by
        by_cases grew : l = (c.acctOrEmpty k).lamports
        · exact s.after_acct ok (.inr (by rw [now, grew]))
        refine s.after_acct ok (.inl ?_)
        rw [now]
        intro zero
        change l = 0 at zero
        refine grew (UInt64.toNat_inj.mp ?_)
        rw [zero] at more ⊢
        change _ ≤ 0 at more
        change 0 = _
        omega
      exact ⟨l, after.trans now, more, fun apart_ => absurd atBurn (apart_ sol), after⟩
    have still := untouched k notCfg notE fun some_ => by
      refine ⟨(rest some_).1, fun atBurn => ?_⟩
      by_cases sol : s.sol
      · exact paid ⟨sol, some_, atBurn⟩
      exact (rest some_).2 sol (atBurn.trans (burnMint sol))
    have after : s.after.acctOrEmpty k = s.committed.acctOrEmpty k := s.after_acct ok (.inr still)
    exact ⟨_, after.trans still, Nat.le_refl _, fun _ => rfl, after⟩
  have record : ∀ {R : Type} (a : AttemptAccount R), a.OnlyDataChanges →
      a.new.owner = a.old.owner ∧ a.new.data.size = a.old.data.size ∧ a.new.lamports = a.old.lamports ∧
      a.new.lamports ≠ 0 := fun a only => by
    have owner : a.new.owner = a.old.owner := by rw [only.2.1]
    have lamports : a.new.lamports = a.old.lamports := by rw [only.2.1]
    exact ⟨owner, only.2.2, lamports, lamports ▸ only.1⟩
  have looks : ∀ k, (s.after.acctOrEmpty k).owner = (c.acctOrEmpty k).owner ∧
      (s.after.acctOrEmpty k).data.size = (c.acctOrEmpty k).data.size ∧
      s.after.acctOrEmpty k = s.committed.acctOrEmpty k ∧
      ((s.sol → k ≠ burn) → (s.after.acctOrEmpty k).lamports.toNat ≤ (c.acctOrEmpty k).lamports.toNat ∧
        ((s.sol → k ≠ escrow) → (s.after.acctOrEmpty k).lamports = (c.acctOrEmpty k).lamports)) := by
    intro k
    have equal : (s.after.acctOrEmpty k).lamports = (c.acctOrEmpty k).lamports →
        (s.sol → k ≠ burn) → (s.after.acctOrEmpty k).lamports.toNat ≤ (c.acctOrEmpty k).lamports.toNat ∧
          ((s.sol → k ≠ escrow) → (s.after.acctOrEmpty k).lamports = (c.acctOrEmpty k).lamports) :=
      fun h _ => ⟨Nat.le_of_eq (congrArg UInt64.toNat h), fun _ => h⟩
    by_cases isCfg : k = cfg
    · have now := record _ changes.2.1
      rw [isCfg] at equal ⊢
      exact ⟨now.1, now.2.1, s.after_survivor ok now.2.2.2, equal now.2.2.1⟩
    by_cases isE : k = e
    · have now := record _ settlesIt.2.1
      rw [isE] at equal ⊢
      exact ⟨now.1, now.2.1, s.after_survivor ok now.2.2.2, equal now.2.2.1⟩
    by_cases changed : s.epoch.before.totalBids ≠ 0 ∧ (k = escrow ∨ (¬ s.sol ∧ k = mint))
    · obtain ⟨some_, which⟩ := changed
      by_cases sol : s.sol
      · have isEscrow : k = escrow := which.elim id fun h => absurd sol h.1
        rw [isEscrow]
        have moved := unwrapped sol some_
        have above := (funds.sol e isEpoch ofCfg unsettled (solIs.mp sol)).1
        change s.epoch.before.totalBids.toNat < (c.acctOrEmpty escrow).lamports.toNat at above
        have spent := moved.spent
        have alive : (s.committed.acctOrEmpty escrow).lamports ≠ 0 := fun zero => by
          rw [zero] at spent
          change 0 + _ = _ at spent
          omega
        have after : s.after.acctOrEmpty escrow = s.committed.acctOrEmpty escrow := s.after_acct ok (.inl alive)
        rw [after]
        refine ⟨moved.sourceBytes.1, moved.sourceBytes.2.1, rfl, fun _ => ⟨by omega, fun other => ?_⟩⟩
        exact absurd rfl (other sol)
      have burn_ := burned sol some_
      rcases which with h | ⟨-, h⟩ <;> rw [h] at equal ⊢
      · have kept := burn_.lamports.1
        refine ⟨burn_.sourceBytes.1, burn_.sourceBytes.2.1, s.after_survivor ok ?_, equal kept⟩
        rw [kept]
        exact held.live
      · have kept := burn_.lamports.2
        refine ⟨burn_.mintBytes.1, burn_.mintBytes.2.1, s.after_survivor ok ?_, equal kept⟩
        rw [kept]
        exact thaw.minted _ (isMint (thaw.escrow reward sol).1)
    obtain ⟨l, now, more, stays, after⟩ := drift k isCfg isE fun some_ =>
      ⟨fun h => changed ⟨some_, .inl h⟩, fun notSol h => changed ⟨some_, .inr ⟨notSol, h⟩⟩⟩
    refine ⟨by rw [now], by rw [now], after, fun other => ?_⟩
    have kept : (s.after.acctOrEmpty k).lamports = (c.acctOrEmpty k).lamports := by
      rw [now]
      exact stays other
    exact equal kept other
  -- an account of the program keeps its data
  have ours : ∀ k, k ≠ cfg → k ≠ e → (c.acctOrEmpty k).owner = dep.progId →
      ∃ l : UInt64, s.after.acctOrEmpty k = { c.acctOrEmpty k with lamports := l } ∧
        (c.acctOrEmpty k).lamports.toNat ≤ l.toNat ∧ ((s.sol → k ≠ burn) → l = (c.acctOrEmpty k).lamports) :=
    fun k notCfg notE own => by
      obtain ⟨l, now, more, stays, -⟩ := drift k notCfg notE fun some_ => by
        refine ⟨fun h => ?_, fun notSol h => ?_⟩
        · rw [h, held.token.1] at own
          exact program own.symm
        · rw [h, (thaw.escrow reward notSol).1.1] at own
          exact program own.symm
      exact ⟨l, now, more, stays⟩
  have configNew : rewardAt s.after cfg = { rewardAt c cfg with
      rate := (rewardAt s.after cfg).rate, activeQuote := 0,
      pendingClaims := (rewardAt s.after cfg).pendingClaims } := changes.1
  have vaultSame : (rewardAt s.after cfg).quoteVault = (rewardAt c cfg).quoteVault := by rw [configNew]
  have mintSame : (rewardAt s.after cfg).quoteMint = (rewardAt c cfg).quoteMint := by rw [configNew]
  have decimalsSame : (rewardAt s.after cfg).quoteDecimals = (rewardAt c cfg).quoteDecimals := by rw [configNew]
  have escrowSame : (rewardAt s.after cfg).targetEscrow = escrow := by rw [configNew]
  have targetSame : (rewardAt s.after cfg).targetMint = mint := by rw [configNew]
  have reward' : IsReward s.after dep.progId cfg := changes.2.2.1
  have epochRecord : IsRecord (s.after.acctOrEmpty e) dep.progId Rec.Epoch.size Rec.Epoch.marker := settlesIt.2.2
  have epochNew : epochAt s.after e = { epochAt c e with
      settled := 1, reserved := 0, reserved2 := 0, quotePaid := UInt64.ofNat s.paid } := settlesIt.1
  obtain ⟨_, _, vaultHeld, _⟩ := funds.accounts
  have vaultNow : ∃ l : UInt64, s.after.acctOrEmpty (rewardAt c cfg).quoteVault =
      { c.acctOrEmpty (rewardAt c cfg).quoteVault with lamports := l } := by
    have own := vaultHeld.token.1
    refine (fun ⟨l, now, _⟩ => ⟨l, now⟩) (drift _ (fun h => ?_) (fun h => ?_)
      fun some_ => ⟨Ne.symm sound.quoteVault, fun notSol h => ?_⟩)
    · rw [h, reward.2.1] at own
      exact program own
    · rw [h, isEpoch.2.1] at own
      exact program own
    · have size := vaultHeld.token.2.1
      rw [h, (thaw.escrow reward notSol).1.2.1] at size
      exact absurd size (by decide)
  obtain ⟨vaultLamports, vaultNow⟩ := vaultNow
  have holds : vaultHolds s.after cfg = vaultHolds c cfg := by
    unfold vaultHolds
    rw [vaultSame, vaultNow]
    rfl
  -- the chain is good for the claims
  have good' : Good dep.progId cfg authority floor s.after := by
    have zeroed := History.settle_blank s ok
    have records : ∀ g, IsReward s.after dep.progId g →
        IsReward c dep.progId g ∧ History.SameReward (rewardAt c g) (rewardAt s.after g) := by
      intro g is
      by_cases isCfg : g = cfg
      · refine isCfg ▸ ⟨reward, ?_⟩
        rw [configNew]
        rfl
      have notE : g ≠ e := fun h => by
        rw [h] at is
        exact absurd (History.one_kind is epochRecord) (by decide)
      have own : (c.acctOrEmpty g).owner = dep.progId := (looks g).1.symm.trans is.2.1
      obtain ⟨l, still, -⟩ := ours g isCfg notE own
      have tag : byteArrayReadU32 (c.acctOrEmpty g).data 0 = Rec.Reward.marker := by
        have now := is.2.2.2
        rwa [still] at now
      have was : IsReward c dep.progId g :=
        ⟨books.live g ⟨own, by rw [tag]; simp [History.marks]⟩, own, (looks g).2.1.symm.trans is.2.2.1, tag⟩
      refine ⟨was, ?_⟩
      unfold rewardAt
      rw [still]
      exact .refl _
    have rate : History.RateOk (rewardAt s.after cfg) := by
      have now : (rewardAt s.after cfg).rate.toNat = s.newRate := rates.1
      have bounds := rates.2 sound.rate.1 sound.rate.2
      have lowest : (rewardAt s.after cfg).minRate = (rewardAt c cfg).minRate := by rw [configNew]
      unfold History.RateOk
      rw [now, lowest]
      exact ⟨bounds.1, bounds.2.1⟩
    have order' : QuoteInOrder s.after cfg := by
      refine ⟨?_, ?_, ?_⟩
      · rw [mintSame, decimalsSame]
        have was := quote.mint
        dsimp only at was ⊢
        by_cases changed : s.epoch.before.totalBids ≠ 0 ∧ ¬ s.sol ∧ (rewardAt c cfg).quoteMint = mint
        · have bytes := (burned changed.2.1 changed.1).mintBytes
          rw [changed.2.2] at was ⊢
          rw [bytes.1, bytes.2.1, bytes.2.2.2 45 (.inr (by decide)), bytes.2.2.2 44 (.inr (by decide))]
          exact was
        have notCfg : (rewardAt c cfg).quoteMint ≠ cfg := fun h => by
          have size := was.2.1
          rw [h, reward.2.2.1] at size
          exact absurd size (by decide)
        have notE : (rewardAt c cfg).quoteMint ≠ e := fun h => by
          have size := was.2.1
          rw [h, isEpoch.2.2.1] at size
          exact absurd size (by decide)
        obtain ⟨l, now, -⟩ := drift _ notCfg notE fun some_ =>
          ⟨Ne.symm sound.quoteMint, fun notSol h => changed ⟨some_, notSol, h⟩⟩
        rw [now]
        exact was
      · rw [vaultSame, vaultNow]
        exact quote.vault
      · rw [vaultSame, vaultNow]
        exact quote.unfrozen
    exact ready.next (History.books_settle s ok program books zeroed)
      (History.settle_money s ok ready.before zeroed (fun other => absurd configKey other))
      (fun k _ => (looks k).2.2.1) (fun k => .inl (looks k).2.2.1)
      reward' records rate order'
  have receipts : ∀ b ∈ all, s.after.acctOrEmpty b.1 = c.acctOrEmpty b.1 := fun b member => by
    have is := (open_ b member).1.1
    obtain ⟨l, now, -, stays⟩ := ours b.1 (fun h => by
      rw [h] at is
      exact absurd (History.one_kind reward is) (by decide)) (fun h => by
      rw [h] at is
      exact absurd (History.one_kind isEpoch is) (by decide)) is.2.1
    rw [now, stays fun sol => by
      rw [burnSol (solIs.mp sol)]
      exact (apart (solIs.mp sol) b member).1]
  have said : ∀ b ∈ all, bidAt s.after b.1 = bidAt c b.1 := fun b member => by
    unfold bidAt
    rw [receipts b member]
  have each : ∀ b ∈ all, OpenBid s.after dep.progId cfg b.1 ∧
      (epochAt s.after (bidAt c b.1).epochAcc).settled = 1 ∧ share s.after b.1 = share c b.1 := by
    intro b member
    obtain ⟨⟨isBid, ofReward, -⟩, epoch, epochCfg⟩ := open_ b member
    have at_ : IsRecord (s.after.acctOrEmpty (bidAt c b.1).epochAcc) dep.progId Rec.Epoch.size Rec.Epoch.marker ∧
        (epochAt s.after (bidAt c b.1).epochAcc).cfg = cfg ∧
        (epochAt s.after (bidAt c b.1).epochAcc).settled = 1 ∧ share s.after b.1 = share c b.1 := by
      by_cases isE : (bidAt c b.1).epochAcc = e
      · refine ⟨isE ▸ epochRecord, ?_, ?_, ?_⟩
        · rw [isE, epochNew]
          exact ofCfg
        · rw [isE, epochNew]
        · unfold share
          dsimp only
          rw [said b member, isE, epochNew]
      obtain ⟨l, still, more, -⟩ := ours _ (fun h => by
        rw [h] at epoch
        exact absurd (History.one_kind reward epoch) (by decide)) isE epoch.2.1
      have record : epochAt s.after (bidAt c b.1).epochAcc = epochAt c (bidAt c b.1).epochAcc := by
        unfold epochAt
        rw [still]
      have is : IsRecord (s.after.acctOrEmpty (bidAt c b.1).epochAcc) dep.progId Rec.Epoch.size
          Rec.Epoch.marker := by
        rw [still]
        exact ⟨History.lamports_live epoch.1 more, epoch.2⟩
      refine ⟨is, record ▸ epochCfg, ?_, History.share_same (said b member) record⟩
      rcases flagged_of_backed backed _ epoch with zero | one
      · have running' := (books.running _ epoch zero).1
        rw [epochCfg] at running'
        exact absurd running'.symm isE
      · exact record ▸ one
    refine ⟨?_, at_.2.2⟩
    unfold OpenBid IsReceiptOf IsEpochOf
    rw [receipts b member, said b member]
    exact ⟨⟨isBid, ofReward, rfl⟩, at_.1, at_.2.1⟩
  have receiving : ∀ b ∈ all, share c b.1 ≠ 0 → ∃ l : UInt64,
      s.after.acctOrEmpty b.2 = { c.acctOrEmpty b.2 with lamports := l } ∧
      (c.acctOrEmpty b.2).lamports.toNat ≤ l.toNat := by
    intro b member owed
    have can := (order.receive b member owed).1
    have keys := order.differ b member
    have own := can.token.1.1
    refine (fun ⟨l, now, more, _⟩ => ⟨l, now, more⟩) (drift _ (fun h => ?_) (fun h => ?_)
      fun some_ => ⟨can.notEscrow, fun notSol h => ?_⟩)
    · rw [h] at keys
      simp at keys
    · rw [h, isEpoch.2.1] at own
      exact program own
    · have size := can.token.1.2.1
      rw [h, (thaw.escrow reward notSol).1.2.1] at size
      exact absurd size (by decide)
  have order' : InOrder s.after cfg authority all := by
    have who : ∀ b ∈ all, bidder s.after b.1 = bidder c b.1 := fun b member => by
      unfold bidder
      rw [said b member]
    have money : ∀ b ∈ all, lamports s.after b.1 = lamports c b.1 := fun b member => by
      unfold lamports
      rw [receipts b member]
    have bidders : ∀ b ∈ all, lamports s.after (bidder c b.1) ≤ lamports c (bidder c b.1) := fun b member => by
      refine ((looks (bidder c b.1)).2.2.2 fun sol => ?_).1
      rw [burnSol (solIs.mp sol)]
      exact (apart (solIs.mp sol) b member).2
    have rents : ∀ k, rentOf s.after all k = rentOf c all k := rentOf_congr who money
    have shares : ∀ b ∈ all, share s.after b.1 = share c b.1 := fun b member => (each b member).2.2
    refine ⟨order.once, fun b member => ?_, fun b member => ?_, fun b member => ?_, fun k listed => ?_,
      fun b member owed => ?_⟩
    · have keys := order.differ b member
      unfold bidder at keys
      rw [who b member, said b member, vaultSame, mintSame]
      exact keys
    · rw [who b member]
      exact order.people b member
    · rw [who b member, rents]
      exact Nat.lt_of_le_of_lt (Nat.add_le_add_right (bidders b member) _) (order.rent b member)
    · rw [(looks k).2.1]
      refine order.sizes k ?_
      rw [targetSame] at listed
      refine listed.imp id fun ⟨b, member, is⟩ => ⟨b, member, ?_⟩
      rwa [who b member] at is
    · rw [shares b member] at owed
      obtain ⟨can, room⟩ := order.receive b member owed
      obtain ⟨l, still, more⟩ := receiving b member owed
      have paid := paidTo_congr shares b.2
      refine ⟨⟨by rw [still, mintSame]; exact can.token,
        by rw [still]; exact ⟨History.lamports_live can.lives.1 more, can.lives.2⟩,
        by rw [escrowSame]; exact can.notEscrow⟩, ?_⟩
      unfold tokens at room ⊢
      rw [still, paid]
      exact room
  refine ⟨s, rfl, rfl, rfl, rfl, ok, (after_keeps s ok).1, ⟨floor, good'⟩, order', holds, fun b member => ?_⟩
  obtain ⟨open', settled, shares⟩ := each b member
  refine ⟨open', said b member, settled, shares, fun owed => ?_⟩
  obtain ⟨l, still, -⟩ := receiving b member owed
  unfold tokens
  rw [still]
  rfl

end Percolator.Reward.Proofs.EveryBidderPaid
